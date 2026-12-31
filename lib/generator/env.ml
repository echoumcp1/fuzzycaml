open Ty
open Ctx
open Gen_ty
open Config

(* A local [ref] or [let mutable] that operands can read, and assign if it is
   [assignable]. *)
type mutable_var =
  { mutable_var_name : string
  ; mutable_var_ty : ty
  ; let_mutable : bool
  ; assignable : bool
  }

(* A value that is known while the program is generated. The text of a value can differ in
   the erased version, so two values are compared by their number, or by what they are made
   from. *)
type concrete_value =
  { code : string
  ; number : int option (* for integers and booleans *)
  ; draws : Draw.draw list
  ; constants : string list (* constructors and constants that come from a pattern *)
  }

(* A variable that usually has a different value each time the code runs. [known_value] is
   one of its values. *)
type varying_var =
  { known_value : string option
  ; seen : concrete_value list
    (* Each run of the code around the variable gives it all these values, one after
       another. *)
  ; add_call : (string -> unit) option
    (* Adds a call of the function that has this parameter, with the given argument for
       it. *)
  }

type 'data requested_param =
  { param : string
  ; param_ty : ty
  ; varying_param : varying_var option
  ; data : 'data (* what else is needed to print the function and its calls *)
  }

(* A function can get its parameters while its body is generated. Code that needs a value
   adds a parameter for it. Closures and inner functions in the body can do this too, because
   they can capture the parameter. *)
type 'data param_requests =
  { requested : 'data requested_param list ref
  ; limit : int
  ; accepts : ty -> bool
  ; varied_calls : bool (* whether more calls with other arguments can be added *)
  ; add_param : ty -> 'data requested_param
    (* Also draws the argument. The shrinker can then remove the use of the parameter
       and the argument in one step. *)
  ; add_param_for : (ty -> concrete_value -> 'data requested_param) option
    (* The same for a constant that is already drawn and becomes the first argument. *)
  }

type any_param_requests = Requests : 'data param_requests -> any_param_requests
type arguments = (string * concrete_value) list

type called_param =
  { called_name : string
  ; called_ty : ty
  ; first : concrete_value (* the argument in the first call *)
  }

(* The calls of a function that is generated together with its calls. *)
type calls =
  { mutable params : called_param list
  ; mutable later :
      arguments list (* only the arguments that differ from the first call *)
  ; mutable reserved : arguments
    (* A call with one of these arguments leaves the body early, for example with an
       exception. So a call that is added to run other code cannot use them. *)
  ; can_add_param : ty -> bool
  ; new_param : ?first:concrete_value -> ty -> called_param option
  }

(* How calls reach a point in the body of such a function. *)
type path =
  { calls : calls
  ; reaching : arguments list (* at least one of these calls reaches it *)
  ; conditions : (string * (concrete_value -> bool)) list
    (* what the argument for a parameter must satisfy *)
  ; fixed : string list
    (* It is not known which branch these parameters select, so no added call changes
       them. *)
  }

(* What generated code can use at a point in the program. *)
type env =
  { vars : (string * ty) list
  ; locals : (string * ty) list
    (* Stack-allocated values, which are only matched on or have an immediate
         field read, so none escapes its region. *)
  ; in_try : bool (* whether a handler for [Exit] is around *)
  ; toplevel_exits : bool (* whether the top-level binding handles [Exit] *)
  ; handled_effects : effect_decl list
  ; mutable_vars : mutable_var list
  ; in_fun : bool (* inside a function that may run later or more than once *)
  ; observable : bool (* whether [track] may run here *)
  ; varying : (string * varying_var) list
  ; param_requests : any_param_requests option
  ; path : path option (* [None] outside a function that is generated with its calls *)
  }

let new_mutable_var ctx mutable_var_ty ~let_mutable =
  let mutable_var_name = fresh ctx "mut" in
  ctx.all_mutable_vars <- mutable_var_name :: ctx.all_mutable_vars;
  if let_mutable then ctx.let_mutables <- mutable_var_name :: ctx.let_mutables;
  { mutable_var_name; mutable_var_ty; let_mutable; assignable = true }
;;

(* Erased, a [let mutable] is a [ref]. *)
let printed_as_ref mutable_var = !erase || not mutable_var.let_mutable

let read_mutable_var mutable_var =
  if printed_as_ref mutable_var
  then "!" ^ mutable_var.mutable_var_name
  else mutable_var.mutable_var_name
;;

let assign_mutable_var mutable_var value =
  let arrow = if printed_as_ref mutable_var then ":=" else "<-" in
  [%string "%{mutable_var.mutable_var_name} %{arrow} (%{value})"]
;;

let declare_mutable_var mutable_var init =
  let { mutable_var_name; mutable_var_ty; _ } = mutable_var in
  if printed_as_ref mutable_var
  then [%string "let %{mutable_var_name} = ref (%{init} : %{mutable_var_ty#Ty}) in "]
  else [%string "let mutable %{mutable_var_name} : %{mutable_var_ty#Ty} = %{init} in "]
;;

(* Without flambda, ocamlopt can move a plain read of a local [ref] past an assignment in
   another operand. It does not move a call to [Sys.opaque_identity]. *)
let read_in_operand mutable_var =
  let read = read_mutable_var mutable_var in
  if has "ordered_reads" || (!ox_mode && not !erase)
  then read
  else [%string "(Sys.opaque_identity %{read})"]
;;

let declares_mutable_var code name =
  List.exists (Text.mentions code) [ "let " ^ name; "let mutable " ^ name ]
;;

(* Whether [code] uses a mutable variable that is declared outside it. *)
let uses_outer_mutable_var ctx code =
  List.exists
    (fun name -> Text.mentions code name && not (declares_mutable_var code name))
    ctx.all_mutable_vars
;;

let restrict_vars env keep =
  { env with
    vars = List.filter (fun (_, var_ty) -> keep var_ty) env.vars
  ; param_requests =
      Option.map
        (fun (Requests requests) ->
           let accepts ty = keep ty && requests.accepts ty in
           Requests { requests with accepts })
        env.param_requests
  }
;;

let bind env var ty = { env with vars = (var, ty) :: env.vars }

let bind_varying ?known_value ?(seen = []) ?add_call env var ty =
  { (bind env var ty) with
    varying = (var, { known_value; seen; add_call }) :: env.varying
  }
;;

let bind_requested env { param; param_ty; varying_param; _ } =
  let env = bind env param param_ty in
  match varying_param with
  | Some varying_var -> { env with varying = (param, varying_var) :: env.varying }
  | None -> env
;;

(* The parameters that earlier parts of the body added are variables here too. *)
let bind_earlier_requests env =
  match env.param_requests with
  | None -> env
  | Some (Requests { requested; accepts; _ }) ->
    List.filter
      (fun { param; param_ty; _ } ->
         accepts param_ty && not (List.mem_assoc param env.vars))
      (List.rev !requested)
    |> List.fold_left bind_requested env
;;

(* Adds a parameter of type [ty] to the function around this code. [None] if the function
   cannot have it. *)
let new_param env ty =
  match env.param_requests with
  | Some (Requests { requested; limit; accepts; add_param; _ })
    when accepts ty && List.length !requested < limit ->
    Some
      (fun () ->
        let added = add_param ty in
        requested := added :: !requested;
        added.param)
  | _ -> None
;;

(* If [form] raises [Inapplicable], its code is dropped, so the parameters that it added
   are removed too. *)
let undo_requests env form () =
  match env.param_requests with
  | None -> form ()
  | Some (Requests { requested; _ }) ->
    let before = !requested in
    (try form () with
     | Inapplicable ->
       requested := before;
       raise Inapplicable)
;;

(* Like [new_param], for a constant that becomes the first argument. The limit is checked only
   when the parameter is added, so that code draws the same choices with and without room. *)
let new_param_for_constant env ty =
  match env.param_requests with
  | Some (Requests { requested; limit; accepts; add_param_for = Some add_param_for; _ })
    when accepts ty ->
    Some
      (fun constant ->
        if List.length !requested >= limit
        then None
        else (
          let added = add_param_for ty constant in
          requested := added :: !requested;
          Some added.param))
  | _ -> None
;;

(* Usually adds a call in which [var] has the drawn value, if [var] is a parameter that can
   vary. Code that branches on [var] uses this to make the other branch run. *)
let maybe_add_call ctx env var draw_value =
  match List.assoc_opt var env.varying with
  | Some { add_call = Some add_call; _ } when flip ~p:0.7 ctx -> add_call (draw_value ())
  | _ -> ()
;;

(* Adds calls for most arms of a match on [scrutinee], if it is a parameter that can
   vary. *)
let request_examples ctx env scrutinee examples =
  let env = bind_earlier_requests env in
  match List.assoc_opt scrutinee env.varying with
  | Some { add_call = Some _; _ } ->
    Hashtbl.replace ctx.decides scrutinee ();
    List.iter (maybe_add_call ctx env scrutinee) examples
  | _ -> ()
;;

(* Whether the function around this code can get one more parameter, and more calls that
   pass other values for it. *)
let accepts_varied_param env =
  match env.param_requests with
  | Some (Requests { varied_calls; requested; limit; _ }) ->
    varied_calls && on "requested_calls" && List.length !requested < limit
  | None -> false
;;

(* A new parameter to match on. Later calls can then pass a value for each arm. *)
let new_scrutinee ctx env ty =
  match new_param env ty with
  | Some add_param when accepts_varied_param env && flip ctx ->
    let param = add_param () in
    Hashtbl.replace ctx.used param ();
    Some param
  | _ -> None
;;

let bind_all env vars = List.fold_left (fun env (var, ty) -> bind env var ty) env vars
let bind_local env var ty = { env with locals = (var, ty) :: env.locals }
let closure env = { env with locals = []; mutable_vars = []; in_fun = true }

(* Whether operands may have side effects whose order the output shows. *)
let ordered_effects () = on "order" || on "assigns"

(* The environment for the operands of a call. They may have side effects if every backend
   evaluates them in the same order. *)
let operand_env env = if ordered_effects () then env else closure env

(* Set this to [false] to test a compiler that loses an assignment to a mutable variable
   inside an operand of a primitive that raises, when a handler in the same function
   catches the exception. *)
let assigns_in_raising_operands = true

(* The environment for the operands of a primitive that can raise. *)
let raising_operand_env env =
  if assigns_in_raising_operands
  then env
  else
    { env with
      mutable_vars =
        List.map
          (fun mutable_var -> { mutable_var with assignable = false })
          env.mutable_vars
    }
;;

(* The environment for the body of a function that is called once, where it is written. *)
let called_once env =
  if ordered_effects ()
  then
    { (closure env) with
      in_fun = env.in_fun
    ; mutable_vars =
        List.filter (fun mutable_var -> not mutable_var.let_mutable) env.mutable_vars
    }
  else closure env
;;

(* Whether the output can change if [code] runs before or after its neighbours. Only code
   with one of these words can change it: other code catches what it raises, and the order
   of updates to [ticks] does not matter. *)
let shows_order ctx code =
  ordered_effects ()
  && (uses_outer_mutable_var ctx code
      || List.exists (Text.mentions code) [ "trace"; "raise"; "perform"; "force" ])
;;

(* A record expression with the code that [value] gives for each field. [stack] is written
   before the [{].

   A field of a big record can read a field of another one, so drawing an expression for each
   field grows the program exponentially. A few fields are drawn anyway, so that the record is
   built at run time rather than in static data. Without flambda, ocamlopt evaluates the
   fields of a big record from first to last, and those of other records from last to first.
   So fields that can show the order are bound to variables first. *)
let record_expr ?(stack = "") ctx value fields =
  let lets = ref [] in
  let big_field (field : record_field) =
    if flip ~p:0.01 ctx
    then (
      let code = value field in
      if shows_order ctx code
      then (
        let var = fresh ctx "v" in
        lets := [%string "let %{var} : %{field.ty#Ty} = %{code} in "] :: !lets;
        var)
      else code)
    else Literal.literal ctx field.ty
  in
  let value = if Literal.big_record fields then big_field else value in
  let values =
    List.map
      (fun (field : record_field) -> [%string "%{field.name} = %{value field}"])
      fields
  in
  let record = [%string "%{stack}{ %{String.concat \"; \" values} }"] in
  if !lets = []
  then record
  else [%string "(%{String.concat \"\" (List.rev !lets)}%{record})"]
;;

(* A closure that escapes may run outside the try blocks and handlers around it. *)
let escape env =
  { (closure env) with handled_effects = []; in_try = false; toplevel_exits = false }
;;

(* Compilers may run this code at different times, or not at all, so it must not change
   [obs]. Functions from outside are left out because they may call [track]. *)
let unobserved env =
  if on "observe"
  then { (restrict_vars env marshalable) with observable = false }
  else env
;;

(* Whether code here may call [track], which sends a value to the output even if the
   program drops the result of the code. *)
let tracked env = on "observe" && env.observable

(* A lazy must not perform an effect, as that could leave it unfinished. *)
let lazy_body env =
  unobserved
    { (escape env) with in_try = env.in_try; toplevel_exits = env.toplevel_exits }
;;

(* Code that cannot raise, perform, tick, or use a local or a mutable, so that
   evaluating it anywhere does not change the output. Generated code only
   mutates values it creates. A lazy from outside is left out, since forcing it
   can raise or tick, and earlier than the program would. *)
let without_lazies vars =
  List.filter (fun (var, _) -> not (String.starts_with ~prefix:"(Lazy.force " var)) vars
;;

let pure env =
  unobserved
    { vars = without_lazies env.vars
    ; locals = []
    ; mutable_vars = []
    ; in_try = false
    ; toplevel_exits = false
    ; handled_effects = []
    ; in_fun = true
    ; observable = env.observable
    ; varying = env.varying
    ; param_requests = env.param_requests
    ; path = env.path
    }
;;

(* Whether a raise of [Exit] here can skip code, so the order of side effects is
   visible. *)
let handles_exit env = env.in_try || env.toplevel_exits

(* Compilers run operands in different orders. When one operand raises, another may or may
   not have called [track] before it. So a handler starts with [restore], which cancels
   every call since the start of [build restore], and all compilers print the same total. *)
let with_rollback ctx env build =
  if on "observe" && env.observable
  then (
    let saved = fresh ctx "o" in
    let restore = [%string "obs := %{saved}; "] in
    let code = build restore in
    if Text.contains code restore
    then [%string "(let %{saved} = !obs in %{code})"]
    else code)
  else build ""
;;

let immediate = function
  | Int | Bool -> true
  | _ -> false
;;

(* Usually a type found by [extract] in a variable in scope, so that eliminators
   use computed values rather than literals. *)
let candidates ctx env extract =
  let all = env.vars @ env.locals in
  let found vars = List.filter_map (fun (_, ty) -> extract ty) vars in
  match found (unused ctx all) with
  | [] -> found all
  | found -> found
;;

(* Extractors for [candidates]. *)
let some_ty ty = Some ty

let lists = function
  | List _ as ty -> Some ty
  | _ -> None
;;

let first_order_ty ty = if first_order ty then Some ty else None

let or_null_candidates_and_shape ctx env =
  let or_nulls = function
    | Or_null _ as ty -> Some ty
    | _ -> None
  in
  candidates ctx env or_nulls, Or_null_of (Any value_types)
;;

let elem_of = function
  | List elem_ty -> elem_ty
  | _ -> invalid_arg "elem_of"
;;

(* Generators for the parts of an expression. [leaf] draws only a variable or a literal.
   [of_shape] also draws the type. [scrutinee] may return a local value, and says whether
   it did. *)
type gen =
  { expr : env -> ty -> string
  ; leaf : env -> ty -> string
  ; of_shape : ?candidates:ty list -> ?p:float -> env -> shape -> ty * string
  ; scrutinee :
      ?candidates:ty list
      -> ?alt:(ty -> (unit -> string) option)
      -> env
      -> shape
      -> ty * string * bool
  }

(* For a form that contains many expressions: most of them are only a variable or a
   literal, which keeps the code small. *)
let mostly_leaves ctx gen =
  { gen with
    expr = (fun env ty -> (if flip ~p:0.3 ctx then gen.expr else gen.leaf) env ty)
  }
;;

(* Since generated code only mutates values it creates, a record that a form
   writes to is a new one. *)
let fresh_record ctx env gen decl =
  match ctx.decls.(decl) with
  | Record fields ->
    let value (field : record_field) = gen.expr env field.ty in
    [%string "(%{record_expr ctx value fields} : t%{decl#Int})"]
  | Record_unboxed_product _ | Variant _ -> invalid_arg "fresh_record"
;;

let mutable_records ctx =
  List.filter_map
    (fun (decl, decl_def) ->
       match decl_def with
       | Record fields ->
         (match List.filter (fun (field : record_field) -> field.is_mutable) fields with
          | [] -> None
          | mutable_fields -> Some (decl, mutable_fields))
       | Record_unboxed_product _ | Variant _ -> None)
    (indexed_decls ctx)
;;

(* A [let] that binds what an effect returns, and the environment after it. *)
let perform ctx env { constructor; arg; result } ~argument =
  let performed = fresh ctx "y" in
  let code = argument arg in
  ( bind env performed result
  , [%string
      "let %{performed} : %{result#Ty} = Effect.perform (%{constructor} %{code}) in "] )
;;
