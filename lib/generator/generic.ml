(* Forms that build a value of any type [ty]. *)
open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Pattern
open Env

(* A variable bound by matching a local value is local too, unless it is
   immediate. A closure that reads a field captures the whole local record. *)
let bind_part local env var var_ty =
  if local && ((not (immediate var_ty)) || String.contains var '.')
  then bind_local env var var_ty
  else bind env var var_ty
;;

let recursion_attribute ctx =
  pick
    ctx
    ([ ""; "[@inline never]"; "[@inline always]"; "[@specialise]" ]
     @ if !ox_mode then [ "[@unrolled 2]"; "[@loop always]" ] else [])
;;

let call_with_attribute ctx fn =
  choose
    ctx
    [ (fun () -> fn)
    ; (fun () -> [%string "(%{fn} [@inlined never])"])
    ; (fun () -> [%string "(%{fn} [@inlined])"])
    ]
;;

let if_then_else env ty gen =
  let expr = gen.expr in
  [%string "(if %{expr env Bool} then %{expr env ty} else %{expr env ty})"]
;;

let let_binding ctx env ty gen =
  let bound_ty, rhs =
    gen.of_shape ~candidates:(candidates ctx env some_ty) env (Any all_types)
  in
  let var = fresh ctx "x" in
  [%string
    "(let %{var} : %{bound_ty#Ty} = %{rhs} in %{gen.expr (bind env var bound_ty) ty})"]
;;

let application ctx env ty gen =
  let arg_tys =
    candidates ctx env (function
      | Arrow (arg_ty, result_ty) when result_ty = ty -> Some arg_ty
      | _ -> None)
  in
  let arg_ty, arg = gen.of_shape ~candidates:arg_tys env (Any all_types) in
  Calls.call
    ctx
    ~values:(not (restricted arg_ty || restricted ty))
    (gen.expr env (Arrow (arg_ty, ty)))
    [ arg ]
;;

let applied_lambda ctx env ty gen =
  let { Params.name; param_ty; argument }, body =
    Params.with_param
      ctx
      (called_once env)
      ~prefix:"x"
      ~varies:false
      ~types:all_types
      ~draw:(fun shape -> gen.of_shape env shape)
      (fun body_env -> gen.expr body_env ty)
  in
  [%string "((fun (%{name} : %{param_ty#Ty}) -> %{body}) %{argument})"]
;;

let list_match ctx env ty gen =
  let expr = gen.expr in
  let list_ty, list, local =
    gen.scrutinee ~candidates:(candidates ctx env lists) env (List_of (Any value_types))
  in
  let elem_ty = elem_of list_ty in
  request_examples
    ctx
    env
    list
    [ (fun () -> "[]"); (fun () -> [%string "[%{literal ctx (elem_of list_ty)}]"]) ];
  let head = fresh ctx "h" in
  let tail = fresh ctx "t" in
  let cons_env = bind_part local (bind_part local env head elem_ty) tail list_ty in
  [%string
    "(match %{list} with [] -> %{expr env ty} | %{head} :: %{tail} -> %{expr cons_env \
     ty})"]
;;

let option_match ctx env ty gen =
  let expr = gen.expr in
  let options =
    candidates ctx env (function
      | Option _ as option_ty -> Some option_ty
      | _ -> None)
  in
  let option_ty, option, local =
    gen.scrutinee ~candidates:options env (Option_of (Any value_types))
  in
  let content_ty =
    match option_ty with
    | Option content_ty -> content_ty
    | _ -> assert false
  in
  request_examples
    ctx
    env
    option
    [ (fun () -> "None"); (fun () -> [%string "(Some %{literal ctx content_ty})"]) ];
  let var = fresh ctx "x" in
  let some_env = bind_part local env var content_ty in
  [%string
    "(match %{option} with None -> %{expr env ty} | Some %{var} -> %{expr some_env ty})"]
;;

let pair_destructure ctx env ty gen =
  let pairs =
    candidates ctx env (function
      | Pair _ as pair_ty -> Some pair_ty
      | _ -> None)
  in
  let pair_ty, pair, local =
    gen.scrutinee ~candidates:pairs env (Pair_of (Any value_types, Any value_types))
  in
  let first_ty, second_ty =
    match pair_ty with
    | Pair (first_ty, second_ty) -> first_ty, second_ty
    | _ -> assert false
  in
  let first = fresh ctx "x" in
  let second = fresh ctx "y" in
  let body_env = bind_part local (bind_part local env first first_ty) second second_ty in
  [%string "(let (%{first}, %{second}) = %{pair} in %{gen.expr body_env ty})"]
;;

let accumulating_recursion ctx env ty gen =
  let expr = gen.expr in
  let fn = fresh ctx "go" in
  let count = fresh ctx "n" in
  let acc = fresh ctx "acc" in
  let body_env = bind_varying (bind_varying (closure env) count Int) acc ty in
  let env = operand_env env in
  let values = not (restricted ty) in
  let step = Calls.call ctx ~values fn [ [%string "(%{count} - 1)"]; expr body_env ty ] in
  let call =
    Calls.call
      ctx
      ~values
      (call_with_attribute ctx fn)
      [ [%string "(%{expr env Int} land 15)"]; expr env ty ]
  in
  [%string
    "(let%{recursion_attribute ctx} rec %{fn} (%{count} : int) (%{acc} : %{ty#Ty}) : \
     %{ty#Ty} = if %{count} <= 0 then %{acc} else %{step} in %{call})"]
;;

let non_tail_recursion ctx env ty gen =
  let expr = gen.expr in
  let fn = fresh ctx "go" in
  let count = fresh ctx "n" in
  let result = fresh ctx "r" in
  let env = closure env in
  let count_expr = expr env Int in
  let values = not (restricted ty) in
  let call =
    Calls.call
      ctx
      ~values
      (call_with_attribute ctx fn)
      [ [%string "(%{count_expr} land 15)"] ]
  in
  let inner = Calls.call ctx ~values fn [ [%string "(%{count} - 1)"] ] in
  let step = expr (bind_varying (bind_varying env count Int) result ty) ty in
  let base = expr (bind env count Int) ty in
  [%string
    "(let%{recursion_attribute ctx} rec %{fn} (%{count} : int) : %{ty#Ty} = if %{count} \
     <= 0 then %{base} else (let %{result} : %{ty#Ty} = %{inner} in %{step}) in %{call})"]
;;

let exit_handler ctx env ty gen =
  let expr = gen.expr in
  if on "exits"
  then
    with_rollback ctx env (fun restore ->
      let body = expr { env with in_try = true } ty in
      [%string "(try %{body} with Exit -> %{restore}%{expr env ty})"])
  else [%string "(if %{expr env Bool} then %{expr env ty} else %{expr env ty})"]
;;

(* A match-in-match: the inner match's scrutinee is opaque, so its result
   constructor is unknown, but each arm builds a known one. *)
let match_in_match ctx env gen ~variants decl =
  let expr = gen.expr in
  let outer_constructors = List.assoc decl variants in
  let inner_decl, inner_constructors = pick ctx variants in
  let offset = int_in ctx 0 (List.length outer_constructors - 1) in
  let arm index (constructor, args) =
    let result_constructor, result_args =
      List.nth outer_constructors ((index + offset) mod List.length outer_constructors)
    in
    let pattern = construct constructor (List.map (fun _ -> "_") args) in
    [%string
      "| %{pattern} -> %{construct result_constructor (List.map (expr env) result_args)}"]
  in
  let arms = String.concat " " (List.mapi arm inner_constructors) in
  [%string "(match Sys.opaque_identity %{expr env (Named inner_decl)} with %{arms})"]
;;

let match_arms ?p ctx env scrutinee_ty ~max_arms ~constants ~bind ~guard ~result =
  let earlier_patterns = ref [] in
  let arm () =
    let { text; bound; example } =
      if flip ~p:0.1 ctx && !earlier_patterns <> []
      then pick ctx !earlier_patterns
      else (
        let drawn = pattern ~at_root:true ~constants ctx scrutinee_ty 3 ~binds:true in
        earlier_patterns := drawn :: !earlier_patterns;
        drawn)
    in
    let arm_env =
      List.fold_left (fun env (var, var_ty) -> bind env var var_ty) env bound
    in
    let guard = if flip ~p:0.3 ctx then [%string " when %{guard arm_env}"] else "" in
    [%string "| %{text}%{guard} -> %{result arm_env}"], example
  in
  List.split (repeat ?p ctx 1 max_arms (fun _ -> arm ()))
;;

(* Without a catch-all the match may fail, so a Match_failure handler goes around it. *)
let total_match ctx env scrutinee_ty ~bind ~result ~arms =
  if flip ~p:0.6 ctx
  then (
    let var = fresh ctx "m" in
    let other = result (bind env var scrutinee_ty) in
    fun scrutinee -> [%string "(match %{scrutinee} with %{arms} | %{var} -> %{other})"])
  else (
    let failed = result env in
    fun scrutinee ->
      [%string
        "(try (match %{scrutinee} with %{arms}) with Match_failure _ -> %{failed})"])
;;

(* Compilers evaluate the parts of a matched tuple in different orders. When that could change
   the output, the tuple is bound to a variable first. *)
let ordered_scrutinee ctx scrutinee_ty scrutinee =
  match scrutinee_ty with
  | (Pair _ | UTuple _) when shows_order ctx scrutinee ->
    let var = fresh ctx "s" in
    [%string "(let %{var} : %{scrutinee_ty#Ty} = %{scrutinee} in %{var})"]
  | _ -> scrutinee
;;

(* Types whose matches the compiler turns into comparisons of constants or array lengths. *)
let constant_scrutinee ctx =
  let numbers =
    [ Float; Int64 ]
    @ if !ox_mode && on "numbers" then List.filter has_constants newer_numbers else []
  in
  let only tys = Any { value_types with only = Some tys } in
  let boxed = List.filter (fun ty -> not (restricted ty)) in
  let scalars = pick ctx [ numbers; [ Char ] ] in
  let compared = function
    | UBool -> true
    | ty -> has_constants ty
  in
  let declared =
    List.filter_map
      (fun (decl, decl_def) ->
         let part_tys =
           match decl_def with
           | Record fields -> List.map (fun (field : record_field) -> field.ty) fields
           | URecord fields -> List.map snd fields
           | Variant constructors -> List.concat_map snd constructors
         in
         if List.exists compared part_tys then Some (Named decl) else None)
      (indexed_decls ctx)
  in
  let pair ty = if restricted ty then UTuple [ ty; ty ] else Pair (ty, ty) in
  let drawn shape () = draw_ty ctx shape in
  choose
    ctx
    ([ drawn (only scalars)
     ; drawn (only scalars)
     ; drawn (Option_of (only (boxed scalars)))
     ; drawn (Pair_of (only (boxed scalars), only (boxed scalars)))
     ; (fun () -> pair (draw_ty ctx (only (boxed scalars))))
     ]
     @ (if declared = [] then [] else [ (fun () -> pick ctx declared) ])
     @ (if !ox_mode && on "utuples"
        then [ (fun () -> pair (draw_ty ctx (only scalars))) ]
        else [])
     @ (if !ox_mode && on "ubools" then [ (fun () -> UBool) ] else [])
     @
     if on "arrays" then [ drawn (Arr_of 1); drawn (Arr_of 1); drawn (Arr_of 1) ] else []
    )
;;

let rec holds_array ctx = function
  | Arr _ -> true
  | List ty | Option ty | Or_null ty -> holds_array ctx ty
  | Pair (first, second) -> holds_array ctx first || holds_array ctx second
  | UTuple tys -> List.exists (holds_array ctx) tys
  | Named decl ->
    (match ctx.decls.(decl) with
     | URecord fields -> List.exists (fun (_, ty) -> holds_array ctx ty) fields
     | Record _ | Variant _ -> false)
  | _ -> false
;;

type constant_match =
  { scrutinee_ty : ty
  ; subject : string (* names the scrutinee in arms that match on it again *)
  ; code : string -> string (* the match on a given scrutinee *)
  ; examples : (unit -> string) list
  }

let draw_constant_match ctx env ty gen =
  let scrutinee_ty = constant_scrutinee ctx in
  let subject = fresh ctx "s" in
  let constants = ref [] in
  let results = ref [] in
  let examples = ref [] in
  (* Generated reads expect an array with at least one element, but an example can be empty,
     so arms do not use a variable that holds an array. *)
  let bind env var var_ty = if holds_array ctx var_ty then env else bind env var var_ty in
  let rec different_literal attempts =
    let drawn = literal ctx ty in
    if attempts > 0 && List.mem drawn !results
    then different_literal (attempts - 1)
    else (
      results := drawn :: !results;
      drawn)
  in
  let rec matched env ~nests =
    let result env =
      if flip ~p:0.12 ctx
      then gen.expr env ty
      else if nests && flip ~p:0.1 ctx
      then matched env ~nests:false subject
      else different_literal 3
    in
    let arms, arm_examples =
      match_arms
        ~p:0.85
        ctx
        env
        scrutinee_ty
        ~max_arms:8
        ~constants
        ~bind
        ~guard:(fun env -> gen.leaf env Bool)
        ~result
    in
    examples := arm_examples @ !examples;
    total_match ctx env scrutinee_ty ~bind ~result ~arms:(String.concat " " arms)
  in
  let code = matched env ~nests:true in
  { scrutinee_ty; subject; code; examples = !examples }
;;

let example_value ctx example =
  let value = example () in
  if flip ~p:0.3 ctx then hidden value else value
;;

(* A value drawn like any other almost never equals a constant in the patterns, so most
   matches get an example of one of their patterns. *)
let constant_match ctx env ty gen =
  let { scrutinee_ty; subject; code; examples } = draw_constant_match ctx env ty gen in
  let value =
    match new_scrutinee ctx env scrutinee_ty with
    | Some param ->
      request_examples ctx env param examples;
      param
    | None ->
      if flip ~p:0.1 ctx
      then ordered_scrutinee ctx scrutinee_ty (gen.expr env scrutinee_ty)
      else [%string "(%{example_value ctx (pick ctx examples)} : %{scrutinee_ty#Ty})"]
  in
  if Text.mentions (code "") subject
  then [%string "(let %{subject} = %{value} in %{code subject})"]
  else code value
;;

let pattern_match ctx env ty gen ~restore =
  let expr = gen.expr in
  let named =
    candidates ctx env (function
      | Named _ as named_ty -> Some named_ty
      | _ -> None)
  in
  let named = if named <> [] then named else candidates ctx env some_ty in
  let variants =
    List.filter_map
      (fun (decl, decl_def) ->
         match decl_def with
         | Variant constructors -> Some (decl, constructors)
         | _ -> None)
      (indexed_decls ctx)
  in
  let tuple = flip ~p:0.4 ctx in
  let nested = flip ~p:0.3 ctx in
  let alternative_scrutinee = function
    | Pair (first_ty, second_ty) when tuple ->
      Some (fun () -> [%string "%{expr env first_ty}, %{expr env second_ty}"])
    | Named decl when nested && List.mem_assoc decl variants ->
      Some (fun () -> match_in_match ctx env gen ~variants decl)
    | _ -> None
  in
  (* An exception arm catches what the scrutinee raises. *)
  let exn_arm = on "exits" && flip ~p:0.2 ctx in
  let scrutinee_ty, scrutinee, local =
    gen.scrutinee
      ~candidates:named
      ~alt:alternative_scrutinee
      (if exn_arm then { env with in_try = true } else env)
      (Any all_types)
  in
  let scrutinee =
    match scrutinee_ty with
    | Pair _ when tuple -> scrutinee
    | _ -> ordered_scrutinee ctx scrutinee_ty scrutinee
  in
  let arms, examples =
    match_arms
      ctx
      env
      scrutinee_ty
      ~max_arms:3
      ~constants:(ref [])
      ~bind:(bind_part local)
      ~guard:(fun arm_env -> expr arm_env Bool)
      ~result:(fun arm_env -> expr arm_env ty)
  in
  request_examples ctx env scrutinee examples;
  let in_arm = exn_arm && (not local) && not (restricted scrutinee_ty) in
  let arms =
    String.concat
      " "
      (if in_arm
       then arms @ [ [%string "| exception Exit -> %{restore}%{expr env ty}"] ]
       else arms)
  in
  let whole =
    total_match
      ctx
      env
      scrutinee_ty
      ~arms
      ~bind:(bind_part local)
      ~result:(fun arm_env -> expr arm_env ty)
      scrutinee
  in
  if exn_arm && not in_arm
  then [%string "(try %{whole} with Exit -> %{restore}%{expr env ty})"]
  else whole
;;

let opaque env ty gen =
  if on "opaque"
  then [%string "(Sys.opaque_identity %{gen.expr env ty})"]
  else gen.expr env ty
;;

let first_of_pair ctx env ty gen =
  let pairs =
    candidates ctx env (function
      | Pair (first_ty, _) as pair_ty when first_ty = ty -> Some pair_ty
      | _ -> None)
  in
  let _, pair = gen.of_shape ~candidates:pairs env (Pair_of (Is ty, Any value_types)) in
  [%string "(fst %{pair})"]
;;

let second_of_pair ctx env ty gen =
  let pairs =
    candidates ctx env (function
      | Pair (_, second_ty) as pair_ty when second_ty = ty -> Some pair_ty
      | _ -> None)
  in
  let _, pair = gen.of_shape ~candidates:pairs env (Pair_of (Any value_types, Is ty)) in
  [%string "(snd %{pair})"]
;;

let list_fold ctx env ty gen =
  let expr = gen.expr in
  let acc = fresh ctx "acc" in
  let elem, step =
    Params.with_list_element ctx env gen (fun step_env ->
      expr (bind_varying step_env acc ty) ty)
  in
  let init = expr env ty in
  [%string
    "(List.fold_left (fun (%{acc} : %{ty#Ty}) (%{elem.name} : %{elem.param_ty#Ty}) -> \
     %{step}) %{init} %{elem.argument})"]
;;

let field_reads env ty gen decls =
  List.concat_map
    (fun (decl, decl_def) ->
       match decl_def with
       | Record fields ->
         List.filter_map
           (fun (field : record_field) ->
              if field.ty = ty
              then
                Some
                  (fun () ->
                    (* A local record's field is local unless it is immediate. *)
                    let record =
                      if immediate field.ty
                      then (
                        let _, record, _ = gen.scrutinee env (Is (Named decl)) in
                        record)
                      else gen.expr env (Named decl)
                    in
                    [%string "(%{record}).%{field.name}"])
              else None)
           fields
       | URecord fields ->
         List.filter_map
           (fun (field, field_ty) ->
              if field_ty = ty
              then (
                let dot = ox_syntax ".#" "." in
                Some (fun () -> [%string "(%{gen.expr env (Named decl)})%{dot}%{field}"]))
              else None)
           fields
       | Variant _ -> [])
    decls
;;

let array_reads ctx env ty gen =
  let expr = gen.expr in
  let readable =
    on "arrays"
    &&
    if !ox_mode
    then
      is_num ty
      ||
      match ty with
      | Arr _ | UBool -> true
      | UTuple component_tys -> on "arrays" && array_product component_tys
      | Named _ -> array_elem ctx ty
      | _ -> false
    else not (restricted ty)
  in
  if not readable
  then []
  else
    [ (fun () ->
        let array = fresh ctx "a" in
        [%string
          "(let %{array} = %{expr env (Arr ty)} in array_get %{array} ((%{expr env Int} \
           land max_int) mod array_length %{array}))"])
    ]
;;

let variant_upcasts env ty gen =
  List.filter_map
    (fun (child, parent) ->
       if Named child = ty
       then
         Some
           (fun () ->
             [%string
               "(%{gen.expr env (Named parent)} : t%{parent#Int} :> t%{child#Int})"])
       else None)
    !Declared.extended_variants
;;

(* Both branches are equal, so the optimizer can join them. *)
let identical_branches env ty gen =
  if on "identical_branches"
  then
    [ (fun () ->
        let condition = gen.expr env Bool in
        let branch = gen.expr env ty in
        [%string "(if %{condition} then %{branch} else %{branch})"])
    ]
  else []
;;

(* Guards that write to the matched record. Which arm runs after such a write is
   unspecified, so the match's value is dropped and only a crash shows. *)
let guard_writes ctx env ty gen =
  let expr = gen.expr in
  let decl, mutable_fields = pick ctx (mutable_records ctx) in
  let record = fresh ctx "s" in
  let inner = pure env in
  let arm () =
    let { text = pattern; bound; _ } =
      pattern ~at_root:true ctx (Named decl) 3 ~binds:true
    in
    let arm_env = bind_all inner bound in
    let guard =
      if flip ~p:0.7 ctx
      then (
        let field = pick ctx mutable_fields in
        [%string
          " when (%{record}.%{field.name} <- %{expr arm_env field.ty}; %{expr arm_env \
           Bool})"])
      else ""
    in
    [%string "| %{pattern}%{guard} -> %{expr arm_env Int}"]
  in
  let arms = String.concat " " (List.init (int_in ctx 2 4) (fun _ -> arm ())) in
  [%string
    "(ignore (Sys.opaque_identity (let %{record} = %{fresh_record ctx inner gen decl} in \
     match %{record} with %{arms} | _ -> 0)); %{expr env ty})"]
;;

let generic ctx env ty gen =
  [ (fun () -> if_then_else env ty gen)
  ; (fun () -> let_binding ctx env ty gen)
  ; (fun () -> application ctx env ty gen)
  ; (fun () -> applied_lambda ctx env ty gen)
  ; (fun () -> list_match ctx env ty gen)
  ; (fun () -> option_match ctx env ty gen)
  ; (fun () -> pair_destructure ctx env ty gen)
  ; (fun () -> accumulating_recursion ctx env ty gen)
  ; (fun () -> non_tail_recursion ctx env ty gen)
  ; (fun () -> exit_handler ctx env ty gen)
  ; (fun () ->
      with_rollback ctx env (fun restore -> pattern_match ctx env ty gen ~restore))
  ; (fun () -> constant_match ctx env ty gen)
  ]
  @ (if restricted ty
     then []
     else
       [ (fun () -> opaque env ty gen)
       ; (fun () -> first_of_pair ctx env ty gen)
       ; (fun () -> second_of_pair ctx env ty gen)
       ; (fun () -> list_fold ctx env ty gen)
       ])
  @ gate
      (on "mutables" && mutable_records ctx <> [])
      [ (fun () -> guard_writes ctx env ty gen) ]
  @ field_reads env ty gen (indexed_decls ctx)
  @ array_reads ctx env ty gen
  @ Ox.forms ctx env ty gen
  @ Layouts.forms ctx env ty gen
  @ gate
      env.in_try
      [ (fun () -> Assigns.maybe_assign_before ctx env ty gen (raise_at ctx ty)) ]
  @ Locals.forms ctx env ty gen
  @ Partial.forms ctx env ty gen
  @ Side_effects.forms ctx env ty gen
  @ Effects.forms ctx env ty gen
  @ Laziness.forms ctx env ty gen
  @ Letops.forms ctx env ty gen
  @ Rec_values.forms ctx env ty gen
  @ Strings.forms ctx env ty gen
  @ Gadt.forms ctx env ty gen
  @ boost (variant_upcasts env ty gen)
  @ Atomics.forms ctx env ty gen
  @ Objects.forms ctx env ty gen
  @ Bigarrays.forms ctx env ty gen
  @ Memory.forms ctx env ty gen
  @ Arrayops.forms ctx env ty gen
  @ Comprehensions.forms ctx env ty gen
  @ Simd.forms ctx env ty gen
  @ Functors.forms ctx env ty gen
  @ Rec_modules.forms ctx env ty gen
  @ Includes.forms ctx env ty gen
  @ Stress.forms ctx env ty gen
  @ Polyvariants.forms ctx env ty gen
  @ Exceptions.forms ctx env ty gen
  @ Inline_records.forms ctx env ty gen
  @ boost (identical_branches env ty gen)
  @ Loops.forms ctx env ty gen
  @ Assigns.forms ctx env ty gen
  @ Live_across.forms ctx env ty gen
;;
