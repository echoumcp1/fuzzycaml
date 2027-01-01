open Config
open Ty
open Printer
open Prelude
open Ctx
open Gen_ty
open Literal
open Env
open Expr

let health_checks_off =
  [ Hegel.Settings.Too_slow
  ; Test_cases_too_large
  ; Large_initial_test_case
  ; Filter_too_much
  ]
;;

let module_boundary = "(* module boundary *)\n"

let assemble items =
  String.concat
    ""
    (List.map snd (Emi.without_unused items ~used_by:(Places.code_of_changes ())))
;;

let decl_names index decl =
  let without_backquote name =
    if name.[0] = '`' then String.sub name 1 (String.length name - 1) else name
  in
  [%string "t%{index#Int}"]
  ::
  (match decl with
   | Record fields -> List.map (fun field -> field.name) fields
   | Record_unboxed_product fields -> List.map fst fields
   | Variant constructors ->
     List.map (fun (constructor, _) -> without_backquote constructor) constructors)
;;

let preference tc feature = if on feature then Draw.pick tc [ 0.3; 0.6; 1. ] else 0.
let prefers_functions () = on "repeated_values" && on "varied_args"

let new_ctx tc =
  (* The conditions in a top-level value are evaluated only once, so one branch of each never
     runs. In a function with several calls, both can run. *)
  let varied_args_chance =
    let chance = preference tc "varied_args" in
    if prefers_functions () then Float.max 0.8 chance else chance
  in
  let live_across_chance = preference tc "live_across" in
  { tc
  ; next = 0
  ; decls = [||]
  ; effects = []
  ; used = Hashtbl.create 64
  ; decides = Hashtbl.create 64
  ; all_mutable_vars = []
  ; let_mutables = []
  ; local_bindings = 0
  ; varied_args_chance
  ; live_across_chance
  }
;;

(* A dotted feature is listed when its parent is. *)
let listed_in names f =
  List.mem f names
  ||
  match String.index_opt f '.' with
  | Some i -> List.mem (String.sub f 0 i) names
  | None -> false
;;

(* Clears the state of the previous program and draws which features this one
   uses. *)
let start_program ~ox ~effect_syntax tc =
  if not (Draw.replaying ()) then Draw.recorded := [];
  Draw.captured := [];
  if not !erase then Emi.regions := [];
  ox_mode := ox;
  let { forced; pool; chance } = !swarm in
  let chance_of feature =
    (* Only props mode replaces code that never runs, so more of its programs need some. *)
    if feature = "no_dead_code" && !props then chance /. 2. else chance
  in
  let drawn =
    List.filter
      (fun feature ->
         (listed_in pool feature && Draw.bool ~p:(chance_of feature) tc)
         || listed_in forced feature)
      all_features
  in
  (* The code around a local often drops what was read from it, unless the program calls
     [track]. So [observe] gets a second chance in programs with locals. This is drawn even
     if it is not needed. Otherwise the draws after it would move when the shrinker turns
     [observe] off, and the failure would usually be lost. *)
  let second_chance =
    ox && listed_in pool "observe" && Draw.bool ~p:(chance_of "observe") tc
  in
  let drawn =
    if second_chance && List.mem "locals" drawn && not (List.mem "observe" drawn)
    then "observe" :: drawn
    else drawn
  in
  (* [no_dead_code] needs other features. It turns them on, unless this run may not use
     them. *)
  let needed =
    if List.mem "no_dead_code" drawn
    then List.filter (listed_in (pool @ forced)) needed_without_dead_code
    else []
  in
  features
  := List.filter
       (fun feature -> List.mem feature drawn || List.mem feature needed)
       all_features;
  effect_syntax_on := effect_syntax;
  Declared.reset ();
  Places.start_program ();
  conversions := [];
  printers.names <- [];
  observers.names <- [];
  Reader.readers := [];
  Memory.externals := []
;;

(* The program's top-level items in reverse order, each with the names it
   declares, so that [assemble] can drop the ones nothing uses. *)
type items = { mutable items : (string list * string) list }

let add_item items ?(names = []) text = items.items <- (names, text) :: items.items

let declare ctx items decl =
  let index = Array.length ctx.decls in
  ctx.decls <- Array.append ctx.decls [| decl |];
  Declared.not_first_order
  := Array.append
       !Declared.not_first_order
       [| (match decl with
           | Record fields -> List.exists (fun field -> has_unboxed field.ty) fields
           | Record_unboxed_product _ -> true
           | Variant constructors ->
             List.exists (fun (_, args) -> List.exists has_unboxed args) constructors)
       |];
  Declared.unboxed_records
  := Array.append
       !Declared.unboxed_records
       [| (match decl with
           | Record_unboxed_product _ -> true
           | _ -> false)
       |];
  let held_types =
    match decl with
    | Record fields -> List.map (fun field -> field.ty) fields
    | Record_unboxed_product fields -> List.map snd fields
    | Variant constructors -> List.concat_map snd constructors
  in
  Declared.unmarshalable
  := Array.append
       !Declared.unmarshalable
       [| List.mem_assoc index !Declared.extensions
          || not (List.for_all marshalable held_types)
       |];
  let parent =
    Option.map
      (fun parent ->
         match ctx.decls.(parent) with
         | Variant constructors -> parent, constructors
         | Record _ | Record_unboxed_product _ -> assert false)
      (List.assoc_opt index !Declared.extended_variants)
  in
  add_item items ~names:(decl_names index decl) (declaration ?parent index decl);
  index
;;

let maybe_split ctx items =
  if flip ~p:(if on "modules" then 0.3 else 0.) ctx then add_item items module_boundary
;;

let declare_types ctx items ~ox =
  let unboxed_records = ox && on "unboxed_records" in
  ignore
  @@ repeat ctx 0 4 (fun _ ->
    maybe_split ctx items;
    (* Declared first, so the record below may hold it. *)
    if unboxed_records && flip ~p:0.3 ctx
    then
      ignore
        (declare
           ctx
           items
           (Record_unboxed_product
              (List.init (int_in ctx 1 3) (fun _ ->
                 ( fresh ctx "uf"
                 , match decode ctx { all_types with depth = 1 } with
                   | Or_null _ -> Int
                   | field_ty -> field_ty )))));
    let decl = gen_decl ctx in
    let index = declare ctx items decl in
    match decl with
    (* An unboxed record holds at most 254 values. *)
    | Record fields when unboxed_records && (not (Literal.big_record fields)) && flip ctx
      ->
      let unboxed =
        declare
          ctx
          items
          (Record_unboxed_product
             (List.map (fun field -> "u" ^ field.name, field.ty) fields))
      in
      Declared.unboxed_versions := (index, unboxed) :: !Declared.unboxed_versions
    | _ -> ())
;;

(* Callbacks the runtime runs at allocations and major cycles, including in the
   middle of an effect operation. They grow the current stack, for the first
   hundred calls and then at every power of two, so that programs that allocate
   a lot are not slowed down by their callbacks. Inside
   [attempt] the first one raises [Sys.Break], after which [attempt] runs [f]
   again. [f] is pure, so where the exception hit does not change the result. *)
let interrupt_callbacks ctx items =
  let depth = pick ctx [ 10; 1000; 100000 ] in
  (* [arm] sets and clears [armed] inside [run], so a callback that fires on either side
     of it cannot raise outside the handler. *)
  let attempt_raising run =
    [%string
      "let attempt f = let arm () = armed := true; match f () with v -> armed := false; \
       v | exception e -> armed := false; raise e in match %{run} with v -> v | \
       exception Sys.Break -> f ()\n"]
  in
  (* OxCaml raises an exception from a callback only inside
     [Sys.with_async_exns], which upstream lacks. The erased version is built by
     both, so there [attempt] never arms the callbacks. *)
  let attempt =
    if !ox_mode
    then ox_syntax (attempt_raising "Sys.with_async_exns arm") "let attempt f = f ()\n"
    else attempt_raising "arm ()"
  in
  add_item
    items
    [%string
      "let rec interrupt n = if n = 0 then 0 else 1 + interrupt (n - 1)\n\
       let armed = ref false\n\
       let interrupts = ref 0\n\
       let interrupt () = incr interrupts; if !interrupts < 100 || !interrupts land \
       (!interrupts - 1) = 0 then ignore (Sys.opaque_identity (interrupt %{depth#Int})); \
       if !armed then (armed := false; raise Sys.Break)\n\
       %{attempt}"];
  if flip ctx then add_item items "let () = ignore (Gc.create_alarm interrupt)\n"
;;

(* Memprof runs its callbacks at sampled allocations, so they interrupt or
   collect anywhere, including inside a fiber or in the middle of an effect
   operation. The program's own collections are rare and sit elsewhere. Memprof
   fails on 5.0 to 5.2. Returns whether the callbacks collect. *)
let memprof_callbacks ctx items =
  let interrupts = on "interrupts" && flip ctx in
  let collects = on "gc" && flip ctx in
  if interrupts || collects
  then (
    let collect, rate =
      if collects
      then (
        let cheap collect () = collect, pick ctx [ "0.0001"; "0.001"; "0.01" ] in
        choose
          ctx
          [ cheap "Gc.minor (); "
          ; cheap "Gc.minor (); "
          ; cheap "ignore (Gc.major_slice 0); "
          ; (fun () -> full_collection "Gc.full_major" ^ "; ", "0.0001")
          ])
      else "", pick ctx [ "0.001"; "0.01"; "0.1"; "1." ]
    in
    let callback =
      [%string
        "(fun _ -> %{collect}%{if interrupts then \"interrupt (); \" else \"\"}None)"]
    in
    (* Each sample copies the call stack, which is slow in a deep recursion. The limit is
       opaque because ox-main crashes on a constant one with [-dflambda-invariants]. *)
    add_item
      items
      [%string
        "let () = try ignore (Gc.Memprof.start ?callstack_size:(Sys.opaque_identity \
         (Some 10)) ~sampling_rate:%{rate} { Gc.Memprof.null_tracker with alloc_minor = \
         %{callback}; alloc_major = %{callback} }) with Failure _ -> ()\n"]);
  collects
;;

let declare_effects ctx items =
  ctx.effects
  <- repeat ctx 1 3 (fun _ ->
       let constructor = fresh ctx "E" in
       let base () =
         choose
           ctx
           [ (fun () -> Int); (fun () -> Bool); (fun () -> first_order_type ctx) ]
       in
       let arg = base () in
       let result = base () in
       add_item
         items
         ~names:[ constructor ]
         [%string
           "type _ Effect.t += %{constructor} : %{arg#Ty} -> %{result#Ty} Effect.t\n"];
       { constructor; arg; result })
;;

(* Global atomics, which statements between the top-level values update. *)
let atomic_globals ctx items env =
  List.init
    (if on "atomics" then int_in ctx 0 2 else 0)
    (fun _ ->
       let global = fresh ctx "g" in
       let ty =
         choose
           ctx
           [ (fun () -> Int); (fun () -> Bool); (fun () -> first_order_type ctx) ]
       in
       add_item
         items
         ~names:[ global ]
         [%string "let %{global} : %{ty#Ty} Atomic.t = Atomic.make %{literal ctx ty}\n"];
       env := bind !env [%string "(Atomic.get %{global})"] ty;
       global, ty)
;;

(* The functions that [Ty.convert] names. A conversion between two of these
   types is in the module of the earlier one. *)
let conversion_definitions () =
  let stdlib_order = [ Int64; Num Nativeint; Num Int32; Float; Int ] in
  let index ty = Option.get (List.find_index (( = ) ty) stdlib_order) in
  String.concat
    ""
    (List.rev_map
       (fun (name, (from_ty, to_ty)) ->
          let from_ty, to_ty =
            if !erase then boxed_of from_ty, boxed_of to_ty else from_ty, to_ty
          in
          if from_ty = to_ty
          then [%string "let %{name} (x : %{from_ty#Ty}) = x\n"]
          else if !erase && List.mem from_ty stdlib_order && List.mem to_ty stdlib_order
          then (
            (* Upstream has no primitives named like these, so the erased version
               converts through the standard library. *)
            let module_of ty = String.capitalize_ascii (num_name ty) in
            let fn =
              if index from_ty < index to_ty
              then module_of from_ty ^ ".to_" ^ num_name to_ty
              else module_of to_ty ^ ".of_" ^ num_name from_ty
            in
            [%string "let %{name} (x : %{from_ty#Ty}) : %{to_ty#Ty} = %{fn} x\n"])
          else
            [%string
              "external %{name} : %{from_ty#Ty} -> %{to_ty#Ty} = \"%%{num_name \
               to_ty}_of_%{num_name from_ty}\"\n"])
       !conversions)
;;

type varied_param =
  { param : string
  ; param_ty : ty
  ; first : string (* its value in the first call *)
  ; second : string option (* its value in one later call *)
  }

let program ~ox ~effect_syntax tc =
  start_program ~ox ~effect_syntax tc;
  let ctx = new_ctx tc in
  let enabled = String.concat " " !features in
  let head = [%string "(* features: %{enabled} *)\n%{prelude ()}"] in
  let items = { items = [] } in
  declare_types ctx items ~ox;
  let type_declarations = items.items in
  items.items <- [];
  if on "interrupts" then interrupt_callbacks ctx items;
  let collecting_callbacks = memprof_callbacks ctx items in
  let depth = int_in ctx 3 7 in
  if on "effects" then declare_effects ctx items;
  let env =
    ref
      { vars = []
      ; locals = []
      ; in_try = false
      ; toplevel_exits = false
      ; handled_effects = []
      ; mutable_vars = []
      ; in_fun = false
      ; observable = true
      ; varying = []
      ; param_requests = None
      ; path = None
      }
  in
  let globals = atomic_globals ctx items env in
  let update_global (global, ty) =
    let expr = (gen ctx (depth - 1)).expr in
    add_item
      items
      [%string
        "let () = %{Atomics.update ctx !env (Atomics.atomic global ty) expr}\n\
         let () = print_endline (%{short_printer ty} (Atomic.get %{global}))\n"]
  in
  (* A group contains many expressions, so each one is less deep. *)
  let group_gen = gen ctx (depth - 3) in
  let gen = gen ctx depth in
  let upcast_candidates =
    match !Declared.extended_variants with
    | (child, _) :: _ -> [ Named child ]
    | [] -> []
  in
  let add_value ty value =
    let var = fresh ctx "v" in
    add_item
      items
      [%string
        "let %{var} : %{ty#Ty} = %{value}\n\
         let () = print_endline (%{short_printer ty} %{var})\n"];
    env := bind !env var ty
  in
  let add_recursive_modules () =
    let ty = first_order_type ctx in
    let group = Recursive_modules.group ctx !env ty group_gen in
    let result ty call = Places.mark ctx ty (Form.mark "recursive_module" call) in
    add_item items ~names:group.names group.items;
    add_value ty (result ty group.entry_call);
    List.iter
      (fun (call_ty, call) ->
         let call = result call_ty call in
         add_item
           items
           (if first_order call_ty && not (restricted call_ty)
            then [%string "let () = print_endline (%{short_printer call_ty} %{call})\n"]
            else [%string "let _ : %{call_ty#Ty} = %{call}\n"]))
      group.other_calls;
    env := bind_all !env group.exports
  in
  (* The result of a match deep in an expression is often lost, so a wrong arm would not
     show. These matches run on several examples and print every result. *)
  let add_constant_match () =
    let ty = if flip ctx then first_order_type ctx else Int in
    let { Generic.scrutinee_ty; subject; code; examples } =
      Generic.draw_constant_match ctx (closure !env) ty (Expr.gen ctx 1)
    in
    let matched = Places.mark ctx ty (Form.mark "constant_match" (code subject)) in
    let show_case = fresh ctx "case" in
    add_item
      items
      ~names:[ show_case ]
      [%string
        "let %{show_case} (%{subject} : %{scrutinee_ty#Ty}) = %{printer ty} (%{matched} \
         : %{ty#Ty})\n"];
    (* The order must not depend on the text, which differs in the erased version. *)
    let shown = ref [] in
    let show value =
      if not (List.mem value !shown)
      then (
        shown := value :: !shown;
        add_item items [%string "let () = print_endline (%{show_case} %{value})\n"])
    in
    List.iter
      (fun example ->
         List.iter show (repeat ctx 0 3 (fun _ -> Generic.example_value ctx example)))
      examples
  in
  let expression env =
    let toplevel_exits = on "toplevel_exits" && flip ctx in
    let raising = if toplevel_exits then Exits.raising_call ctx env else None in
    let toplevel_exits =
      toplevel_exits && (Option.is_some raising || not (without_dead_code ()))
    in
    let env =
      Option.fold raising ~none:env ~some:(fun { Branches.if_false; _ } -> if_false)
    in
    let unboxed = flip ~p:(if ox && on "layouts" then 0.3 else 0.) ctx in
    let ordinary () =
      gen.of_shape
        ~candidates:upcast_candidates
        ~p:0.5
        { env with toplevel_exits }
        (Any { first_order_types with unboxed })
    in
    let ty, rhs =
      if flip ~p:(0.7 *. ctx.live_across_chance) ctx
      then (
        let ty =
          draw_ty ctx ~candidates:[ Int; String; Float ] ~p:0.6 (Any first_order_types)
        in
        let ty = if Live_across.can_show env ty then ty else Int in
        let handlers = Effects.forms ctx env ty gen in
        let across =
          form "live_across" (fun () ->
            Live_across.across ctx { env with toplevel_exits } ty gen)
        in
        let rhs = if handlers <> [] && flip ctx then choose ctx handlers else across () in
        ty, Places.mark ctx ty rhs)
      else ordinary ()
    in
    let rhs =
      match raising with
      | None -> rhs
      | Some { condition; _ } ->
        [%string "if %{condition} then %{raise_at ctx ty} else %{rhs}"]
    in
    let rhs =
      if toplevel_exits
      then
        with_rollback ctx env (fun restore ->
          [%string "(try %{rhs} with Exit -> %{restore}%{literal ctx ty})"])
      else rhs
    in
    ty, rhs
  in
  let add_expression () =
    let ty, rhs = expression !env in
    add_value ty rhs
  in
  (* A new function with a first call, and then one call for each parameter that changes only
     that argument. Every parameter decides something, so that the calls take different
     paths. *)
  let add_function_with_varied_args () =
    let fn = fresh ctx "f" in
    let requested_calls = ref [] in
    let call_adder { param; first; _ } =
      if on "requested_calls"
      then
        Some
          (fun argument ->
            let call = param, argument in
            let repeated = argument = first || List.mem call !requested_calls in
            if List.length !requested_calls < 5 && not repeated
            then requested_calls := call :: !requested_calls)
      else None
    in
    let draw_param param_ty =
      let param = fresh ctx "p" in
      let draw () = Draw.with_draws (fun () -> literal ctx param_ty) in
      let first, first_draws = draw () in
      let second =
        span ctx (fun () -> if flip ~p:0.85 ctx then Some (draw ()) else None)
      in
      let second =
        match second with
        | Some (value, draws) when compare draws first_draws <> 0 -> Some value
        | _ -> None
      in
      { param; param_ty; first; second }
    in
    let body_adds_params = on "requested_params" && flip ~p:0.8 ctx in
    let params =
      repeat
        ctx
        (if body_adds_params then 0 else 1)
        (if body_adds_params then 2 else 3)
        (fun _ ->
           draw_param (draw_ty ctx ~candidates:[ Int ] ~p:0.4 (Any first_order_types)))
    in
    let body_env =
      List.fold_left
        (fun env param ->
           bind_varying
             ~known_value:param.first
             ?add_call:(call_adder param)
             env
             param.param
             param.param_ty)
        !env
        params
    in
    let attribute = pick ctx [ ""; "[@inline never]"; "[@inline]" ] in
    let requested = ref [] in
    let add_param param_ty =
      let param = draw_param param_ty in
      { param = param.param
      ; param_ty
      ; varying_param =
          Some { known_value = Some param.first; seen = []; add_call = call_adder param }
      ; data = param
      }
    in
    let param_requests =
      if body_adds_params
      then
        Some
          (Requests
             { requested
             ; limit = (if on "requested_calls" then 4 else 3) - List.length params
             ; varied_calls = true
             ; accepts = (fun ty -> first_order ty && not (restricted ty))
             ; add_param
             ; add_param_for = None
             })
      else None
    in
    let ty, body = expression { body_env with param_requests } in
    let params = params @ List.rev_map (fun { data; _ } -> data) !requested in
    List.iter
      (fun param ->
         match call_adder param with
         | Some add_call
           when flip ~p:0.9 ctx
                && param.second = None
                && not (List.mem_assoc param.param !requested_calls) ->
           add_call (literal ctx param.param_ty)
         | _ -> ())
      params;
    let use_param body { param; param_ty; first; _ } =
      if Hashtbl.mem ctx.decides param
      then body
      else (
        let condition =
          if restricted param_ty || ((not (on "requested_calls")) && flip ~p:0.3 ctx)
          then [%string "%{hash param_ty param} land 1 = 0"]
          else equals param_ty param first
        in
        let other = gen.leaf body_env ty in
        if Hashtbl.mem ctx.used param
        then (
          let result = fresh ctx "r" in
          [%string
            "(let %{result} : %{ty#Ty} = %{body} in if %{condition} then %{result} else \
             %{other})"])
        else [%string "(if %{condition} then %{body} else %{other})"])
    in
    let body = List.fold_left use_param body params in
    let decls =
      if params = []
      then "()"
      else
        Bindings.param_decls
          (List.map (fun { param; param_ty; _ } -> param, param_ty) params)
    in
    add_item
      items
      ~names:[ fn ]
      [%string "let%{attribute} %{fn} %{decls} : %{ty#Ty} = %{body}\n"];
    let call = function
      | [] -> fn ^ " ()"
      | arguments ->
        String.concat " " (fn :: List.map (fun (_, argument) -> paren argument) arguments)
    in
    let first_arguments = List.map (fun { param; first; _ } -> param, first) params in
    add_value ty (call first_arguments);
    let show_call changed argument =
      let arguments =
        List.map
          (fun (param, first) -> param, if param = changed then argument else first)
          first_arguments
      in
      add_item
        items
        [%string "let () = print_endline (%{short_printer ty} (%{call arguments}))\n"]
    in
    List.iter (fun { param; second; _ } -> Option.iter (show_call param) second) params;
    List.iter
      (fun (param, argument) -> show_call param argument)
      (List.rev !requested_calls)
  in
  (* A new function where each condition comes with a call for each branch. *)
  let add_function_without_dead_code draw_body =
    let fn = fresh ctx "f" in
    let requested = ref [] in
    let max_params = 12 in
    let accepts ty = first_order ty && not (restricted ty) in
    let rec calls = { params = []; later = []; reserved = []; can_add_param; new_param }
    and can_add_param ty = accepts ty && List.length calls.params < max_params
    and add_called_param ?first ty =
      let first =
        match first with
        | Some first -> first
        | None -> Branches.draw_concrete ctx ty
      in
      let param = { called_name = fresh ctx "p"; called_ty = ty; first } in
      calls.params <- param :: calls.params;
      param
    and new_param ?first ty =
      if can_add_param ty
      then (
        let param = add_called_param ?first ty in
        requested := as_variable param :: !requested;
        Some param)
      else None
    and as_variable { called_name; called_ty; first } =
      { param = called_name
      ; param_ty = called_ty
      ; varying_param = Some { known_value = Some first.code; seen = []; add_call = None }
      ; data = ()
      }
    in
    let param_requests =
      { requested
      ; limit = max_params / 2 (* The other half is for conditions. *)
      ; accepts
      ; varied_calls = false
      ; add_param = (fun ty -> as_variable (add_called_param ty))
      ; add_param_for =
          Some (fun ty constant -> as_variable (add_called_param ~first:constant ty))
      }
    in
    let path = { calls; reaching = [ [] ]; conditions = []; fixed = [] } in
    let attribute = pick ctx [ ""; "[@inline never]"; "[@inline]" ] in
    let param_requests = Some (Requests param_requests) in
    let ty, body = draw_body { !env with param_requests; path = Some path } in
    (* A form can add a parameter and then raise [Inapplicable], which leaves the
       parameter without a use. *)
    let params =
      List.filter
        (fun { called_name; _ } ->
           Text.mentions body called_name || Emi.replacement_mentions called_name)
        (List.rev calls.params)
    in
    let decls =
      if params = []
      then "()"
      else
        Bindings.param_decls
          (List.map (fun { called_name; called_ty; _ } -> called_name, called_ty) params)
    in
    add_item
      items
      ~names:[ fn ]
      [%string "let%{attribute} %{fn} %{decls} : %{ty#Ty} = %{body}\n"];
    calls.params <- params;
    let call arguments =
      if params = []
      then fn ^ " ()"
      else
        String.concat
          " "
          (fn
           :: List.map
                (fun { called_name; _ } ->
                   paren (Branches.argument calls arguments called_name).code)
                params)
    in
    add_value ty (call []);
    let later = List.rev calls.later in
    calls.later <- [];
    List.iter (Branches.add_call calls) later;
    let later = List.rev calls.later in
    let print_result call = [%string "print_endline (%{short_printer ty} (%{call}))"] in
    if List.compare_length_with later 3 <= 0
    then
      List.iter
        (fun arguments ->
           add_item items [%string "let () = %{print_result (call arguments)}\n"])
        later
    else (
      (* Many calls with every argument would take more text than the function. *)
      let print_call = "print_" ^ fn in
      let names = List.map (fun { called_name; _ } -> called_name) params in
      let optional_params =
        List.map
          (fun { called_name; called_ty; first } ->
             [%string "?(%{called_name} : %{called_ty#Ty} = %{first.code})"])
          params
      in
      let call_with_params = String.concat " " (fn :: names) in
      add_item
        items
        ~names:[ print_call ]
        [%string
          "let %{print_call} %{String.concat \" \" optional_params} () = %{print_result \
           call_with_params}\n"];
      let passed arguments (name : string) =
        List.assoc_opt name arguments
        |> Option.map (fun (value : concrete_value) ->
          [%string "~%{name}:%{paren value.code} "])
      in
      List.iter
        (fun arguments ->
           let changed = List.filter_map (passed arguments) names in
           add_item
             items
             [%string "let () = %{print_call} %{String.concat \"\" changed}()\n"])
        later)
  in
  let constant_match env =
    let ty = if flip ctx then first_order_type ctx else Int in
    let gen = Expr.gen ctx 1 in
    ( ty
    , choose
        ctx
        [ form "constant_match" (fun () -> Generic.constant_match_in_calls ctx env ty gen)
        ]
      |> Places.mark ctx ty )
  in
  let updated_global (global, ty) env =
    let expr = (Expr.gen ctx (depth - 1)).expr in
    let update = Atomics.update ctx env (Atomics.atomic global ty) expr in
    ty, [%string "(%{update}; Atomic.get %{global})"]
  in
  (* A function with a few calls is shorter than most other values, so a program that prefers
     such functions gets more of them. Without dead code, functions have more calls. *)
  let another_value =
    if prefers_functions () && not (without_dead_code ()) then 0.76 else 0.7
  in
  ignore
  @@ repeat ~p:another_value ctx 2 8 (fun _ ->
    ctx.local_bindings <- 0;
    maybe_split ctx items;
    let matches = flip ~p:0.4 ctx in
    if matches
    then
      if without_dead_code ()
      then add_function_without_dead_code constant_match
      else add_constant_match ();
    if flip ~p:(if on "recursive_modules" then 0.15 else 0.) ctx
    then add_recursive_modules ();
    if flip ~p:0.4 ctx && globals <> []
    then (
      let global = pick ctx globals in
      (* Each call of the function updates the global. An update such as [s ^ s] could double
         a string or a list each time. *)
      if without_dead_code () && Atomics.fixed_size (snd global)
      then add_function_without_dead_code (updated_global global)
      else update_global global);
    if flip ~p:(if on "includes" then 0.2 else 0.) ctx
    then (
      let text, vars = Includes.toplevel ctx !env gen in
      add_item items (Places.mark_items ctx "toplevel_include" text);
      env := bind_all !env vars);
    (* Some matches take the place of a value, so that programs stay the same size. *)
    if (not matches) || flip ~p:0.4 ctx
    then
      if without_dead_code () && flip ~p:0.8 ctx
      then add_function_without_dead_code expression
      else if without_dead_code ()
      then add_expression ()
      else if flip ~p:ctx.varied_args_chance ctx
      then add_function_with_varied_args ()
      else add_expression ());
  (* Interrupt callbacks allocate, and collecting ones may run finalizers that
     do, which a zero_alloc test would see. *)
  if !props && (not (on "interrupts")) && not collecting_callbacks
  then
    ignore
    @@ repeat ctx 0 2 (fun _ ->
      ctx.local_bindings <- 0;
      maybe_split ctx items;
      add_item items (Zero_alloc.test ctx !env gen));
  if on "side_effects"
  then add_item items "let () = print_endline (string_of_int !ticks)\n";
  if on "order" then add_item items "let () = print_endline (string_of_int !trace)\n";
  if on "observe" || on "assigns"
  then add_item items "let () = print_endline (string_of_int !obs)\n";
  let source =
    head
    ^ conversion_definitions ()
    ^ Memory.declarations ()
    ^ assemble
        (List.rev_append
           type_declarations
           (Printer.definitions () @ Reader.definitions () @ List.rev items.items))
  in
  if not !erase
  then (
    Form.require_in tc source;
    Emi.regions
    := List.map
         (fun (region : Emi.region) ->
            { region with replacement = Form.without_markers region.replacement })
         !Emi.regions);
  Form.without_markers source
;;

(* The erased version is also compiled without optimization hints, as a
   reference that the optimizer has little to work with. *)
let unhinted =
  Markers.without_all
    [ "[@inline never]"
    ; "[@inline always]"
    ; "[@inline]"
    ; "[@inlined never]"
    ; "[@inlined]"
    ; "[@specialise]"
    ; "[@unrolled 2]"
    ; "[@loop always]"
    ; "[@tail_mod_cons]"
    ; "[@tailcall false]"
    ]
;;

(* The last program generated again with the same choices, erased, without its
   wrappers or optimization hints. *)
let erased ~ox ~effect_syntax tc =
  Draw.replay (fun () ->
    erase := true;
    Fun.protect
      ~finally:(fun () -> erase := false)
      (fun () -> unhinted (Markers.without_wrappers (program ~ox ~effect_syntax tc))))
;;
