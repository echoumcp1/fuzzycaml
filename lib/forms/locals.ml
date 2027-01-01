open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env

let boxed_types = { value_types with boxed = true }

(* The fields of a constructor with an inline record can be mutable. *)
let constructor_parts (constructor, args) =
  match inline_fields constructor args with
  | Some fields -> List.map (fun { ty; is_mutable; _ } -> ty, is_mutable) fields
  | None -> List.map (fun arg_ty -> arg_ty, false) args
;;

let stack_keyword () = ox_syntax "stack_ " ""
let stack block = stack_keyword () ^ block
let exclave result = ox_syntax "exclave_ " "" ^ result

(* A copy of [record] in which some fields are new and at least one is not. *)
let changed_copy ctx value record record_ty fields =
  let kept = pick ctx fields in
  let others = List.filter (fun field -> field.name <> kept.name) fields in
  let replaced =
    match List.filteri (fun index _ -> index < 8) (subset ctx 4 others) with
    | [] -> [ pick ctx others ]
    | replaced -> replaced
  in
  let bindings =
    List.map
      (fun field ->
         { Bindings.var = fresh ctx "v"; var_ty = field.ty; value = value field })
      replaced
  in
  let new_value field ({ var; _ } : Bindings.binding) =
    [%string "%{field.name} = %{var}"]
  in
  let new_values = String.concat "; " (List.map2 new_value replaced bindings) in
  let copy = stack [%string "{ %{record} with %{new_values} }"] in
  Form.mark "local_record_copy" [%string "(%{Bindings.lets bindings}%{copy})"]
  |> Places.mark ~is_local:true ctx record_ty
;;

(* A new value of type [bound_ty] on the stack, built from [expr]'s values and from
   [locals], for types whose values are allocated. A mutable field or an array cannot hold
   a local.

   The compiler can allocate a block of known values statically, and then the block is not
   on the stack. So with probability [hidden_chance] one part is hidden from it, the first
   whose type allows that. *)
let stack_allocation ?(hidden_chance = 0.8) ctx expr ~locals bound_ty env =
  let hides_next = ref false in
  let hide part_ty value =
    if !hides_next && not (restricted part_ty)
    then (
      hides_next := false;
      Pattern.hidden value)
    else value
  in
  let part ?(is_mutable = false) part_ty =
    let same_type = List.filter (fun (_, local_ty) -> local_ty = part_ty) locals in
    if flip ~p:(if same_type = [] || is_mutable then 0. else 0.8) ctx
    then hide part_ty (fst (pick ctx same_type))
    else hide part_ty (expr env part_ty)
  in
  let allocate build () =
    hides_next := flip ~p:hidden_chance ctx;
    build ()
  in
  Option.map allocate
  @@
  match bound_ty with
  | Pair (first_ty, second_ty) ->
    Some
      (fun () ->
        let first = part first_ty in
        stack [%string "(%{first}, %{part second_ty})"])
  | List elem_ty ->
    Some
      (fun () ->
        let head = part elem_ty in
        stack [%string "(%{head} :: %{part bound_ty})"])
  | Option elem_ty -> Some (fun () -> stack [%string "(Some %{part elem_ty})"])
  | Array elem_ty ->
    Some
      (fun () ->
        let element _ = [%string "(%{expr env elem_ty} : %{elem_ty#Ty})"] in
        let elements = repeat ctx 1 4 element in
        Form.mark "local_array" (stack [%string "[| %{String.concat \"; \" elements} |]"])
        |> Places.mark ~is_local:true ctx bound_ty)
  | Named i ->
    (match ctx.decls.(i) with
     | Record fields ->
       let value { ty; is_mutable; _ } = part ~is_mutable ty in
       let same_type = List.filter (fun (_, local_ty) -> local_ty = bound_ty) locals in
       let new_record () = record_expr ~stack:(stack_keyword ()) ctx value fields in
       let copy_chance =
         if List.length fields < 2 then 0. else if same_type = [] then 0.3 else 0.6
       in
       Some
         (fun () ->
           if not (flip ~p:copy_chance ctx)
           then new_record ()
           else if same_type <> []
           then changed_copy ctx value (fst (pick ctx same_type)) bound_ty fields
           else (
             let original = fresh ctx "l" in
             let hides = !hides_next in
             let original_value = new_record () in
             hides_next := hides;
             let copy = changed_copy ctx value original bound_ty fields in
             let mode = local_mode () in
             [%string
               "(let %{original} : %{bound_ty#Ty}%{mode} = %{original_value} in %{copy})"]))
     | Variant constrs ->
       (match List.filter (fun (_, args) -> args <> []) constrs with
        | [] -> None
        | constrs ->
          Some
            (fun () ->
              let constructor = pick ctx constrs in
              constructor_parts constructor
              |> List.map (fun (part_ty, is_mutable) -> part ~is_mutable part_ty)
              |> construct (fst constructor)
              |> stack))
     | Record_unboxed_product _ -> None)
  | _ -> None
;;

(* The types of [locals], for copies of them, and types with a place for one of them. *)
let related_types ctx locals =
  let holds_local (decl_def : decl) =
    let holds parts =
      List.exists (fun (_, local_ty) -> List.mem (local_ty, false) parts) locals
    in
    match decl_def with
    | Record fields ->
      holds (List.map (fun { ty; is_mutable; _ } -> ty, is_mutable) fields)
    | Variant constructors ->
      List.exists (fun constructor -> holds (constructor_parts constructor)) constructors
    | Record_unboxed_product _ -> false
  in
  let containers (_, local_ty) =
    if restricted local_ty
    then [ local_ty ]
    else
      [ local_ty
      ; Option local_ty
      ; Pair (local_ty, Int)
      ; List local_ty
      ; Pair (local_ty, local_ty)
      ]
  in
  List.concat_map containers locals
  @ List.filter_map
      (fun (decl, decl_def) -> if holds_local decl_def then Some (Named decl) else None)
      (indexed_decls ctx)
;;

(* Code that usually overwrites a local whose region has already ended, or moves the
   values that a local points to. *)
let draw_disturbance ctx =
  if !checks_on
  then (
    let overwrites = flip ~p:0.9 ctx in
    let collects = on "gc" && flip ~p:0.3 ctx in
    (if overwrites then "overwrite_stack (); " else "")
    ^ if collects then "Gc.minor (); " else "")
  else ""
;;

(* A call of a reader needs the whole block in memory. Code that reads the parts in place
   lets the compiler remove the block. For a type with several constructors, that code has
   arms that never run, so a program without dead code only uses the reader. *)
let read ctx (local, local_ty) =
  let can_read_in_place =
    match local_ty with
    | Pair _ | Array _ -> true
    | Option _ -> not (without_dead_code ())
    | Named decl ->
      (match ctx.decls.(decl) with
       | Record fields -> not (big_record fields)
       | Record_unboxed_product _ -> true
       | Variant constructors ->
         List.length constructors = 1 || not (without_dead_code ()))
    | _ -> false
  in
  if can_read_in_place && flip ~p:0.3 ctx
  then Reader.read_parts ctx local_ty local
  else [%string "(%{Reader.read ctx local_ty local})"]
;;

(* The code of [draw_body], and then code that usually reads [locals] and changes the
   result with what it reads. The locals in [params] are always read if this program
   should have no unused parameters and the body does not mention them.

   The code around often drops the result, or a result with few values stays the same when
   the number changes. So the number also goes to [track] where that is allowed.

   The choices come before the body, so that they stay in place when the shrinker makes
   the body simpler. *)
let read_after ctx env ?(params = []) locals ty draw_body =
  let chosen = List.filter (fun _ -> flip ~p:0.9 ctx) locals in
  let body = draw_body () in
  let must_read (local, _) =
    on "no_unused_params" && List.mem_assoc local params && not (Text.mentions body local)
  in
  let is_read local = List.mem local chosen || must_read local in
  match if !checks_on then List.filter is_read locals else [] with
  | [] -> [%string "(%{body})"]
  | locals ->
    let result = fresh ctx "r" in
    let number = fresh ctx "h" in
    let numbers = Reader.combine (List.map (read ctx) locals) in
    let track =
      if tracked env
      then [%string "track (string_of_int %{number}); "]
      else ""
    in
    [%string
      "(let %{result} : %{ty#Ty} = %{body} in let %{number} = Hashtbl.hash %{numbers} \
       land 0xfffff in %{track}%{Dependency.depend_on ctx number ty result})"]
;;

type local_argument =
  { binding : Bindings.binding option (* for an argument that is a new allocation *)
  ; argument : string
  }

(* Often the type of a local in scope, so that a function has parameters of the same
   type. *)
let draw_local_ty ctx env =
  draw_ty ctx ~candidates:(List.map snd env.locals) ~p:0.7 (Any boxed_types)
;;

(* The parts of a new local are variables and literals, because a call can have several of
   them and each larger expression can contain further calls.

   The locals in [passed] are already arguments of the call. A call that passes one of
   them again would hide that the compiler mixes up the two parameters. *)
let draw_local_argument ?(passed = []) ctx env gen arg_ty =
  let same_type =
    List.filter
      (fun (local, local_ty) -> local_ty = arg_ty && not (List.mem local passed))
      env.locals
  in
  if same_type <> [] && not (flip ctx)
  then { binding = None; argument = fst (pick ctx same_type) }
  else (
    let value =
      match stack_allocation ctx gen.leaf ~locals:env.locals arg_ty env with
      | Some build -> build ()
      | None -> gen.leaf env arg_ty
    in
    let var = fresh ctx "l" in
    { binding = Some { var; var_ty = arg_ty; value }; argument = var })
;;

let new_locals arguments =
  Bindings.lets (List.filter_map (fun { binding; _ } -> binding) arguments)
;;

let local_param_decl (param, param_ty) =
  let mode = local_mode () in
  [%string "(%{param} : %{param_ty#Ty}%{mode})"]
;;

let bind_locals env params =
  List.fold_left (fun env (param, param_ty) -> bind_local env param param_ty) env params
;;

(* A call that passes a local in scope to a new function. The local's region
   ends before a call in tail position runs, so the type checker rejects one
   there, directly or through a primitive. The call is marked [@nontail], or
   bound and returned, which keeps it out of tail position unless the compiler
   wrongly makes it a tail call. *)
let local_call ?local ctx env ty gen =
  let local, local_ty =
    match local with
    | Some local -> local
    | None -> pick ctx env.locals
  in
  let fn = fresh ctx "f" in
  let extra = fresh ctx "x" in
  let first = fresh ctx "p" in
  let passed = ref [ local ] in
  let others =
    repeat ~p:0.5 ctx 0 2 (fun _ ->
      let param_ty = draw_local_ty ctx env in
      let argument = draw_local_argument ~passed:!passed ctx env gen param_ty in
      passed := argument.argument :: !passed;
      (fresh ctx "p", param_ty), argument)
  in
  let other_params, other_arguments = List.split others in
  let params = (first, local_ty) :: other_params in
  let local_arguments = { binding = None; argument = local } :: other_arguments in
  let disturbance = draw_disturbance ctx in
  let body_env = bind_locals (bind (closure env) extra Int) params in
  let draw_body () = Used_params.all ctx ty [ extra, Int ] (gen.expr body_env ty) in
  let body = disturbance ^ read_after ctx body_env ~params params ty draw_body in
  let param_decls = String.concat " " (List.map local_param_decl params) in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let arguments = List.map (fun { argument; _ } -> argument) local_arguments in
  let call =
    Calls.call ctx ~values:(not (restricted ty)) fn (arguments @ [ gen.leaf env Int ])
  in
  let call =
    if flip ~p:0.4 ctx
    then (
      let result = fresh ctx "r" in
      [%string "(let %{result} = %{call} in %{result})"])
    else [%string "(%{call} [@nontail])"]
  in
  [%string
    "(let%{attr} %{fn} %{param_decls} (%{extra} : int) : %{ty#Ty} = %{body} in \
     %{new_locals local_arguments}%{call})"]
;;

(* A local that a new function returns. The function usually takes a local too, which the
   result can contain. *)
let returned_local ctx env gen =
  let make = fresh ctx "mk" in
  let extra = fresh ctx "z" in
  let make_env = bind (closure env) extra Int in
  (* The branches come first, so that nothing else has changed if this raises
     [Inapplicable]. The shrinker can remove an element of [repeat] as a whole. *)
  let branches = repeat ~p:0.3 ctx 0 1 (fun _ -> Branches.draw ctx make_env gen) in
  let local_params =
    if flip ~p:0.8 ctx then [ fresh ctx "p", draw_local_ty ctx env ] else []
  in
  let result_ty =
    draw_ty ctx ~candidates:(related_types ctx local_params) (Any boxed_types)
  in
  let result env =
    let env = bind_locals env local_params in
    match List.filter (fun (_, param_ty) -> param_ty = result_ty) local_params with
    | (param, _) :: _ when not (flip ctx) -> exclave param
    | _ ->
      (match
         stack_allocation
           ~hidden_chance:1.
           ctx
           gen.expr
           ~locals:local_params
           result_ty
           env
       with
       | Some build -> exclave [%string "(%{build ()})"]
       | None -> gen.expr env result_ty)
  in
  let disturbance = draw_disturbance ctx in
  let body =
    match branches with
    | [] -> result make_env
    | { condition; if_true; if_false } :: _ ->
      let on_true = result if_true in
      [%string "(if %{condition} then %{on_true} else %{result if_false})"]
  in
  (* The result is a local, so it cannot depend on a parameter that the body does not
     mention. Such a parameter is left out if this program should have none. *)
  let is_kept (param, _) =
    (not (on "no_unused_params"))
    || Text.mentions body param
    || Emi.replacement_mentions param
  in
  let local_params = List.filter is_kept local_params in
  let takes_extra = is_kept (extra, Int) in
  let local_arguments =
    List.map (fun (_, param_ty) -> draw_local_argument ctx env gen param_ty) local_params
  in
  let or_unit = function
    | [] -> "()"
    | parts -> String.concat " " parts
  in
  let param_decls =
    List.map local_param_decl local_params
    @ if takes_extra then [ Bindings.param_decls [ extra, Int ] ] else []
  in
  let arguments =
    List.map (fun { argument; _ } -> argument) local_arguments
    @ if takes_extra then [ gen.leaf env Int ] else []
  in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let mode = local_mode () in
  ( result_ty
  , [%string
      "(let%{attr} %{make} %{or_unit param_decls} : %{result_ty#Ty}%{mode} = \
       %{disturbance}%{body} in %{new_locals local_arguments}%{make} %{or_unit \
       arguments})"] )
;;

(* A closure on the stack that uses locals in scope. Each result is bound, because the
   closure's region ends before a call in tail position. *)
let local_closure ?local ctx env ty gen =
  let local =
    match local with
    | Some local -> local
    | None -> pick ctx env.locals
  in
  let others = List.filter (( <> ) local) env.locals in
  let captured =
    if others <> [] && flip ctx then [ local; pick ctx others ] else [ local ]
  in
  let fn = fresh ctx "g" in
  let param = fresh ctx "y" in
  let param_ty, argument = gen.of_shape env (Any all_types) in
  let disturbance = draw_disturbance ctx in
  let body_env = bind { (closure env) with locals = env.locals } param param_ty in
  let draw_body () = Used_params.all ctx ty [ param, param_ty ] (gen.expr body_env ty) in
  let body = disturbance ^ read_after ctx body_env captured ty draw_body in
  let apply argument =
    { Bindings.var = fresh ctx "r"
    ; var_ty = ty
    ; value = [%string "%{fn} (%{argument} : %{param_ty#Ty})"]
    }
  in
  let first = apply argument in
  let before_first = draw_disturbance ctx in
  let result =
    if !checks_on && flip ctx
    then (
      let second = apply (gen.leaf (bind env first.var ty) param_ty) in
      let before_second = draw_disturbance ctx in
      let changed = Dependency.on_variable ctx ty second.var (first.var, ty) in
      [%string "%{before_second}%{Bindings.lets [ second ]}%{changed}"])
    else first.var
  in
  let mode = local_mode () in
  let closure =
    stack [%string "(fun (%{param} : %{param_ty#Ty}) : %{ty#Ty} -> %{body})"]
  in
  [%string
    "(let %{fn} : %{Arrow (param_ty, ty)#Ty}%{mode} = %{closure} in \
     %{before_first}%{Bindings.lets [ first ]}%{result})"]
;;

(* Code that may change an element of a local array and may bind one. An element is an
   ordinary value. Returns the environment for the code after it. *)
let use_elements ctx env gen (local, local_ty) =
  match local_ty with
  | Array elem_ty ->
    let index () =
      let var = fresh ctx "i" in
      let value =
        [%string "(%{gen.leaf env Int} land max_int) mod local_array_length %{local}"]
      in
      { Bindings.var; var_ty = Int; value }
    in
    let change =
      if flip ctx
      then (
        let index = index () in
        let var = fresh ctx "v" in
        let element = { Bindings.var; var_ty = elem_ty; value = gen.leaf env elem_ty } in
        [%string
          "%{Bindings.lets [ index; element ]}local_array_set %{local} %{index.var} \
           %{var}; "])
      else ""
    in
    if flip ctx
    then (
      let index = index () in
      let var = fresh ctx "v" in
      let value = [%string "local_array_get %{local} %{index.var}"] in
      let element = { Bindings.var; var_ty = elem_ty; value } in
      change ^ Bindings.lets [ index; element ], bind env var elem_ty)
    else change, env
  | _ -> "", env
;;

(* A binding often contains functions whose bodies contain more bindings. Without a limit,
   some programs become so large that a backend runs out of time. [Program.program]
   starts a new count for each round of top-level items, because the first items would use
   up a limit for the whole program. *)
let can_bind ctx = !ox_mode && on "locals" && ctx.local_bindings < 4

(* No local escapes through the body, because [gen.expr] never returns one. *)
let local_binding ctx env ty gen =
  ctx.local_bindings <- ctx.local_bindings + 1;
  let expr = gen.expr in
  let bound = fresh ctx "l" in
  let bound_ty, source =
    choose
      ctx
      [ (fun () -> gen.of_shape env (Any boxed_types))
      ; (fun () ->
          let candidates = related_types ctx env.locals in
          let bound_ty =
            if on "arrays" && flip ~p:0.25 ctx
            then Array (decode_elem ctx 1)
            else draw_ty ctx ~candidates (Any boxed_types)
          in
          ( bound_ty
          , match stack_allocation ctx expr ~locals:env.locals bound_ty env with
            | Some build -> build ()
            | None -> expr env bound_ty ))
      ; undo_requests env (fun () ->
          let bound_ty, source = returned_local ctx env gen in
          let source = Form.mark "returned_local" source in
          bound_ty, Places.mark ~is_local:true ctx bound_ty source)
      ]
  in
  let local = bound, bound_ty in
  let elements, env = use_elements ctx env gen local in
  let body_env = bind_local env bound bound_ty in
  let disturbance = draw_disturbance ctx in
  let draw_body () =
    if flip ~p:0.3 ctx
    then
      form "local_call" (fun () -> local_call ~local ctx body_env ty gen) ()
      |> Places.mark ctx ty
    else if flip ~p:0.2 ctx
    then
      form "local_closure" (fun () -> local_closure ~local ctx body_env ty gen) ()
      |> Places.mark ctx ty
    else expr body_env ty
  in
  let body = elements ^ disturbance ^ read_after ctx body_env [ local ] ty draw_body in
  let mode = local_mode () in
  [%string "(let %{bound} : %{bound_ty#Ty}%{mode} = %{source} in %{body})"]
;;

let forms ctx env ty gen =
  if !ox_mode && on "locals"
  then
    (if can_bind ctx
     then [ form "local_binding" (fun () -> local_binding ctx env ty gen) ]
     else [])
    @
    if env.locals <> []
    then
      [ form "local_call" (fun () -> local_call ctx env ty gen)
      ; form "local_closure" (fun () -> local_closure ctx env ty gen)
      ]
    else []
  else []
;;
