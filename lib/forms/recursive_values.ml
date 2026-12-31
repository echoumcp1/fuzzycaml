open Config
open Ty
open Ctx
open Gen_ty
open Env

(* Compilers crash on [let rec x = C] and [let rec x = lazy C] if [C] is an exception or
   an extension constructor without arguments. *)
let allowed_in_let_rec ty = not (restricted ty || is_extension ty)

type steps =
  { steps : string
  ; if_even : env (* for code that runs only if the count is even *)
  ; if_odd : env (* for code that runs only if the count is odd *)
  }

(* The number of steps of a function that calls itself with a smaller count until it is 0
   or 1. The parity of the count decides which of the two cases ends the recursion. In a
   program without dead code some calls get an even count and the others an odd one, so
   both cases run. Both counts are at least 2, so that the function also calls itself. *)
let draw_steps ?(mask = 7) ctx env gen =
  if without_dead_code ()
  then (
    let { Branches.condition; if_true; if_false } = Branches.draw ctx env gen in
    let even = 2 * int_in ctx 1 3 in
    let odd = 1 + (2 * int_in ctx 1 3) in
    { steps = [%string "(if %{condition} then %{even#Int} else %{odd#Int})"]
    ; if_even = if_true
    ; if_odd = if_false
    })
  else
    { steps = [%string "(%{gen.expr env Int} land %{mask#Int})"]
    ; if_even = env
    ; if_odd = env
    }
;;

let recursive_value ctx env ty gen =
  let expr = gen.expr in
  let fn = fresh ctx "f" in
  let count = fresh ctx "n" in
  let body env = expr (bind_varying (closure env) count Int) ty in
  (* The count's parity picks the result, so it reaches the output. *)
  gate
    (allowed_in_let_rec ty)
    [ form "recursive_lazy" (fun () ->
        let lazy_var = fresh ctx "lz" in
        let { steps; if_even; if_odd } = draw_steps ctx env gen in
        [%string
          "(let rec %{lazy_var} : %{ty#Ty} Lazy.t = lazy %{expr (lazy_body if_even) ty} \
           and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 then \
           Lazy.force %{lazy_var} else if %{count} = 1 then %{body if_odd} else %{fn} \
           (%{count} - 2) in %{fn} %{steps})"])
    ]
  @ [ form "recursive_pair" (fun () ->
        let value = fresh ctx "v" in
        let pair = fresh ctx "pr" in
        let { steps; if_odd; _ } = draw_steps ctx env gen in
        [%string
          "(let %{value} : %{ty#Ty} = %{expr env ty} in let rec %{pair} = (%{fn}, \
           %{value}) and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 then \
           snd %{pair} else if %{count} = 1 then %{body if_odd} else (fst %{pair}) \
           (%{count} - 2) in (fst %{pair}) %{steps})"])
    ; form "mutual_recursion" (fun () ->
        let other = fresh ctx "g" in
        let { steps; if_even; if_odd } = draw_steps ~mask:15 ctx env gen in
        [%string
          "(let rec %{fn} (%{count} : int) : %{ty#Ty} = if %{count} <= 0 then %{body \
           if_even} else %{other} (%{count} - 1) and %{other} (%{count} : int) : \
           %{ty#Ty} = if %{count} <= 0 then %{body if_odd} else %{fn} (%{count} - 1) in \
           %{fn} %{steps})"])
    ]
  @
  match ty with
  | List elem_ty ->
    [ form "recursive_list" (fun () ->
        let first = fresh ctx "a" in
        let second = fresh ctx "b" in
        let cycle = fresh ctx "c" in
        [%string
          "(let %{first} : %{elem_ty#Ty} = %{expr env elem_ty} in let %{second} : \
           %{elem_ty#Ty} = %{expr env elem_ty} in let rec %{cycle} = %{first} :: \
           %{second} :: %{cycle} in take (%{expr env Int} land 15) %{cycle})"])
    ]
  | _ -> []
;;

(* One [let rec] defines the block and a function that returns it. Sometimes it also
   defines an argument of the block. *)
let rec_constructor ctx env ty gen (constructor, args) =
  let arguments =
    List.map
      (fun var_ty ->
         let value = gen.expr env var_ty in
         { Bindings.var = fresh ctx "a"; var_ty; value })
      args
  in
  (* OxCaml fails with "letrec: No size found" if a value in the [let rec] declares a
     [let mutable]. *)
  let values =
    List.filter
      (fun (argument : Bindings.binding) ->
         allowed_in_let_rec argument.var_ty
         && not (List.exists (declares_mutable_var argument.value) ctx.let_mutables))
      arguments
  in
  let bound_with_block =
    if values <> [] && flip ctx then Some (pick ctx values) else None
  in
  let before =
    List.filter (fun argument -> Some argument <> bound_with_block) arguments
  in
  let bound_together =
    match bound_with_block with
    | Some { var; var_ty; value } -> [%string "and %{var} : %{var_ty#Ty} = %{value} "]
    | None -> ""
  in
  let block = fresh ctx "v" in
  let fn = fresh ctx "f" in
  let count = fresh ctx "n" in
  let { steps; if_odd; _ } = draw_steps ctx env gen in
  let body = gen.expr (bind_varying (bind (closure if_odd) block ty) count Int) ty in
  [%string
    "(%{Bindings.lets before}let rec %{block} : %{ty#Ty} = %{Literal.construct \
     constructor (List.map (fun argument -> argument.Bindings.var) arguments)} \
     %{bound_together}and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 \
     then %{block} else if %{count} = 1 then %{body} else %{fn} (%{count} - 2) in %{fn} \
     %{steps})"]
;;

let constructor_forms ctx env ty gen =
  match ty with
  | Named decl ->
    (match ctx.decls.(decl) with
     | Variant constructors ->
       List.filter_map
         (fun (constructor, args) ->
            if args = []
            then None
            else
              Some
                (form "recursive_constructor" (fun () ->
                   rec_constructor ctx env ty gen (constructor, args))))
         constructors
     | Record _ | Record_unboxed_product _ -> [])
  | _ -> []
;;

type group_function =
  { name : string
  ; counter : string option
  ; params : (string * ty) list (* without the counter *)
  ; closure_param : (string * ty) option
    (* the parameter of the closure that the function returns, if it returns one *)
  ; result : ty (* of the closure, if the function returns one *)
  }

type defined_function =
  { fn : group_function
  ; body : string
  }

(* A function is added in front when its body is complete. A function without a counter
   can call only complete functions, so it calls only later ones. *)
type group =
  { mutable defined : defined_function list
  ; body_env : env (* what the body of every function can use *)
  ; body_gen : gen
  ; common_result : ty
  }

type application =
  { partial_let : string (* binds the partial application, if there is one *)
  ; call : string
  }

let max_group_functions = 4
let defined_functions group = List.map (fun { fn; _ } -> fn) group.defined
let counter_param fn = List.map (fun counter -> counter, Int) (Option.to_list fn.counter)

(* [fn] applied to all its arguments and that of the closure that it returns, sometimes in
   two steps. *)
let apply ctx env gen fn ~count =
  let counts = List.map (fun _ -> count ()) (Option.to_list fn.counter) in
  let typed_params = fn.params @ Option.to_list fn.closure_param in
  let args = List.map (fun (_, param_ty) -> paren (gen.expr env param_ty)) typed_params in
  let args = counts @ args in
  let values = not (List.exists restricted (fn.result :: List.map snd typed_params)) in
  let last = List.length args - 1 in
  if flip ~p:(if last > 0 then 0.5 else 0.) ctx
  then (
    let given = int_in ctx 1 last in
    let first, rest = split_at ~count:given args in
    let applied = fresh ctx "q" in
    let head =
      if flip ctx then [%string "(Sys.opaque_identity %{applied})"] else applied
    in
    let partial = String.concat " " (fn.name :: first) in
    { partial_let = [%string "let %{applied} = %{partial} in "]
    ; call = Calls.call ctx ~values head rest
    })
  else { partial_let = ""; call = Calls.call ctx ~values fn.name args }
;;

let draw_function ?(counter_chance = 0.6) ctx result =
  let draw_param () =
    let param_ty = draw_ty ctx ~candidates:[ Int ] ~p:0.3 (Any all_types) in
    fresh ctx "a", param_ty
  in
  let counter = if flip ~p:counter_chance ctx then Some (fresh ctx "n") else None in
  let fewest, most = if counter = None then 1, 3 else 0, 2 in
  let params = repeat ~p:0.5 ctx fewest most (fun _ -> draw_param ()) in
  let closure_param = if flip ~p:0.3 ctx then Some (draw_param ()) else None in
  { name = fresh ctx "f"; counter; params; closure_param; result }
;;

(* A new function is drawn where its first call is drawn, so that the shrinker can remove
   both together. The bodies of [callers] are not complete yet. *)
let rec draw_callee ctx group ~callers ~known =
  let can_add_function =
    List.length callers + List.length group.defined < max_group_functions
  in
  (* Often a call to a caller, because only such a call makes the group recursive. *)
  let new_chance =
    if not can_add_function
    then 0.
    else if known = []
    then 1.
    else if callers = []
    then 0.5
    else 0.3
  in
  if flip ~p:new_chance ctx
  then (
    let result = draw_ty ctx ~candidates:[ group.common_result ] (Any all_types) in
    Some (define ctx group ~callers (draw_function ctx result)))
  else if known = []
  then None
  else (
    (* The first caller is the function that makes the call. *)
    let other_callers =
      List.filteri (fun index caller -> index > 0 && List.memq caller known) callers
    in
    let mutual = flip ~p:(if other_callers = [] then 0. else 0.7) ctx in
    Some (pick ctx (if mutual then other_callers else known)))

and define ctx group ~callers fn =
  let body = function_body ctx group ~callers:(fn :: callers) fn in
  group.defined <- { fn; body } :: group.defined;
  fn

(* The recursion ends: a function with a counter calls others only while the counter is
   positive, and lowers it. A function without one calls only later functions, with the
   count 0, so they cannot call it again. *)
and function_body ctx group ~callers fn =
  let gen = group.body_gen in
  let bind_params =
    List.fold_left (fun env (param, param_ty) -> bind_varying env param param_ty)
  in
  let env = bind_params group.body_env (counter_param fn @ fn.params) in
  let result_env = bind_params env (Option.to_list fn.closure_param) in
  let returned code =
    match fn.closure_param with
    | None -> code
    | Some param ->
      let code = Used_params.all ctx fn.result [ param ] code in
      [%string "(fun %{Bindings.param_decls [ param ]} -> %{code})"]
  in
  let base, known, count =
    match fn.counter with
    | None -> "", defined_functions group, "0"
    | Some counter ->
      let result = gen.expr result_env fn.result in
      let result = returned (Used_params.all ctx fn.result fn.params result) in
      ( [%string "if %{counter} <= 0 then %{result} else "]
      , callers @ defined_functions group
      , [%string "(%{counter} - 1)"] )
  in
  let called =
    span ctx (fun () ->
      if flip ~p:0.8 ctx
      then
        draw_callee ctx group ~callers ~known
        |> Option.map (fun callee ->
          callee.result, apply ctx env gen callee ~count:(Fun.const count))
      else None)
  in
  let before, result =
    match called with
    | None -> "", gen.expr result_env fn.result
    | Some (called_ty, { partial_let; call })
      when called_ty = fn.result && fn.closure_param = None && flip ctx ->
      partial_let, call
    | Some (var_ty, { partial_let; call }) ->
      let var = fresh ctx "r" in
      let result = gen.expr (bind result_env var var_ty) fn.result in
      let result =
        if Text.mentions result var
        then result
        else Dependency.on_variable ctx fn.result result (var, var_ty)
      in
      partial_let ^ Bindings.lets [ { var; var_ty; value = call } ], result
  in
  (* [let rec f n x = if n <= 0 then x else f (n - 1) 5] reads [x] only in its base case,
     so the argument of its caller is lost. Such a parameter counts as unused. *)
  let not_read_yet =
    List.filter (fun (param, _) -> not (Text.mentions before param)) fn.params
  in
  base ^ before ^ returned (Used_params.all ctx fn.result not_read_yet result)
;;

(* OxCaml stops with "inconsistent alloc modes" on some groups that it could allocate on the
   stack. The annotation keeps the functions off the stack. *)
let function_definition { fn; body } =
  let name =
    if !ox_mode then ox_syntax [%string "(%{fn.name} @ global)"] fn.name else fn.name
  in
  let params = Bindings.param_decls (counter_param fn @ fn.params) in
  let returned_ty =
    match fn.closure_param with
    | None -> fn.result
    | Some (_, param_ty) -> Arrow (param_ty, fn.result)
  in
  [%string "%{name} %{params} : %{returned_ty#Ty} = %{body}"]
;;

type use =
  { used : group_function
  ; partial_let : string
  ; outcome : Bindings.binding
  }

let function_group ctx env ty gen =
  let gen = mostly_leaves ctx gen in
  let group =
    { defined = []; body_env = closure env; body_gen = gen; common_result = ty }
  in
  let env = operand_env env in
  let use_with_count count used =
    let { partial_let; call } = apply ctx env gen used ~count in
    { used
    ; partial_let
    ; outcome = { Bindings.var = fresh ctx "r"; var_ty = used.result; value = call }
    }
  in
  let use =
    use_with_count (fun () -> (Counts.draw ~mask:7 ~from:1).count (gen.expr env Int))
  in
  let use_another ~known = Option.map use (draw_callee ctx group ~callers:[] ~known) in
  let first =
    use (define ctx group ~callers:[] (draw_function ~counter_chance:0.85 ctx ty))
  in
  (* A failure that needs only one function can shrink to a group of one. *)
  let second =
    span ctx (fun () ->
      let alone = List.compare_length_with group.defined 1 = 0 in
      if flip ~p:(if alone then 0.95 else 0.) ctx then use_another ~known:[] else None)
  in
  let others =
    repeat ~p:0.5 ctx 0 2 (fun _ -> use_another ~known:(defined_functions group))
  in
  let uses = first :: List.filter_map Fun.id (second :: others) in
  (* Calls from other functions may all take the same branch on the counter. *)
  let use_both_branches fn =
    let is_used = List.exists (fun { used; _ } -> used == fn) uses in
    if fn.counter = None
    then []
    else (
      let at_zero = use_with_count (Fun.const "0") fn in
      if is_used then [ at_zero ] else [ at_zero; use fn ])
  in
  let uses =
    if without_dead_code ()
    then uses @ List.concat_map use_both_branches (defined_functions group)
    else uses
  in
  let definitions = String.concat " and " (List.map function_definition group.defined) in
  (* OxCaml compiles the erased version too, which cannot have the annotation. A function
     that is passed to [Sys.opaque_identity] is not allocated on the stack either. *)
  let keep_off_stack { fn; _ } =
    ox_syntax "" [%string "ignore (Sys.opaque_identity %{fn.name}); "]
  in
  let kept_off_stack = String.concat "" (List.map keep_off_stack group.defined) in
  (* Every partial application comes before the calls, so that other calls run between it
     and its use. *)
  let partials = String.concat "" (List.map (fun use -> use.partial_let) uses) in
  let outcomes = List.map (fun use -> use.outcome) uses in
  let result =
    List.fold_left
      (Dependency.on_variable ctx ty)
      first.outcome.var
      (List.tl (Bindings.types outcomes))
  in
  [%string
    "(let rec %{definitions} in %{kept_off_stack}%{partials}%{Bindings.lets \
     outcomes}%{result})"]
;;

let forms ctx env ty gen =
  if (not (restricted ty)) && on "recursive_values"
  then
    boost
      (recursive_value ctx env ty gen
       @ constructor_forms ctx env ty gen
       @ [ form "function_group" (fun () -> function_group ctx env ty gen) ])
  else []
;;
