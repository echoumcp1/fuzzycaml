open Config
open Ty
open Ctx
open Gen_ty
open Env

type kind =
  | Positional
  | Labeled
  | Optional

type argument =
  { positional : bool
  ; text : string
  }

(* [arg] is [None] if the call leaves out an optional argument. The last parameter is never
   optional, because OCaml uses the default only when a later positional argument is
   passed. *)
type param =
  { name : string
  ; kind : kind
  ; decl : string
  ; arg : argument option
  }

let unit_param =
  { name = "()"
  ; kind = Positional
  ; decl = "()"
  ; arg = Some { positional = true; text = "()" }
  }
;;

let applied_function ctx fn =
  choose
    ctx
    [ (fun () -> fn)
    ; (fun () -> [%string "(%{fn} [@inlined never])"])
    ; (fun () -> [%string "(Sys.opaque_identity %{fn})"])
    ]
;;

let apply_step ctx applied_so_far args =
  let bind_head, applied_so_far = Calls.sequenced_head ctx applied_so_far in
  choose
    ctx
    ([ (fun () -> [%string "(%{bind_head}%{applied_so_far} %{args})"])
     ; (fun () ->
         [%string "(%{bind_head}(Sys.opaque_identity %{applied_so_far}) %{args})"])
     ; (fun () ->
         let applied = fresh ctx "q" in
         [%string
           "(%{bind_head}let %{applied} = %{applied_so_far} in %{applied} %{args})"])
     ]
     @
     if !Config.ox_mode
     then [ (fun () -> [%string "(%{bind_head}%{applied_so_far} %{args} [@nontail])"]) ]
     else [])
;;

(* A function applied to its arguments in several steps. *)
let partial_application ctx env ty gen =
  let fn = fresh ctx "f" in
  let default_env = closure env in
  let outer_body_env = called_once env in
  let env = operand_env env in
  let any_kind () =
    choose ctx [ (fun () -> Positional); (fun () -> Labeled); (fun () -> Optional) ]
  in
  let draw_param ?ty kind =
    let name = fresh ctx "a" in
    let shape types = Option.fold ty ~none:(Any types) ~some:(fun ty -> Is ty) in
    let ty, decl, arg =
      match kind with
      | Positional ->
        let ty, arg = gen.of_shape env (shape all_types) in
        ty, [%string "(%{name} : %{ty#Ty})"], Some { positional = true; text = paren arg }
      | Labeled ->
        let ty, arg = gen.of_shape env (shape value_types) in
        ( ty
        , [%string "~(%{name} : %{ty#Ty})"]
        , Some { positional = false; text = [%string "~%{name}:(%{arg})"] } )
      | Optional ->
        let labeled text = Some { positional = false; text } in
        let uses_default ty =
          let default = gen.expr default_env ty in
          let left_out = flip ctx in
          default, if left_out then None else labeled [%string "?%{name}:None"]
        in
        let ty, (default, arg) =
          if without_dead_code ()
          then (
            (* The default runs only if the call does not pass the argument. *)
            let ty = draw_ty ctx (shape value_types) in
            if flip ctx
            then ty, uses_default ty
            else (
              let default = gen.leaf default_env ty in
              ty, (default, labeled [%string "~%{name}:(%{gen.expr env ty})"])))
          else (
            let ty, default = gen.of_shape default_env (shape value_types) in
            let arg =
              choose
                ctx
                [ (fun () -> None)
                ; (fun () -> labeled [%string "?%{name}:None"])
                ; (fun () -> labeled [%string "?%{name}:(Some %{gen.expr env ty})"])
                ; (fun () -> labeled [%string "~%{name}:(%{gen.expr env ty})"])
                ]
            in
            ty, (default, arg))
        in
        ty, [%string "?(%{name} : %{ty#Ty} = %{default})"], arg
    in
    ty, { name; kind; decl; arg }
  in
  let params_before_body () =
    let arity = int_in ctx 1 4 in
    let typed_params =
      List.init arity (fun position ->
        draw_param (if position = arity - 1 then Positional else any_kind ()))
    in
    let body_env =
      bind_all outer_body_env (List.map (fun (ty, { name; _ }) -> name, ty) typed_params)
    in
    let named = List.map (fun (ty, { name; _ }) -> name, ty) typed_params in
    List.map snd typed_params, Used_params.all ctx ty named (gen.expr body_env ty)
  in
  let params_from_body () =
    let requested = ref [] in
    let add_param ty =
      let _, param = draw_param ~ty (if restricted ty then Positional else any_kind ()) in
      { param = param.name; param_ty = ty; varying_param = None; data = param }
    in
    let requests =
      { requested
      ; limit = 4
      ; accepts = Fun.const true
      ; varied_calls = false
      ; add_param
      ; add_param_for = None
      }
    in
    let body_env = { outer_body_env with param_requests = Some (Requests requests) } in
    let body = gen.expr body_env ty in
    let most_unused = if on "no_unused_params" then 0 else 2 in
    let unused =
      repeat ~p:0.3 ctx 0 most_unused (fun _ -> snd (draw_param (any_kind ())))
    in
    let params = unused @ List.map (fun { data; _ } -> data) !requested in
    let last =
      List.find_opt (fun param -> param.kind = Positional) params
      |> Option.value ~default:unit_param
    in
    let others = List.filter (fun param -> param.name <> last.name) params in
    List.rev (last :: others), body
  in
  let params, body =
    if on "requested_params" && flip ~p:0.8 ctx
    then params_from_body ()
    else params_before_body ()
  in
  (* Labeled arguments commute; positional ones keep their order. *)
  let shuffle args =
    let moved, kept =
      List.partition (fun arg -> (not arg.positional) && flip ~p:0.3 ctx) args
    in
    String.concat " " (List.map (fun arg -> arg.text) (kept @ moved))
  in
  let rec chunks = function
    | [] -> []
    | params ->
      let count = int_in ctx 1 (List.length params) in
      let first, rest = split_at ~count params in
      shuffle (List.filter_map (fun param -> param.arg) first) :: chunks rest
  in
  let attr = pick ctx [ ""; "[@inline never]"; "[@inline]"; "[@specialise]" ] in
  let head = applied_function ctx fn in
  let call =
    match chunks params with
    | [] -> assert false
    | first :: rest -> List.fold_left (apply_step ctx) [%string "(%{head} %{first})"] rest
  in
  let decls = String.concat " " (List.map (fun param -> param.decl) params) in
  [%string "(let%{attr} %{fn} %{decls} : %{ty#Ty} = %{body} in %{call})"]
;;

type wide_param =
  { decl : string * ty
  ; computed : Bindings.binding option
  ; operand : string
  }

(* A function with up to 70 parameters, applied in at least two steps. Most arguments are
   literals, to keep the program small. The others are bound first, because compilers
   evaluate the arguments of different steps in different orders. *)
let wide_partial ctx env ty gen =
  let fn = fresh ctx "f" in
  let ends_in_handler = flip ~p:(if on "deep" then 0.4 else 0.) ctx in
  (* OCaml's bytecode interpreter does not check that the saved arguments of a partial
     application fit on the stack. More than 64 parameters overflow the new stack of a
     handler, so there are at most 64. That does not avoid the bug completely: fewer can
     overflow a stack that is already in use. *)
  let most_params = if ends_in_handler then 64 else 70 in
  let literal_types =
    [ Int; Float ] @ if !Config.ox_mode then [ unboxed_float ] else []
  in
  let params =
    repeat ~p:0.97 ctx 2 most_params (fun _ ->
      let param = fresh ctx "a" in
      let literal_ty = pick ctx literal_types in
      let literal = Literal.literal ctx literal_ty in
      (* The literal is drawn even if a computed argument replaces it, so that shrinking
         can delete the draws of the computed argument without shifting the others. *)
      let computed =
        repeat ~p:0.06 ctx 0 1 (fun _ ->
          let var_ty, value = gen.of_shape env (Any all_types) in
          { Bindings.var = fresh ctx "b"; var_ty; value })
      in
      match computed with
      | [] -> { decl = param, literal_ty; computed = None; operand = literal }
      | binding :: _ ->
        { decl = param, binding.var_ty; computed = Some binding; operand = binding.var })
  in
  let arity = List.length params in
  let last_step_length = if flip ctx then int_in ctx 1 (arity - 1) else 1 in
  let last_step_start = arity - last_step_length in
  let starts_step index =
    index = last_step_start || (index < last_step_start && flip ~p:0.03 ctx)
  in
  let steps =
    List.mapi (fun index param -> index, param) params
    |> List.fold_left
         (fun steps (index, { operand; _ }) ->
            match steps with
            | step :: earlier when not (starts_step index) -> (operand :: step) :: earlier
            | _ -> [ operand ] :: steps)
         []
    |> List.map (fun step -> String.concat " " (List.rev step))
  in
  let decls = List.map (fun { decl; _ } -> decl) params in
  let body_env = bind_all (called_once env) decls in
  let result = gen.expr body_env ty in
  let dependent_result =
    if flip ~p:(if !Config.checks_on then 0.9 else 0.) ctx
    then Dependency.on_all ctx body_env ty result decls
    else result
  in
  let body = Used_params.all ctx ty decls dependent_result in
  let attr = pick ctx [ ""; "[@inline never]"; "[@inline]" ] in
  let head = applied_function ctx fn in
  let last_step, partial_application =
    match List.hd steps, List.rev (List.tl steps) with
    | last, first :: middle ->
      last, List.fold_left (apply_step ctx) [%string "(%{head} %{first})"] middle
    | _, [] -> invalid_arg "wide_partial"
  in
  (* Every compiler merges [(f x) y] into one full application, so the last step applies a
     variable. Flambda can still merge the steps, unless [Sys.opaque_identity] hides the
     function or the partial application. *)
  let applied = fresh ctx "q" in
  let last_call = apply_step ctx applied last_step in
  let call =
    if ends_in_handler
    then
      [%string
        "Effect.Deep.match_with (fun () -> %{last_call}) () { Effect.Deep.retc = Fun.id; \
         exnc = raise; effc = (fun _ -> None) }"]
    else last_call
  in
  let lets = Bindings.lets (List.filter_map (fun { computed; _ } -> computed) params) in
  [%string
    "(let%{attr} %{fn} %{Bindings.param_decls decls} : %{ty#Ty} = %{body} in %{lets}let \
     %{applied} = %{partial_application} in %{call})"]
;;

let forms ctx env ty gen =
  boost
    (if (not (restricted ty)) && on "partial_application"
     then
       [ form "partial_application" (fun () -> partial_application ctx env ty gen)
       ; form "wide_partial_application" (fun () -> wide_partial ctx env ty gen)
       ]
     else [])
;;
