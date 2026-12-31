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
      let first = List.filteri (fun i _ -> i < count) params in
      let rest = List.filteri (fun i _ -> i >= count) params in
      shuffle (List.filter_map (fun param -> param.arg) first) :: chunks rest
  in
  let attr = pick ctx [ ""; "[@inline never]"; "[@inline]"; "[@specialise]" ] in
  let head =
    choose
      ctx
      [ (fun () -> fn)
      ; (fun () -> [%string "(%{fn} [@inlined never])"])
      ; (fun () -> [%string "(Sys.opaque_identity %{fn})"])
      ]
  in
  let call =
    match chunks params with
    | [] -> assert false
    | first :: rest ->
      List.fold_left
        (fun applied_so_far chunk ->
           let bind_head, applied_so_far = Calls.sequenced_head ctx applied_so_far in
           choose
             ctx
             ([ (fun () -> [%string "(%{bind_head}%{applied_so_far} %{chunk})"])
              ; (fun () ->
                  [%string
                    "(%{bind_head}(Sys.opaque_identity %{applied_so_far}) %{chunk})"])
              ; (fun () ->
                  let applied = fresh ctx "q" in
                  [%string
                    "(%{bind_head}let %{applied} = %{applied_so_far} in %{applied} \
                     %{chunk})"])
              ]
              @
              if !Config.ox_mode
              then
                [ (fun () ->
                    [%string "(%{bind_head}%{applied_so_far} %{chunk} [@nontail])"])
                ]
              else []))
        [%string "(%{head} %{first})"]
        rest
  in
  let decls = String.concat " " (List.map (fun param -> param.decl) params) in
  [%string "(let%{attr} %{fn} %{decls} : %{ty#Ty} = %{body} in %{call})"]
;;

let forms ctx env ty gen =
  boost
    (if (not (restricted ty)) && on "partial_application"
     then [ form "partial_application" (fun () -> partial_application ctx env ty gen) ]
     else [])
;;
