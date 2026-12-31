open Ty
open Ctx
open Env

let tmc ctx env elem_ty expr =
  let fn = fresh ctx "go" in
  let count = fresh ctx "n" in
  let head = fresh ctx "x" in
  let steps = Counts.draw ~mask:15 ~from:1 in
  let body_env = bind_varying ~seen:steps.seen (closure env) count Int in
  let call = [%string "%{fn} (%{count} - 1)"] in
  let cons env =
    [%string "(let %{head} : %{elem_ty#Ty} = %{expr env elem_ty} in %{head} :: %{call})"]
  in
  let step =
    choose
      ctx
      [ (fun () -> cons body_env)
      ; (fun () ->
          let { Branches.condition; if_true; _ } =
            Branches.draw_with ctx body_env ~unknown:(fun () -> expr body_env Bool)
          in
          [%string "(if %{condition} then %{cons if_true} else %{call})"])
      ; (fun () ->
          let head = fresh ctx "h" in
          [%string
            "(match %{expr body_env (List elem_ty)} with [] -> %{call} | %{head} :: _ -> \
             %{head} :: %{call})"])
      ; (fun () ->
          let second = fresh ctx "y" in
          [%string
            "(let %{head} : %{elem_ty#Ty} = %{expr body_env elem_ty} in let %{second} : \
             %{elem_ty#Ty} = %{expr body_env elem_ty} in %{head} :: %{second} :: \
             %{call})"])
      ]
  in
  let base = expr (bind (closure env) count Int) (List elem_ty) in
  [%string
    "(let[@tail_mod_cons] rec %{fn} (%{count} : int) : %{(List elem_ty)#Ty} = if \
     %{count} <= 0 then %{base} else %{step} in (%{fn}[@tailcall \
     false]) %{steps.count (expr env Int)})"]
;;
