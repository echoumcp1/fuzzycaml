open Config
open Ctx
open Env

type t =
  { body : string
  ; handler_env : env
  }

(* In a program without dead code, usually a condition that is true in one call, so that
   code under it can raise. The shrinker can remove the condition and the call. *)
let raising_call ctx env =
  if without_dead_code ()
  then
    span ctx (fun () ->
      if flip ~p:0.95 ctx then Branches.in_separate_call ctx env else None)
  else None
;;

(* The body of a handler for [Exit]. *)
let body ctx env ty draw_body =
  match raising_call ctx env with
  | None -> { body = draw_body env; handler_env = env }
  | Some { condition; if_true; if_false } ->
    let raised = Literal.raise_at ctx ty in
    { body = [%string "(if %{condition} then %{raised} else %{draw_body if_false})"]
    ; handler_env = if_true
    }
;;
