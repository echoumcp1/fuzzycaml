open Config
open Env

type t =
  { body : string
  ; handler_env : env
  }

(* The body of a handler for [Exit]. Without dead code, one call always raises [Exit]. *)
let body ctx env ty draw_body =
  match if without_dead_code () then Branches.in_separate_call ctx env else None with
  | None -> { body = draw_body env; handler_env = env }
  | Some { condition; if_true; if_false } ->
    let raised = Literal.raise_at ctx ty in
    { body = [%string "(if %{condition} then %{raised} else %{draw_body if_false})"]
    ; handler_env = if_true
    }
;;
