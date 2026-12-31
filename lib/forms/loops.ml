open Config
open Ty
open Ctx
open Env

let forms ctx env ty gen =
  let expr = gen.expr in
  if (not (first_order ty)) || not (on "loops")
  then []
  else
    [ form "for_loop" (fun () ->
        let ref_var = fresh ctx "r" in
        let loop_var = fresh ctx "i" in
        let start = range_start ctx ~usual:"0" ~width:7 in
        let steps = Counts.draw ~mask:7 ~from:0 in
        let seen = if start = "0" then steps.seen else [] in
        let body =
          expr
            (bind_varying
               ~seen
               (bind_varying env [%string "!%{ref_var}"] ty)
               loop_var
               Int)
            ty
        in
        [%string
          "(let %{ref_var} = ref (%{expr env ty} : %{ty#Ty}) in for %{loop_var} = \
           %{start} to %{start} + %{steps.count (expr env Int)} do %{ref_var} := %{body} \
           done; !%{ref_var})"])
    ; form "while_loop" (fun () ->
        let ref_var = fresh ctx "r" in
        let counter = fresh ctx "k" in
        let limit = fresh ctx "lim" in
        let loop_env = bind_varying env [%string "!%{ref_var}"] ty in
        let steps = Counts.draw ~mask:7 ~from:0 in
        let step =
          expr (bind_varying ~seen:steps.seen loop_env [%string "!%{counter}"] Int) ty
        in
        let continue = expr loop_env Bool in
        let continue =
          if without_dead_code ()
          then [%string "(!%{counter} < 2 || %{continue})"]
          else continue
        in
        [%string
          "(let %{ref_var} = ref (%{expr env ty} : %{ty#Ty}) in let %{counter} = ref 0 \
           in let %{limit} = %{steps.count (expr env Int)} in while !%{counter} < \
           %{limit} && %{continue} do %{ref_var} := %{step}; incr %{counter} done; \
           !%{ref_var})"])
    ; form "array_loop" (fun () ->
        let array = fresh ctx "a" in
        let loop_var = fresh ctx "i" in
        let get = [%string "%{array}.(%{loop_var} mod Array.length %{array})"] in
        [%string
          "(let %{array} = Array.make (1 + (%{expr env Int} land 7)) %{expr env ty} in \
           for %{loop_var} = 0 to (%{expr env Int} land 7) do %{array}.((%{expr \
           (bind_varying env loop_var Int) Int} land max_int) mod Array.length %{array}) \
           <- %{expr (bind_varying (bind env get ty) loop_var Int) ty} done; \
           Array.fold_left (fun (_ : %{ty#Ty}) (x : %{ty#Ty}) -> x) %{array}.(0) \
           %{array})"])
    ]
;;
