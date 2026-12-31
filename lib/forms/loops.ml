open Config
open Ty
open Ctx
open Env

let loop_bounds ctx ~low ~high =
  if flip ctx then [%string "%{high} downto %{low}"] else [%string "%{low} to %{high}"]
;;

let forms ctx env ty gen =
  let expr = gen.expr in
  if (not (first_order ty)) || not (on "loops")
  then []
  else
    [ form "for_loop" (fun () ->
        let ref_var = fresh ctx "r" in
        let loop_var = fresh ctx "i" in
        let low = range_start ctx ~usual:"0" ~width:7 in
        let steps = Counts.draw ~mask:7 ~from:0 in
        let seen = if low = "0" then steps.seen else [] in
        let body =
          expr
            (bind_varying
               ~seen
               (bind_varying env [%string "!%{ref_var}"] ty)
               loop_var
               Int)
            ty
        in
        let high = [%string "%{low} + %{steps.count (expr env Int)}"] in
        let bounds = loop_bounds ctx ~low ~high in
        [%string
          "(let %{ref_var} = ref (%{expr env ty} : %{ty#Ty}) in for %{loop_var} = \
           %{bounds} do %{ref_var} := %{body} done; !%{ref_var})"])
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
        let size = expr env Int in
        let init = expr env ty in
        let high = [%string "(%{expr env Int} land 7)"] in
        let bounds = loop_bounds ctx ~low:"0" ~high in
        let position = expr (bind_varying env loop_var Int) Int in
        let value = expr (bind_varying (bind env get ty) loop_var Int) ty in
        [%string
          "(let %{array} = Array.make (1 + (%{size} land 7)) %{init} in for %{loop_var} \
           = %{bounds} do %{array}.((%{position} land max_int) mod Array.length \
           %{array}) <- %{value} done; Array.fold_left (fun (_ : %{ty#Ty}) (x : \
           %{ty#Ty}) -> x) %{array}.(0) %{array})"])
    ]
;;
