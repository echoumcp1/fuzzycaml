open Config
open Ty
open Ctx
open Env

(* The body of a loop often ignores the steps before it, so a loop that runs in the wrong
   order would hardly show. [step] adds a step to a checksum that depends on the order, and
   [result] sends the checksum to [track] or makes the result of the loop depend on it. *)
type order_check =
  { init : string
  ; step : string
  ; result : string -> string
  }

let order_check ctx env ty loop_var =
  if flip ~p:0.9 ctx
  then (
    let order = fresh ctx "order" in
    let result body =
      if tracked env && !checks_on
      then [%string "(track (string_of_int !%{order}); %{body})"]
      else Dependency.depend_on ctx [%string "(Hashtbl.hash !%{order})"] ty body
    in
    (* From 0, a first step with the number 0 would not change the checksum. *)
    { init = [%string "let %{order} = ref 1 in "]
    ; step = [%string "%{order} := (!%{order} * 31) + %{loop_var}; "]
    ; result
    })
  else { init = ""; step = ""; result = Fun.id }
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
        let range = for_range ~down:(flip ctx) ~low ~high in
        let order = order_check ctx env ty loop_var in
        let result = order.result [%string "!%{ref_var}"] in
        [%string
          "(let %{ref_var} = ref (%{expr env ty} : %{ty#Ty}) in %{order.init}for \
           %{loop_var} = %{range} do %{order.step}%{ref_var} := %{body} done; %{result})"])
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
        let range = for_range ~down:(flip ctx) ~low:"0" ~high in
        let order = order_check ctx env ty loop_var in
        let position = expr (bind_varying env loop_var Int) Int in
        let value = expr (bind_varying (bind env get ty) loop_var Int) ty in
        let result =
          order.result
            [%string
              "(Array.fold_left (fun (_ : %{ty#Ty}) (x : %{ty#Ty}) -> x) %{array}.(0) \
               %{array})"]
        in
        [%string
          "(let %{array} = Array.make (1 + (%{size} land 7)) %{init} in %{order.init}for \
           %{loop_var} = %{range} do %{order.step}%{array}.((%{position} land max_int) \
           mod Array.length %{array}) <- %{value} done; %{result})"])
    ]
;;
