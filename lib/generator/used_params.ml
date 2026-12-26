open Config

(* The body of a function, changed so that its result depends on the [params] that it does not
   mention, if this program should have no unused parameters. A parameter stays unused if its
   type has no values that print differently. *)
let all ctx body_ty params body =
  if on "no_unused_params" && !checks_on
  then
    List.fold_left
      (fun body (param, param_ty) ->
         if Text.mentions body param
         then body
         else Dependency.on_variable ctx body_ty body (param, param_ty))
      body
      params
  else body
;;
