open Config
open Ty

let use body_ty body (param, param_ty) =
  let printable =
    first_order param_ty && (is_num param_ty || not (restricted param_ty))
  in
  if Text.mentions body param
  then body
  else if printable && Assigns.can_add_dependency body_ty
  then (
    let hash = [%string "Hashtbl.hash (%{Printer.short_printer param_ty} %{param})"] in
    [%string "(%{Assigns.add_dependency body_ty (\"(\" ^ body ^ \")\") hash})"])
  else [%string "(let _ = Sys.opaque_identity %{param} in %{body})"]
;;

(* The body of a function, changed so that it uses all of [params] if this program should
   have no unused parameters. If the type of the result allows it, a wrong argument then
   changes the result. *)
let all body_ty params body =
  if on "no_unused_params" && !checks_on
  then List.fold_left (use body_ty) body params
  else body
;;
