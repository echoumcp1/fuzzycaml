open Ty
open Ctx
open Env

(* A value bound to a variable before its use, since the evaluation order of
   arguments is unspecified. *)
type binding =
  { var : string
  ; var_ty : ty
  ; value : string
  }

let bindings ctx gen env count params prefix =
  List.init count (fun _ ->
    let var_ty, value = gen.of_shape env (Any params) in
    { var = fresh ctx (prefix var_ty); var_ty; value })
;;

let lets bindings =
  String.concat
    ""
    (List.map
       (fun { var; var_ty; value } ->
          [%string "let %{var} : %{var_ty#Ty} = %{value} in "])
       bindings)
;;

let types bindings = List.map (fun binding -> binding.var, binding.var_ty) bindings
let names bindings = List.map (fun binding -> binding.var) bindings

(* Parameters as a function declares them, each with its type. *)
let param_decls params =
  String.concat
    " "
    (List.map (fun (param, param_ty) -> [%string "(%{param} : %{param_ty#Ty})"]) params)
;;
