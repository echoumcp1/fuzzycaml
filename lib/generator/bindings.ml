open Ty
open Ctx
open Env

(* A value bound to a variable before its use, since the evaluation order of
   arguments is unspecified. [operand] leaves some unbound. *)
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

(* The [let] that a binding's use needs, and the operand to use. With the order
   feature a value may be the operand itself, which a compiler must evaluate in
   order. A value that cannot show the order gets no draw, which shrinking would
   have to try. *)
let operand ctx ({ var; var_ty; value } as binding) =
  if shows_order value && flip ctx
  then "", [%string "(%{value} : %{var_ty#Ty})"]
  else lets [ binding ], var
;;

let operands ctx bindings =
  let lets, operands = List.split (List.map (operand ctx) bindings) in
  String.concat "" lets, operands
;;

let types bindings = List.map (fun binding -> binding.var, binding.var_ty) bindings

(* Parameters as a function declares them, each with its type. *)
let param_decls params =
  String.concat
    " "
    (List.map (fun (param, param_ty) -> [%string "(%{param} : %{param_ty#Ty})"]) params)
;;
