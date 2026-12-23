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

(* Returns a [let] and the operand to write where the value is used. With the order or
   assigns feature, the operand can be the value itself, to test that the compiler keeps
   the evaluation order. A value that cannot show a wrong order gets no draw, because the
   shrinker would only waste time on it. *)
let operand ctx ({ var; var_ty; value } as binding) =
  if shows_order ctx value && flip ctx
  then "", [%string "(%{value} : %{var_ty#Ty})"]
  else lets [ binding ], var
;;

(* Like [operand], for a primitive that can raise. *)
let raising_operand ctx binding =
  if assigns_in_raising_operands
  then operand ctx binding
  else lets [ binding ], binding.var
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
