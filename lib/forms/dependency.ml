(* Code whose result changes with another value, so that a wrong value reaches the output. *)
open Config
open Ty
open Ctx
open Literal

(* A value of type [ty] that changes with the int variable [number], as far as the
   type allows. *)
let rec from_number ctx number ty =
  let from_number = from_number ctx number in
  match ty with
  | Int -> number
  | Bool -> [%string "(%{number} land 1 = 0)"]
  | Unboxed_bool ->
    [%string
      "(if %{number} land 1 = 0 then %{unboxed_bool true} else %{unboxed_bool false})"]
  | Unboxed_unit -> unboxed_unit ()
  | Char -> [%string "(Char.chr (%{number} land 255))"]
  | Float -> [%string "(float_of_int %{number})"]
  | Int64 -> [%string "(Int64.of_int %{number})"]
  | String -> [%string "(string_of_int %{number})"]
  | Num _ | Unboxed _ -> convert Int ty number
  | List elem_ty -> [%string "[%{from_number elem_ty}]"]
  | Array elem_ty -> [%string "[| %{from_number elem_ty} |]"]
  | Option elem_ty -> [%string "(Some %{from_number elem_ty})"]
  | Or_null elem_ty -> this (from_number elem_ty)
  | Pair (first, second) -> [%string "(%{from_number first}, %{from_number second})"]
  | Unboxed_tuple types -> unboxed_tuple (List.map from_number types)
  | Arrow (arg, result) -> [%string "(fun (_ : %{arg#Ty}) -> %{from_number result})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record fields -> [%string "{ %{field_values from_number (field_types fields)} }"]
     | Record_unboxed_product fields -> unboxed_record (field_values from_number fields)
     | Variant constructors ->
       let build (constructor, args) =
         construct constructor (List.map from_number args)
       in
       (match List.find_opt (fun (_, args) -> args <> []) constructors, constructors with
        | Some constructor, _ -> build constructor
        | None, first :: second :: _ ->
          [%string "(if %{number} land 1 = 0 then %{build first} else %{build second})"]
        | None, _ -> build (List.hd constructors)))
;;

(* An expression that runs [body] and changes with [number]. A type such as a record
   has no simple way to combine the two, so [number] decides whether the result is
   [body] or a value made from [number]. *)
let rec depend_on ctx number ty body =
  match ty with
  | Bool -> [%string "(%{body} <> (%{number} land 1 = 0))"]
  | Char -> [%string "(Char.chr ((Char.code %{body} + %{number}) land 255))"]
  | String -> [%string "(%{body} ^ string_of_int %{number})"]
  | List elem_ty -> [%string "(%{from_number ctx number elem_ty} :: %{body})"]
  | ty when is_num ty ->
    [%string "(%{num_module ty}.add %{body} %{from_number ctx number ty})"]
  | Pair (first_ty, second_ty) ->
    let first = fresh ctx "first" in
    let second = fresh ctx "second" in
    [%string
      "(let %{first}, %{second} = %{body} in (%{depend_on ctx number first_ty first}, \
       %{depend_on ctx number second_ty second}))"]
  | Option elem_ty ->
    let value = fresh ctx "value" in
    [%string
      "(match %{body} with None -> Some %{from_number ctx number elem_ty} | Some \
       %{value} -> Some %{depend_on ctx number elem_ty value})"]
  | _ ->
    let value = fresh ctx "value" in
    [%string
      "(let %{value} : %{ty#Ty} = %{body} in if %{number} land 1 = 0 then %{value} else \
       %{from_number ctx number ty})"]
;;

(* An int that changes with a value of type [ty], if its printed form does. A function is
   applied to a literal. *)
let rec hash_of ctx ty value =
  match ty with
  | Arrow (arg_ty, result_ty) ->
    hash_of ctx result_ty [%string "(%{value} %{paren (literal ctx arg_ty)})"]
  | _ when Printer.shows ty ->
    Some [%string "Hashtbl.hash (%{Printer.short_printer ty} %{value})"]
  | _ -> None
;;

(* [body], changed so that its result depends on the variable, if the type of the variable
   allows it. *)
let on_variable ctx body_ty body (var, var_ty) =
  match hash_of ctx var_ty var with
  | None -> body
  | Some hash ->
    let number = fresh ctx "h" in
    let changed = depend_on ctx number body_ty ("(" ^ body ^ ")") in
    [%string "(let %{number} = %{hash} in %{changed})"]
;;
