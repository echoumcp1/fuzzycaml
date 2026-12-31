open Config
open Ty
open Ctx
open Literal

(* Whether [value] can make a different value of this type. *)
let rec possible ctx = function
  | ty when is_num ty -> true
  | Bool | Unboxed_bool | Char | String | Option _ | Or_null _ | List _ | Array _ -> true
  | Pair (first, second) -> possible ctx first || possible ctx second
  | Unboxed_tuple component_tys -> List.exists (possible ctx) component_tys
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record fields -> List.exists (fun field -> possible ctx field.ty) fields
     | Record_unboxed_product fields ->
       List.exists (fun (_, ty) -> possible ctx ty) fields
     | Variant [ (_, args) ] -> List.exists (possible ctx) args
     | Variant _ -> true)
  | _ -> false
;;

(* Upstream OCaml has no primitive with the name that [convert] uses for [float]. *)
let of_int ty value =
  if ty = Float then [%string "(float_of_int %{value})"] else convert Int ty value
;;

(* Code for a value of type [ty] that always differs from [old], which is a variable or
   another short read. [step] draws code for an odd integer from 1 to 99, and [fresh_value]
   draws code for any value of a type. *)
let rec value ctx ~step ~fresh_value ty old =
  let changed = value ctx ~step ~fresh_value in
  (* One of [parts], each a name and a type, is changed. The others are copied. *)
  let change_one parts =
    let changeable = List.filter (fun (_, part_ty) -> possible ctx part_ty) parts in
    let chosen, _ = pick ctx changeable in
    List.map
      (fun (part, part_ty) -> if part = chosen then changed part_ty part else part)
      parts
  in
  let named tys = List.map (fun ty -> fresh ctx "c", ty) tys in
  let names = List.map fst in
  match ty with
  | Int -> [%string "((%{old} * 31) + %{step ()})"]
  | ty when is_float ty ->
    let added = fresh ctx "c" in
    let sum = [%string "%{num_module ty}.add %{old} %{of_int ty added}"] in
    (* Adding a small number to a large one can give the same number. The code of
       [step] is outside the [if], so that it always runs. *)
    [%string
      "(let %{added} = %{step ()} in if Float.abs %{convert ty Float old} < 1e6 then \
       %{sum} else %{of_int ty \"1\"})"]
  | ty when is_num ty -> [%string "(%{num_module ty}.add %{old} %{of_int ty (step ())})"]
  | Bool -> [%string "(not %{old})"]
  | Unboxed_bool ->
    let if_true = unboxed_bool true
    and if_false = unboxed_bool false in
    [%string "(match %{old} with %{if_true} -> %{if_false} | %{if_false} -> %{if_true})"]
  | Char -> [%string "(Char.chr ((Char.code %{old} + %{step ()}) land 255))"]
  | String -> [%string "(%{old} ^ string_of_int %{step ()})"]
  | List elem_ty -> [%string "(%{fresh_value elem_ty} :: %{old})"]
  | Option content_ty ->
    [%string
      "(match %{old} with None -> Some %{fresh_value content_ty} | Some _ -> None)"]
  | Or_null content_ty ->
    let null = null_constructor () in
    [%string
      "(match %{old} with %{null} -> %{this (fresh_value content_ty)} | %{this \"_\"} -> \
       %{null})"]
  | Array elem_ty ->
    let elem () = [%string "(%{fresh_value elem_ty} : %{elem_ty#Ty})"] in
    let first = elem () in
    let second = elem () in
    [%string
      "(if array_length %{old} = 1 then [| %{first}; %{second} |] else [| %{first} |])"]
  | Pair (first_ty, second_ty) ->
    let parts = named [ first_ty; second_ty ] in
    let tuple parts = "(" ^ String.concat ", " parts ^ ")" in
    [%string "(let %{tuple (names parts)} = %{old} in %{tuple (change_one parts)})"]
  | Unboxed_tuple component_tys ->
    let parts = named component_tys in
    [%string
      "(let %{unboxed_tuple (names parts)} = %{old} in %{unboxed_tuple (change_one \
       parts)})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record fields ->
       let changeable = List.filter (fun field -> possible ctx field.ty) fields in
       let { name; ty; _ } = pick ctx changeable in
       let field = [%string "(%{old}).%{name}"] in
       [%string "{ %{old} with %{name} = %{changed ty field} }"]
     | Record_unboxed_product fields ->
       let name, ty = pick ctx (List.filter (fun (_, ty) -> possible ctx ty) fields) in
       let dot = ox_syntax ".#" "." in
       let field = [%string "(%{old})%{dot}%{name}"] in
       unboxed_record [%string "%{old} with %{name} = %{changed ty field}"]
     | Variant [ (constructor, arg_tys) ] ->
       let parts = named arg_tys in
       [%string
         "(match %{old} with %{construct constructor (names parts)} -> %{construct \
          constructor (change_one parts)})"]
     | Variant constructors ->
       let index = int_in ctx 0 (List.length constructors - 2) in
       let constructor, arg_tys = List.nth constructors index in
       let other, other_tys = List.nth constructors (index + 1) in
       let pattern = construct constructor (List.map (fun _ -> "_") arg_tys) in
       let if_equal = construct other (List.map fresh_value other_tys) in
       let if_different = construct constructor (List.map fresh_value arg_tys) in
       [%string "(match %{old} with %{pattern} -> %{if_equal} | _ -> %{if_different})"])
  | _ -> invalid_arg "Mutate_val.value"
;;

let constant_step ctx () = string_of_int ((2 * int_in ctx 0 49) + 1)
