(* Code that turns a value into an int that changes with each part of the value. The value
   can be local, which the functions of [Printer] do not accept. *)
open Config
open Ty
open Ctx

type reader =
  { name : string
  ; definition : string
  }

(* The functions that the program needs. A reader comes before the readers that it
   calls. *)
let readers : (ty * reader) list ref = ref []
let hash_shown ty value = [%string "Hashtbl.hash (%{Printer.short_printer ty} %{value})"]

(* Unboxing gives a number that is not local. *)
let hash_boxed boxed_ty unboxed_kind value =
  let unboxed_ty = Unboxed unboxed_kind in
  let unbox = [%string "%{num_module unboxed_ty}.of_%{num_name boxed_ty}"] in
  hash_shown unboxed_ty [%string "(%{unbox} %{value})"]
;;

(* [numbers] has at least one element. *)
let combine numbers =
  List.fold_left
    (fun combined number -> [%string "((%{combined} * 31) + %{number})"])
    (List.hd numbers)
    (List.tl numbers)
;;

(* [value] is a variable, a field or a call in parentheses. *)
let rec read ctx ty value =
  match ty with
  | Int -> value
  | Bool -> [%string "(Bool.to_int %{value})"]
  | Char -> [%string "(Char.code %{value})"]
  | Unboxed_unit | Arrow _ -> "0"
  | Float -> hash_boxed ty Float_u value
  | Int64 -> hash_boxed ty Int64_u value
  | Num Int32 -> hash_boxed ty Int32_u value
  | Num Nativeint -> hash_boxed ty Nativeint_u value
  | Num Float32 -> hash_boxed ty Float32_u value
  | Num (Int8 | Int16) | Unboxed _ | Unboxed_bool -> hash_shown ty value
  | String | List _ | Option _ | Pair _ | Named _ | Unboxed_tuple _ | Or_null _ | Array _
    -> [%string "%{reader_name ctx ty} %{value}"]

and reader_name ctx ty =
  match List.assoc_opt ty !readers with
  | Some { name; _ } -> name
  | None ->
    let body = read_parts ctx ty "value" in
    let name = [%string "read_%{List.length !readers#Int}"] in
    let mode = local_mode () in
    let definition =
      [%string "let[@inline never] %{name} (value : %{ty#Ty}%{mode}) : int = %{body}\n"]
    in
    readers := (ty, { name; definition }) :: !readers;
    name

(* The same number as [read], from code that reads the parts of [value] in place. *)
and read_parts ctx ty value =
  let parts types = List.mapi (fun index _ -> [%string "part%{index#Int}"]) types in
  let read_all types values =
    List.map2 (fun ty value -> [%string "(%{read ctx ty value})"]) types values
  in
  let destructure types pattern =
    let parts = parts types in
    [%string
      "(match %{value} with %{pattern parts} -> %{combine (read_all types parts)})"]
  in
  let fields dot fields =
    let names, types = List.split fields in
    combine (read_all types (List.map (fun name -> value ^ dot ^ name) names))
  in
  let indexed ~length ~get elem_ty =
    let element = read ctx elem_ty [%string "(%{get} %{value} index)"] in
    [%string
      "(let number = ref (%{length} %{value}) in for index = 0 to %{length} %{value} - 1 \
       do number := (!number * 31) + %{element} done; !number)"]
  in
  match ty with
  | String -> indexed ~length:"String.length" ~get:"String.get" Char
  | Array elem_ty -> indexed ~length:"local_array_length" ~get:"local_array_get" elem_ty
  | List elem_ty ->
    let mode = local_mode () in
    let number = read ctx elem_ty "part" in
    [%string
      "(let rec read_rest number (rest : %{ty#Ty}%{mode}) = match rest with [] -> number \
       | part :: rest -> read_rest ((number * 31) + %{number}) rest in read_rest 1 \
       %{value})"]
  | Option content_ty ->
    let number = read ctx content_ty "part" in
    [%string "(match %{value} with None -> 0 | Some part -> 31 + %{number})"]
  | Or_null content_ty ->
    let number = read ctx content_ty "part" in
    [%string
      "(match %{value} with %{null_constructor ()} -> 0 | %{this_constructor ()} part -> \
       31 + %{number})"]
  | Pair (first, second) ->
    destructure [ first; second ] (fun parts ->
      [%string "(%{String.concat \", \" parts})"])
  | Unboxed_tuple types -> destructure types unboxed_tuple
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record record_fields -> fields "." (field_types record_fields)
     | Record_unboxed_product record_fields -> fields (ox_syntax ".#" ".") record_fields
     | Variant constructors ->
       let arm index (constructor, types) =
         let parts = parts types in
         let number = combine (string_of_int index :: read_all types parts) in
         [%string "%{Literal.construct constructor parts} -> %{number}"]
       in
       let arms = String.concat " | " (List.mapi arm constructors) in
       [%string "(match %{value} with %{arms})"])
  | Int
  | Bool
  | Float
  | Char
  | Int64
  | Arrow _
  | Num _
  | Unboxed _
  | Unboxed_bool
  | Unboxed_unit -> read ctx ty value
;;

(* The definitions of the readers, each with its name, in the order that they need. *)
let definitions () =
  List.rev_map (fun (_, { name; definition }) -> [ name ], definition) !readers
;;
