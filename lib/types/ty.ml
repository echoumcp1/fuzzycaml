open Config

type ty =
  | Int
  | Bool
  | Float
  | Char
  | Int64
  | Str
  | List of ty
  | Option of ty
  | Pair of ty * ty
  | Arrow of ty * ty
  | Named of int
  (* OxCaml only. List, Option and Pair never hold an unboxed type (Unboxed,
     UBool, UUnit, UTuple, Or_null or an unboxed record). A form that puts an unboxed value
     in such a container spells the container's type itself. *)
  | Num of boxed_number
  | Unboxed of unboxed_number
  | UBool
  | UUnit
  | UTuple of ty list
  | Or_null of ty
  | Arr of ty

and boxed_number =
  | I8
  | I16
  | I32
  | Nat
  | F32

and unboxed_number =
  | UFloat
  | UFloat32
  | UInt
  | UInt8
  | UInt16
  | UInt32
  | UInt64
  | UNativeint

let unboxed_float = Unboxed UFloat

(* Blocks bigger than this are allocated in the major heap directly. *)
let max_young_words = 256

(* An effect declared as [type _ Effect.t += Constructor : arg -> result Effect.t]. *)
type effect_decl =
  { constructor : string
  ; arg : ty
  ; result : ty
  }

(* Declared types refer only to earlier ones and hold only first-order
   values. *)
type record_field =
  { name : string
  ; ty : ty
  ; is_mutable : bool
  }

type decl =
  | Record of record_field list
  | Variant of (string * ty list) list
  | URecord of (string * ty) list

let inline_fields constructor args =
  Option.map
    (fun mutability ->
       List.mapi
         (fun index (ty, is_mutable) ->
            { name = [%string "r%{index#Int}"]; ty; is_mutable })
         (List.combine args mutability))
    (List.assoc_opt constructor !Declared.inline_records)
;;

let field_types fields = List.map (fun field -> field.name, field.ty) fields

let num_name = function
  | Int -> "int"
  | Int64 -> "int64"
  | Float -> "float"
  | Num I8 -> "int8"
  | Num I16 -> "int16"
  | Num I32 -> "int32"
  | Num Nat -> "nativeint"
  | Num F32 -> "float32"
  | Unboxed UFloat -> "float#"
  | Unboxed UFloat32 -> "float32#"
  | Unboxed UInt -> "int#"
  | Unboxed UInt8 -> "int8#"
  | Unboxed UInt16 -> "int16#"
  | Unboxed UInt32 -> "int32#"
  | Unboxed UInt64 -> "int64#"
  | Unboxed UNativeint -> "nativeint#"
  | _ -> invalid_arg "num_name"
;;

let is_num = function
  | Int | Int64 | Float | Num _ | Unboxed _ -> true
  | _ -> false
;;

let is_float = function
  | Float | Num F32 | Unboxed UFloat | Unboxed UFloat32 -> true
  | _ -> false
;;

let width = function
  | Int | Unboxed UInt -> 63
  | Num I8 | Unboxed UInt8 -> 8
  | Num I16 | Unboxed UInt16 -> 16
  | Num I32 | Unboxed UInt32 -> 32
  | _ -> 64
;;

let num_module = function
  | Int -> "Int"
  | Int64 -> "Int64"
  | Float -> "Float"
  | Num I8 -> "I8"
  | Num I16 -> "I16"
  | Num I32 -> "Int32"
  | Num Nat -> "Nativeint"
  | Num F32 -> "F32"
  | Unboxed UFloat -> "Fu"
  | Unboxed UFloat32 -> "F32u"
  | Unboxed UInt -> "Iu"
  | Unboxed UInt8 -> "I8u"
  | Unboxed UInt16 -> "I16u"
  | Unboxed UInt32 -> "I32u"
  | Unboxed UInt64 -> "I64u"
  | Unboxed UNativeint -> "Natu"
  | _ -> invalid_arg "num_module"
;;

let boxed_of = function
  | Unboxed UFloat -> Float
  | Unboxed UFloat32 -> Num F32
  | Unboxed UInt -> Int
  | Unboxed UInt8 -> Num I8
  | Unboxed UInt16 -> Num I16
  | Unboxed UInt32 -> Num I32
  | Unboxed UInt64 -> Int64
  | Unboxed UNativeint -> Num Nat
  | t -> t
;;

let boxed_numbers = [ I8; I16; I32; Nat; F32 ]

let unboxed_numbers =
  [ UFloat; UFloat32; UInt; UInt8; UInt16; UInt32; UInt64; UNativeint ]
;;

let newer_numbers =
  List.map (fun n -> Num n) boxed_numbers @ List.map (fun u -> Unboxed u) unboxed_numbers
;;

let unboxed_scalars () =
  (if on "numbers"
   then List.map (fun number -> Unboxed number) unboxed_numbers
   else [ unboxed_float ])
  @ (if on "ubools" then [ UBool ] else [])
  @ if on "uunits" then [ UUnit ] else []
;;

(* Float-to-integer conversions saturate, since out-of-range results are unspecified. *)
let conversions = ref []

let conversion from_ty to_ty =
  let identifier t = String.map (fun c -> if c = '#' then 'u' else c) (num_name t) in
  let name = [%string "cv_%{identifier from_ty}_%{identifier to_ty}"] in
  if not (List.mem_assoc name !conversions)
  then conversions := (name, (from_ty, to_ty)) :: !conversions;
  name
;;

let convert from_ty to_ty value =
  if from_ty = to_ty
  then value
  else if is_float from_ty && not (is_float to_ty)
  then (
    let as_float =
      if from_ty = Float
      then value
      else [%string "(%{conversion from_ty Float} %{value})"]
    in
    let as_int64 = [%string "(fsat %{width to_ty#Int} %{as_float})"] in
    if to_ty = Int64
    then as_int64
    else [%string "(%{conversion Int64 to_ty} %{as_int64})"])
  else [%string "(%{conversion from_ty to_ty} %{value})"]
;;

let rec show_ty = function
  | Int -> "int"
  | Bool -> "bool"
  | Float -> "float"
  | Char -> "char"
  | Int64 -> "int64"
  | Str -> "string"
  | List t -> [%string "(%{show_ty t} list)"]
  | Option t -> [%string "(%{show_ty t} option)"]
  | Pair (a, b) -> [%string "(%{show_ty a} * %{show_ty b})"]
  | Arrow (a, b) -> [%string "(%{show_ty a} -> %{show_ty b})"]
  | Named i -> [%string "t%{i#Int}"]
  | Num I32 -> "int32"
  | Num Nat -> "nativeint"
  | Unboxed UFloat -> ox_syntax "float#" "float"
  | (Num _ | Unboxed _) as t -> num_module t ^ ".t"
  | UBool -> ox_syntax "bool#" "bool"
  | UUnit -> ox_syntax "unit#" "unit"
  | UTuple ts -> unboxed_hash () ^ "(" ^ String.concat " * " (List.map show_ty ts) ^ ")"
  | Or_null t -> "(" ^ show_ty t ^ ox_syntax " or_null)" " option)"
  | Arr t -> [%string "(%{show_ty t} array)"]
;;

(* for %{t#Ty} in [%string] *)
let to_string = show_ty

(* float32 is not first-order, to avoid polymorphic comparison of float32 NaNs.
   *)
let rec first_order = function
  | Int | Bool | Float | Char | Int64 | Str | Num (I8 | I16 | I32 | Nat) -> true
  | Named i -> not !Declared.not_first_order.(i)
  | Num F32 | Unboxed _ | UBool | UUnit | UTuple _ | Or_null _ | Arr _ -> false
  | List t | Option t -> first_order t
  | Pair (a, b) -> first_order a && first_order b
  | Arrow _ -> false
;;

let is_extension = function
  | Named i -> List.mem_assoc i !Declared.extensions
  | _ -> false
;;

let restricted = function
  | Unboxed _ | UBool | UUnit | UTuple _ | Or_null _ -> true
  | Named i -> !Declared.unboxed_records.(i)
  | _ -> false
;;

(* Values of these types are represented the same in the erased version, so they
   hash the same. *)
let rec same_repr = function
  | Int | Bool | Char | Str | Int64 | Float -> true
  | List t | Option t -> same_repr t
  | Pair (a, b) -> same_repr a && same_repr b
  | _ -> false
;;

let rec has_unboxed t =
  match t with
  | Named i -> !Declared.not_first_order.(i)
  | List t | Option t -> has_unboxed t
  | Pair (a, b) -> has_unboxed a || has_unboxed b
  | t ->
    (not (first_order t))
    &&
      (match t with
      | Arrow _ -> false
      | _ -> true)
;;

(* Marshal copies a value. The copy of a closure includes what the closure captured, and
   backends differ in what they capture. The copy of an extension constructor no longer
   matches the original. *)
let rec marshalable = function
  | Arrow _ -> false
  | List t | Option t | Arr t | Or_null t -> marshalable t
  | Pair (a, b) -> marshalable a && marshalable b
  | UTuple tys -> List.for_all marshalable tys
  | Named i -> not !Declared.unmarshalable.(i)
  | Int | Bool | Float | Char | Int64 | Str | Num _ | Unboxed _ | UBool | UUnit -> true
;;
