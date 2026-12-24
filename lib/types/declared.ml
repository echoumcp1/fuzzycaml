(* Facts about the types the program being generated declares, cleared when a
   program starts. *)

(* For each declared type, whether it holds a value that is not first-order. *)
let not_first_order : bool array ref = ref [||]

(* For each declared type, whether it is an unboxed record. *)
let unboxed_records : bool array ref = ref [||]

(* Pairs (i, j) where polymorphic variant type [i] extends type [j]. *)
let extended_variants : (int * int) list ref = ref []

(* Pairs (i, j) where unboxed record type [j] has the fields of record type [i]. *)
let unboxed_versions : (int * int) list ref = ref []

(* For each constructor with an inline record, which of its fields are mutable. *)
let inline_records : (string * bool list) list ref = ref []

type extension =
  | Extensible
  | Exception

(* The variants that are declared as an extensible type or as exceptions. *)
let extensions : (int * extension) list ref = ref []

(* For each declared type, whether it can contain a function or an extension constructor.
   [Ty.marshalable] says why those must not be marshaled. *)
let unmarshalable : bool array ref = ref [||]

let reset () =
  not_first_order := [||];
  unboxed_records := [||];
  extended_variants := [];
  unboxed_versions := [];
  inline_records := [];
  extensions := [];
  unmarshalable := [||]
;;
