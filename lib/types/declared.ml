(* Facts about the types the program being generated declares, cleared when a
   program starts. *)

(* For each declared type, whether it holds a value that is not first-order. *)
let not_first_order : bool array ref = ref [||]

(* For each declared type, whether it is an unboxed record. *)
let unboxed_records : bool array ref = ref [||]

(* Pairs (i, j) where polymorphic variant type [i] extends type [j]. *)
let extended_variants : (int * int) list ref = ref []

(* Pairs (i, j) where unboxed record type [j] has the fields of record type [i]. *)
let unboxed_twins : (int * int) list ref = ref []

(* Variant constructors declared with an inline record, and which of its fields
   are mutable. *)
let inline_records : (string * bool list) list ref = ref []

type extension =
  | Extensible
  | Exception

(* The variants declared as an extensible type or as exceptions. *)
let extensions : (int * extension) list ref = ref []

(* For each declared type, whether Marshal would copy an extension constructor in
   it, whose copy no longer matches. *)
let unmarshalable : bool array ref = ref [||]

let reset () =
  not_first_order := [||];
  unboxed_records := [||];
  extended_variants := [];
  unboxed_twins := [];
  inline_records := [];
  extensions := [];
  unmarshalable := [||]
;;
