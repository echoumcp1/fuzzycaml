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

(* Variant constructors declared with an inline record. *)
let inline_records : string list ref = ref []

let reset () =
  not_first_order := [||];
  unboxed_records := [||];
  extended_variants := [];
  unboxed_twins := [];
  inline_records := []
;;
