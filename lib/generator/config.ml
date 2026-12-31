(* Whether the program being generated may use OxCaml extensions. *)
let ox_mode = ref false

(* Whether the program may use OCaml 5.3's effect handler syntax. *)
let effect_syntax_on = ref false

(* Whether programs check properties of one compiler instead of comparing
   several. *)
let props = ref false

(* Whether generated code may contain wrappers, EMI regions, observed values and
   hashed conditions. They are left out of junk, to keep programs small, and of
   the body of a [@zero_alloc] function, which they would make allocate. *)
let checks_on = ref true

let without_checks f =
  let old = !checks_on in
  checks_on := false;
  Fun.protect ~finally:(fun () -> checks_on := old) f
;;

(* Whether programs are printed without OxCaml's modes, layouts and other
   extensions, which only change how values are represented. *)
let erase = ref false
let ox_syntax ox ocaml = if !erase then ocaml else ox

(* OxCaml spellings, which the erased version writes as plain OCaml. *)
let unboxed_hash () = ox_syntax "#" ""
let null_constructor () = ox_syntax "Null" "None"
let this_constructor () = ox_syntax "This" "Some"
let unboxed_bool value = unboxed_hash () ^ string_of_bool value
let unboxed_unit () = unboxed_hash () ^ "()"
let unboxed_tuple xs = unboxed_hash () ^ "(" ^ String.concat ", " xs ^ ")"

(* The forms of the layouts feature, each a feature of its own. *)
let layout_forms =
  [ "identity"
  ; "application"
  ; "record"
  ; "abstract"
  ; "functor"
  ; "wrapper"
  ; "list"
  ; "option"
  ; "ref"
  ; "tuple"
  ; "many_args"
  ; "labeled_args"
  ; "literal_match"
  ]
;;

(* Swarm testing: each program enables a random subset of features, and
   shrinking can disable the ones a failure does not need. A dotted name is one
   form of the feature before the dot. *)
let all_features =
  [ "arrays"
  ; "atomics"
  ; "deep"
  ; "side_effects"
  ; "effect_syntax"
  ; "effects"
  ; "exits"
  ; "toplevel_exits"
  ; "exceptions"
  ; "gadt"
  ; "gc"
  ; "lazy"
  ; "locals"
  ; "loops"
  ; "many_args"
  ; "modules"
  ; "opaque"
  ; "partial_application"
  ; "polymorphism"
  ; "records"
  ; "recursive_values"
  ; "identical_branches"
  ; "shallow"
  ; "strings"
  ; "tmc"
  ; "tail_calls"
  ; "mutables"
  ; "numbers"
  ; "or_null"
  ; "unboxed_bools"
  ; "unboxed_units"
  ; "unboxed_records"
  ; "unboxed_tuples"
  ; "objects"
  ; "functors"
  ; "includes"
  ; "observe"
  ; "interrupts"
  ; "bigarrays"
  ; "comprehensions"
  ; "simd"
  ; "block_indices"
  ; "addresses"
  ; "arrayops"
  ; "polymorphic_variants"
  ; "letops"
  ; "marshal"
  ; "layouts"
  ; "memory"
  ; "bigstrings"
  ; "order"
  ; "assigns"
  ; "recursive_modules"
  ; "inline_records"
  ; "varied_args"
  ; "live_across"
  ; "requested_params"
  ; "requested_calls"
  ; "repeated_values"
  ; "no_dead_code"
  ; "no_unused_params"
  ]
  @ List.map (fun form -> "layouts." ^ form) layout_forms
;;

let features = ref all_features
let on feature = List.mem feature !features

(* The features that make a function whose calls can take every branch of its body. *)
let needed_without_dead_code = [ "varied_args"; "requested_params"; "requested_calls" ]

(* Whether this program should have no code that never runs. Code that is made to stay dead,
   such as the wrappers of props mode, does not count. *)
let without_dead_code () =
  !checks_on && on "no_dead_code" && List.for_all on needed_without_dead_code
;;

(* Library features that every backend's compiler has, found by [Backend.probe]. *)
let available : string list ref = ref []
let has feature = List.mem feature !available

(* Whether the OxCaml backends target arm64, whose vector builtins [Neon] declares. *)
let neon = ref false

(* Repeats an enabled feature's choices so it is generated more often. *)
let boost forms = List.concat (List.init 5 (fun _ -> forms))
