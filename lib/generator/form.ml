(* The forms that each program must contain, from FUZZYCAML_FORMS. A form that is chosen can
   still be dropped later, so the complete program is searched for them: each of these forms
   starts with a comment that names it, which is removed after the search. *)
let required =
  lazy
    (let names =
       Option.fold
         ~none:[]
         ~some:(Text.split_nonempty ',')
         (Sys.getenv_opt "FUZZYCAML_FORMS")
     in
     List.iter
       (fun name ->
          if not (List.mem name Config.all_forms)
          then
            failwith
              [%string
                "FUZZYCAML_FORMS: unknown form %{name}. The forms are: %{String.concat \
                 \", \" Config.all_forms}"])
       names;
     names)
;;

(* The forms that are only generated with --ox or --props. *)
let ox_forms =
  [ "array_comprehension"
  ; "array_index_get"
  ; "bigstring_access"
  ; "block_index_get"
  ; "block_index_set"
  ; "byte_swap"
  ; "bytes_access"
  ; "element_address"
  ; "field_address"
  ; "iarray"
  ; "iarray_comprehension"
  ; "let_mutable"
  ; "list_comprehension"
  ; "local_binding"
  ; "local_call"
  ; "mixed_record_walk"
  ; "number_comparison"
  ; "number_conversion"
  ; "or_null_match"
  ; "string_access"
  ; "unboxed_float_array"
  ; "unboxed_tuple"
  ]
  @ List.map (fun form -> "layouts." ^ form) Config.layout_forms
;;

(* What the form [name] needs and this run does not have. *)
let missing ~ox ~effect_syntax name =
  let needs what available = if available then None else Some what in
  match name with
  | "zero_alloc" -> needs "--props" !Config.props
  | "simd" ->
    needs "--props and an OxCaml compiler for arm64" (!Config.props && !Config.neon)
  | "variant_coercion" -> needs "a run without --ox and --props" (not ox)
  | _ when List.mem name ox_forms && not ox -> Some "--ox or --props"
  | "atomic_field" -> needs "compilers with Atomic.Loc" (Config.has "atomic_loc")
  | "atomic_array" -> needs "compilers with Atomic.Array" (Config.has "atomic_array")
  | "effect_pattern" -> needs "compilers from OCaml 5.3 on" effect_syntax
  | "element_address" ->
    needs
      "OxCaml compilers that share a pattern for mutable addresses"
      (Config.has "address_sigil" || Config.has "address_keyword")
  | "layouts.list"
  | "layouts.option"
  | "layouts.ref"
  | "layouts.tuple"
  | "layouts.labeled_args" ->
    needs
      "OxCaml compilers that allow unboxed values in lists"
      (Config.has "unboxed_elements")
  | _ -> None
;;

(* Stops before the first program if this run cannot generate one of the forms. *)
let check_available ~ox ~effect_syntax =
  List.iter
    (fun name ->
       Option.iter
         (fun what -> failwith [%string "FUZZYCAML_FORMS: %{name} needs %{what}"])
         (missing ~ox ~effect_syntax name))
    (Lazy.force required)
;;

let marker name = [%string "(*form %{name}*)"]

let mark name code =
  assert (List.mem name Config.all_forms);
  if List.mem name (Lazy.force required) then marker name ^ code else code
;;

let without_markers code =
  Markers.without_all (List.map marker (Lazy.force required)) code
;;

let all_in code =
  List.for_all (fun name -> Text.contains code (marker name)) (Lazy.force required)
;;

(* The programs that contain the forms, over all runs of Hegel. *)
let programs_kept = ref 0

let require_in tc code =
  Hegel.assume tc (all_in code);
  incr programs_kept
;;
