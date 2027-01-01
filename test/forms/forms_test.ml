(* Every form can be generated in every mode that supports it, and --test-form sees where it
   runs. This needs no compiler. *)
open Hegel

(* In a program with all features, more than a hundred forms compete, and these forms almost
   never appear. With only the features listed here, at least 2 of 100 programs contain
   them. *)
let features_of_rare_forms =
  [ ( [ "array_comprehension"; "iarray_comprehension"; "list_comprehension" ]
    , [ "arrayops"; "comprehensions" ] )
  ; [ "array_index_get" ], [ "arrays"; "block_indices" ]
  ; ( [ "block_index_get"; "block_index_set"; "guard_writes"; "record_field" ]
    , [ "block_indices"; "mutables"; "records" ] )
  ; [ "byte_swap" ], [ "memory"; "numbers" ]
  ; [ "catch_raising_operation"; "raise_with_payload" ], [ "assigns"; "exceptions" ]
  ; ( [ "element_address"; "field_address" ]
    , [ "addresses"; "arrays"; "mutables"; "records" ] )
  ; [ "local_call" ], [ "arrays"; "locals"; "loops" ]
  ; [ "mixed_record_walk"; "write_barrier" ], [ "gc"; "mutables"; "records" ]
  ; [ "raise" ], [ "exits" ]
  ; [ "raise_declared"; "saved_exception" ], [ "exceptions"; "inline_records"; "records" ]
  ; [ "recursive_constructor"; "recursive_list" ], [ "recursive_values" ]
  ; [ "variant_coercion" ], [ "polymorphism" ]
  ]
;;

let programs_with_all_features = 150

(* Far more programs than a form needs, so that the result does not depend on the seed. Only
   a form that is really missing takes this many. *)
let max_programs = 2000
let programs_per_run = 50
let seed = Option.bind (Sys.getenv_opt "FORMS_TEST_SEED") int_of_string_opt
let programs = ref 0

(* Forms that --test-form does not see everywhere, because some of their code is not passed to
   [Places.mark]. *)
let without_place = ref []

(* Forms in programs of a mode that does not support them, according to [Form.missing]. *)
let unexpected = ref []
let add list names = list := List.sort_uniq compare (names @ !list)

(* Generates programs until they have contained all of [forms], and returns the forms that are
   still missing after [max_programs]. *)
let rec generate ~ox ~supported ~swarm ~max_programs forms =
  if forms = [] || max_programs <= 0
  then forms
  else (
    let missing = ref forms in
    let settings =
      { (Settings.create
           ~test_cases:(min programs_per_run max_programs)
           ~seed:(Hashtbl.hash (seed, !programs))
           ())
        with
        suppress_health_check = Program.health_checks_off
      ; database = Disabled
      ; phases = [ Generate ]
      }
    in
    Config.swarm := swarm;
    run_hegel_test ~settings (fun tc ->
      if !missing <> []
      then (
        Form.tested := Config.all_forms;
        let (_ : string) = Program.program ~ox ~effect_syntax:true tc in
        incr programs;
        let uses = Places.uses !Form.last_program in
        let found = List.map fst uses in
        add unexpected (List.filter (Fun.negate supported) found);
        add
          without_place
          (List.filter_map
             (fun (form, has_place) -> if has_place then None else Some form)
             uses);
        missing := List.filter (fun form -> not (List.mem form found)) !missing));
    generate
      ~ox
      ~supported
      ~swarm
      ~max_programs:(max_programs - programs_per_run)
      !missing)
;;

let () =
  let mode = Sys.argv.(1) in
  let ox = mode <> "ocaml" in
  Config.props := mode = "props";
  Config.available := List.map (fun probe -> probe.Backend.feature) Backend.probes;
  let supported form = Form.missing ~ox ~effect_syntax:true form = None in
  let generate = generate ~ox ~supported in
  let all_features = { Config.forced = []; pool = Config.all_features; chance = 0.5 } in
  let generate_rare missing (rare_forms, features) =
    let rare, others = List.partition (fun form -> List.mem form rare_forms) missing in
    let swarm = { Config.forced = features; pool = features; chance = 0.5 } in
    others @ generate ~swarm ~max_programs rare
  in
  let missing =
    List.filter supported Config.all_forms
    |> generate ~swarm:all_features ~max_programs:programs_with_all_features
  in
  let missing = List.fold_left generate_rare missing features_of_rare_forms in
  let missing = generate ~swarm:all_features ~max_programs missing in
  if missing <> []
  then
    Printf.printf
      "%s: %d programs did not contain %s. If a form is only rare, add it to \
       features_of_rare_forms.\n"
      mode
      !programs
      (String.concat ", " missing);
  if !without_place <> []
  then
    Printf.printf
      "%s: --test-form does not see all code of %s. Pass it to Places.mark.\n"
      mode
      (String.concat ", " !without_place);
  if !unexpected <> []
  then
    Printf.printf
      "%s: programs contain %s, but Form.missing says that this mode does not support it.\n"
      mode
      (String.concat ", " !unexpected);
  if seed <> None then Printf.printf "%s: %d programs\n" mode !programs;
  if missing <> [] || !without_place <> [] || !unexpected <> [] then exit 1
;;
