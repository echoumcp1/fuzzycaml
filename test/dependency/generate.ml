(* Writes a test program for [Dependency]. For each kind of type it has a correct and a wrong
   value, and passes both through the code of [depend_on]. The results must differ, or a wrong
   value that a compiler bug makes would not show in the output. They must also change with
   the number. [on_variable] gets the same test with a correct and a wrong variable.

   The types of OxCaml are written as plain OCaml, as in the erased version, so that the test
   needs no OxCaml compiler. *)
open Ty

let field name ty = { name; ty; is_mutable = false }

let declarations =
  [| Variant [ "A1", []; "A2", [] ]
   ; Variant [ "B1", []; "B2", []; "B3", []; "B4", [] ]
   ; Record [ field "c1" Bool ]
   ; Record [ field "d1" Int; field "d2" Bool ]
   ; Record [ field "e1" (Named 2); field "e2" (Named 0) ]
   ; Variant [ "F1", []; "F2", [] ]
   ; Record (List.init 5 (fun i -> field (Printf.sprintf "g%d" (i + 1)) Bool))
   ; Variant [ "H1", [ Bool ]; "H2", [] ]
   ; Variant [ "I1", [ Int; Bool ]; "I2", []; "I3", [] ]
   ; Variant [ "J1", [ Named 7 ]; "J2", [ Bool ] ]
   ; Variant [ "K1", [ Bool; Int ]; "K2", [] ]
   ; Variant [ "`L1", [ Bool; Named 7 ]; "`L2", []; "`L3", [] ]
   ; Record_unboxed_product [ "m1", Int; "m2", Bool ]
  |]
;;

(* This does nothing when it runs. It does not compile if [Ty.ty] has a new constructor, which
   then also needs a case below. [Unboxed_unit] has none, because it has only one value. *)
let (_ : ty -> unit) = function
  | Int | Bool | Float | Char | Int64 | String -> ()
  | List _ | Option _ | Pair _ | Arrow _ | Named _ | Array _ -> ()
  | Num _ | Unboxed _ | Unboxed_bool | Unboxed_unit | Unboxed_tuple _ | Or_null _ -> ()
;;

(* Each case has a name, a type, the correct value and the wrong one. *)
let cases =
  [ "bool", Bool, "true", "false"
  ; "int", Int, "4", "5"
  ; "char", Char, "'a'", "'b'"
  ; "float", Float, "1.5", "2.5"
  ; "int64", Int64, "4L", "5L"
  ; "string", String, {|"a"|}, {|"b"|}
  ; "option", Option Bool, "(Some true)", "(Some false)"
  ; "pair", Pair (Int, Bool), "(1, true)", "(1, false)"
  ; "list", List Bool, "[ true ]", "[ false ]"
  ; "variant without arguments", Named 0, "A1", "A2"
  ; "four constructors", Named 1, "B1", "B3"
  ; "extensible variant", Named 5, "F1", "F2"
  ; "record of one bool", Named 2, "{ c1 = true }", "{ c1 = false }"
  ; "first field", Named 3, "{ d1 = 5; d2 = true }", "{ d1 = 6; d2 = true }"
  ; "second field", Named 3, "{ d1 = 5; d2 = true }", "{ d1 = 5; d2 = false }"
  ; ( "record in a record"
    , Named 4
    , "{ e1 = { c1 = true }; e2 = A1 }"
    , "{ e1 = { c1 = false }; e2 = A1 }" )
  ; ( "last of five fields"
    , Named 6
    , "{ g1 = true; g2 = true; g3 = true; g4 = true; g5 = true }"
    , "{ g1 = true; g2 = true; g3 = true; g4 = true; g5 = false }" )
  ; "argument of a constructor", Named 7, "(H1 true)", "(H1 false)"
  ; "constructor with and without arguments", Named 7, "(H1 true)", "H2"
  ; "second argument", Named 8, "(I1 (1, true))", "(I1 (1, false))"
  ; "constructors without arguments", Named 8, "I2", "I3"
  ; "variant in a variant", Named 9, "(J1 (H1 true))", "(J1 (H1 false))"
  ; "inline record", Named 10, "(K1 { r0 = true; r1 = 1 })", "(K1 { r0 = false; r1 = 1 })"
  ; "polymorphic variant", Named 11, "(`L1 (true, H2))", "(`L1 (false, H2))"
  ; "polymorphic constructors", Named 11, "`L2", "`L3"
  ; "function", Arrow (Int, Bool), "(fun _ -> true)", "(fun _ -> false)"
  ; "array", Array Int, "[| 4 |]", "[| 5 |]"
  ; "boxed number", Num Int32, "4l", "5l"
  ; "unboxed int", Unboxed Int_u, "4", "5"
  ; "unboxed float", Unboxed Float_u, "1.5", "2.5"
  ; "unboxed bool", Unboxed_bool, "true", "false"
  ; "unboxed record", Named 12, "{ m1 = 1; m2 = true }", "{ m1 = 1; m2 = false }"
  ; "unboxed tuple", Unboxed_tuple [ Int; Int ], "(4, 1)", "(5, 1)"
  ; "or_null", Or_null Int, "(Some 4)", "(Some 5)"
  ]
;;

(* [depend_on] loses the wrong value of these for some numbers. It keeps the value if the sum
   of the number and the hash of the value is even, and makes a new one from the sum if it is
   odd. An odd sum always gives false for a bool, which can be the wrong value that the other
   sum keeps. The test fails when this is fixed, and then these belong in [cases]. *)
let known_losses =
  [ "array of bools", Array Bool, "[| true |]", "[| false |]"
  ; "or_null of a bool", Or_null Bool, "(Some true)", "(Some false)"
  ; ( "unboxed tuple of bools"
    , Unboxed_tuple [ Bool; Bool ]
    , "(true, false)"
    , "(false, false)" )
  ]
;;

(* Cases for [on_variable]: the type of the variable, then its correct and its wrong value.
   The result has the type bool, so only the lowest bit of the number counts. *)
let variables =
  [ "variable of type bool", Bool, "true", "false"
  ; "variable with the first or second constructor", Named 1, "B1", "B2"
  ; "variable with the second or third constructor", Named 1, "B2", "B3"
  ; ( "function as a variable"
    , Arrow (Unboxed_unit, Bool)
    , "(fun () -> true)"
    , "(fun () -> false)" )
  ]
;;

let () =
  Config.ox_mode := true;
  Config.erase := true;
  Declared.unboxed_records
  := Array.map
       (function
         | Record_unboxed_product _ -> true
         | Record _ | Variant _ -> false)
       declarations;
  Declared.extensions := [ 5, Declared.Extensible; 10, Declared.Extensible ];
  Declared.inline_records := [ "K1", [ true; false ] ];
  let ctx =
    { Ctx.tc = Obj.magic 0 (* The code here makes no draws. *)
    ; next = 0
    ; decls = declarations
    ; effects = []
    ; used = Hashtbl.create 1
    ; decides = Hashtbl.create 1
    ; all_mutable_vars = []
    ; let_mutables = []
    ; varied_args_chance = 0.
    ; live_across_chance = 0.
    ; local_bindings = 0
    }
  in
  let test check (name, ty, correct, wrong) =
    let show =
      match ty with
      | Arrow (Int, result_ty) ->
        Printf.sprintf "(fun f -> %s (f 1))" (Printer.short_printer result_ty)
      | _ -> Printer.short_printer ty
    in
    Printf.sprintf
      {|
let () =
  let change (number : int) (value : %s) : %s = %s in
  let show value : string = %s value in
  %s %S (fun number -> show (change number %s)) (fun number -> show (change number %s))
|}
      (Ty.show_ty ty)
      (Ty.show_ty ty)
      (Dependency.depend_on ctx "number" ty "value")
      show
      check
      name
      correct
      wrong
  in
  let test_variable (name, ty, correct, wrong) =
    Printf.sprintf
      {|
let () =
  let result (variable : %s) : bool = %s in
  check_wrong %S (fun _ -> string_of_bool (result %s)) (fun _ -> string_of_bool (result %s))
|}
      (Ty.show_ty ty)
      (Dependency.on_variable ctx Bool "true" ("variable", ty))
      name
      correct
      wrong
  in
  (* A program can add constructors to an extensible type. The code must return such a value
     and not fail on it. *)
  let added_constructor =
    Printf.sprintf
      {|
type t10 += Added

let () =
  let change (number : int) (value : t10) : t10 = %s in
  if change 1 Added <> Added then fail "added constructor: the value changes"
|}
      (Dependency.depend_on ctx "number" (Named 10) "value")
  in
  (* Many forms read only the lowest bit of a hash to choose a branch. *)
  let lowest_bit_of_bool =
    let bit value = Printf.sprintf "%s land 1" (Printer.hash Bool value) in
    Printf.sprintf
      {|
let () =
  check_wrong "lowest bit of the hash of a bool"
    (fun _ -> string_of_int (%s)) (fun _ -> string_of_int (%s))
|}
      (bit "true")
      (bit "false")
  in
  let tests =
    List.map (test "check") cases
    @ List.map (test "check_known_loss") known_losses
    @ List.map test_variable variables
    @ [ added_constructor; lowest_bit_of_bool ]
  in
  let program =
    (Prelude.for_upstream (Prelude.prelude ())
     :: Program.conversion_definitions ()
     :: List.mapi
          (fun i decl -> Printer.declaration i decl ^ "\n")
          (Array.to_list declarations))
    @ List.map snd (Printer.definitions ())
    @ [ {|
let failed = ref false

let fail text =
  failed := true;
  print_endline text

let numbers = List.init 200 Hashtbl.hash

let lost correct wrong =
  List.find_opt (fun number -> correct number = wrong number) numbers

let check_wrong name correct wrong =
  match lost correct wrong with
  | None -> ()
  | Some number ->
    fail (Printf.sprintf "%s: number %d gives %s for both values" name number (wrong number))

let check_known_loss name correct wrong =
  if lost correct wrong = None
  then fail (name ^ ": no wrong value is lost any more, so move this from known_losses to cases")

let check name correct wrong =
  check_wrong name correct wrong;
  if List.length (List.sort_uniq compare (List.map correct numbers)) = 1
  then fail (name ^ ": the result does not change with the number")
|}
      ]
    @ tests
    @ [ "let () = if !failed then exit 1\n" ]
  in
  print_string (Prelude.prune (String.concat "" program))
;;
