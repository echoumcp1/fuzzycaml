(* What FuzzyCaml does with the results of a program: keep it, skip it, or report it. *)
open Backend
open Exec

type decision =
  | Passed
  | Skipped
  | Rejected
  | Compiler_crash
  | Program_crash
  | Different_outputs
  | Property

let show = function
  | Passed -> "passed"
  | Skipped -> "skipped"
  | Rejected -> "rejected"
  | Compiler_crash -> "compiler crash"
  | Program_crash -> "program crash"
  | Different_outputs -> "different outputs"
  | Property -> "property failure"
;;

let decide ~props results =
  Config.props := props;
  (* With a focus, [classify] does not print its report. *)
  Check.focus := Some [];
  let rejected = !Check.rejected
  and timeouts = !Check.timeouts in
  let backend i _ =
    { name = Printf.sprintf "switch/backend%d" i
    ; argv = [ "ocamlc" ]
    ; version = Original
    ; heap = ""
    }
  in
  (* [classify] gives the test case only to [assume], which does not use it. *)
  let test_case : Hegel.test_case = Obj.magic 0 in
  match Check.classify test_case (List.mapi backend results) "" results with
  | () -> Passed
  | exception Check.Not_compiled _ -> Compiler_crash
  | exception Check.Backend_crashed _ -> Program_crash
  | exception Check.Backends_disagree _ -> Different_outputs
  | exception Check.Property_failed _ -> Property
  | exception _ when !Check.rejected > rejected -> Rejected
  | exception _ when !Check.timeouts > timeouts -> Skipped
;;

let prints out = Ran (Exited 0, out, "")
let warns err = Ran (Exited 0, "1", err)
let uncaught_exit = Ran (Exited 2, "", "Fatal error: exception Stdlib.Exit")
let type_error = Compile_error "Error: This expression has type int"
let assembler_error = Compile_error "Error: Assembler error, input left in file a.s"
let linking_error = Compile_error "Error: Error during linking (exit code 1)"
let fatal_error = Compile_error "Fatal error: exception Not_found"
let stopped limit ~is_bug = Over_limit { limit; is_bug }
let compile_over limit ~is_bug = Compile_error (show_exit (stopped limit ~is_bug) ^ "\n")
let run_over limit ~is_bug = Ran (stopped limit ~is_bug, "", "")
let assertion = Ran (Exited 2, "", "Fatal error: exception Assert_failure")

let cases =
  [ "same output", [ prints "1"; prints "1" ], Passed
  ; "other output", [ prints "1"; prints "2" ], Different_outputs
  ; "other text on stderr", [ warns "a"; warns "b" ], Passed
  ; "other exit code", [ prints ""; uncaught_exit ], Different_outputs
  ; "the exception Exit everywhere", [ uncaught_exit; uncaught_exit ], Passed
  ; ( "the exception Exit in the toplevel"
    , List.init 2 (fun _ -> Ran (Exited 2, "", "Exception: Stdlib.Exit."))
    , Passed )
  ; "signal", [ prints "1"; Ran (Signaled 11, "", "") ], Program_crash
  ; ( "the same signal everywhere"
    , List.init 2 (fun _ -> Ran (Signaled 11, "", ""))
    , Program_crash )
  ; "assertion", [ prints "1"; assertion ], Program_crash
  ; "type error", [ type_error; type_error ], Rejected
  ; "one type error", [ prints "1"; type_error ], Different_outputs
  ; "fatal error of one compiler", [ prints "1"; fatal_error ], Different_outputs
  ; "fatal error of all compilers", [ fatal_error; fatal_error ], Compiler_crash
  ; "fatal error and type error", [ fatal_error; type_error ], Compiler_crash
  ; ( "assembler error of all compilers"
    , [ assembler_error; assembler_error ]
    , Compiler_crash )
  ; ( "assembler error and a slow program"
    , [ assembler_error; run_over Time ~is_bug:false ]
    , Different_outputs )
  ; "linking error of all compilers", [ linking_error; linking_error ], Compiler_crash
  ; "slow compiler", [ prints "1"; compile_over Time ~is_bug:false ], Skipped
  ; "compiler without memory", [ prints "1"; compile_over Memory ~is_bug:false ], Skipped
  ; "all compilers slow", List.init 2 (fun _ -> compile_over Time ~is_bug:false), Skipped
  ; "compiler hangs", [ prints "1"; compile_over Time ~is_bug:true ], Different_outputs
  ; "slow program", [ prints "1"; run_over Time ~is_bug:false ], Skipped
  ; "program hangs", [ prints "1"; run_over Time ~is_bug:true ], Different_outputs
  ; ( "slow program and another output"
    , [ prints "1"; run_over Time ~is_bug:false; prints "2" ]
    , Different_outputs )
  ; ( "slow program first, then different outputs"
    , [ run_over Time ~is_bug:false; prints "1"; prints "2" ]
    , Different_outputs )
  ; ( "slow program and a crash"
    , [ prints "1"; run_over Time ~is_bug:false; Ran (Signaled 11, "", "") ]
    , Program_crash )
  ; ( "slow program and a fatal error"
    , [ prints "1"; run_over Time ~is_bug:false; fatal_error ]
    , Different_outputs )
  ; ( "slow compiler and a fatal error"
    , [ compile_over Time ~is_bug:false; fatal_error ]
    , Compiler_crash )
  ]
;;

let props_cases =
  [ "props: type error in one version", [ prints "1"; type_error ], Rejected
  ; "props: fatal error in one version", [ prints "1"; fatal_error ], Different_outputs
  ; "props: slow compiler", [ prints "1"; compile_over Time ~is_bug:false ], Skipped
  ; ( "props: compiler hangs"
    , [ prints "1"; compile_over Time ~is_bug:true ]
    , Different_outputs )
  ; ( "props: compiler without memory, unlike a similar one"
    , [ prints "1"; compile_over Memory ~is_bug:true ]
    , Different_outputs )
  ; ( "props: failed property on a later line"
    , List.init 2 (fun _ -> prints ("1\n" ^ Markers.failure ^ " allocates"))
    , Property )
  ; ( "props: the mark of a failed property inside a line"
    , List.init 2 (fun _ -> prints ("1 " ^ Markers.failure))
    , Passed )
  ; ( "props: failed property"
    , List.init 2 (fun _ -> prints (Markers.failure ^ " allocates"))
    , Property )
  ]
;;

let () =
  let failed = ref false in
  let test ~props (name, results, expected) =
    let actual = decide ~props results in
    if actual <> expected
    then (
      failed := true;
      Printf.printf "%s: expected %s, got %s\n" name (show expected) (show actual))
  in
  List.iter (test ~props:false) cases;
  List.iter (test ~props:true) props_cases;
  if !failed then exit 1
;;
