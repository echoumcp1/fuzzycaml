(* What FuzzyCaml does with the results of a program: keep it, skip it, or report it. *)
open Backend
open Exec

type decision =
  | Passed
  | Skipped
  | Rejected
  | Failed of string (* the first line of the report, after "failure: " *)

let show = function
  | Passed -> "passed"
  | Skipped -> "skipped"
  | Rejected -> "rejected"
  | Failed kind -> kind
;;

let backend i =
  { name = Printf.sprintf "switch/backend%d" i
  ; argv = [ "ocamlc" ]
  ; version = Original
  ; heap = ""
  }
;;

(* [classify] gives the test case only to [assume], which does not use it. *)
let test_case : Hegel.test_case = Obj.magic 0

(* Like [check_source], this uses only the backends that [focus] keeps. *)
let classify ?(script = "") results =
  let backends = List.mapi (fun i _ -> backend i) results in
  let focused = Check.focused backends in
  let results =
    List.combine backends results
    |> List.filter (fun (backend, _) -> List.mem backend focused)
    |> List.map snd
  in
  Check.classify test_case focused "" ~script:(lazy script) results
;;

let kind exn =
  Option.map
    (fun report ->
       let line = List.hd (String.split_on_char '\n' report) in
       match Text.find line "failure: " with
       | Some 0 -> String.sub line 9 (String.length line - 9)
       | _ -> "no prefix: " ^ line)
    (Check.failure_report exn)
;;

let decide ~props results =
  Config.props := props;
  Check.focus := None;
  let rejected = !Check.rejected
  and timeouts = !Check.timeouts in
  match classify results with
  | () -> Passed
  | exception _ when !Check.rejected > rejected -> Rejected
  | exception _ when !Check.timeouts > timeouts -> Skipped
  | exception exn -> Failed (Option.get (kind exn))
;;

let prints out = Ran (Exited 0, out, "")
let warns err = Ran (Exited 0, "1", err)
let uncaught_exit = Ran (Exited 2, "", "Fatal error: exception Stdlib.Exit")
let type_error = Compile_error "Error: This expression has type int"

let assembler_error =
  Compile_error "Error: Assembler error, input left in file /tmp/camlasm1.s"
;;

let linking_error = Compile_error "Error: Error during linking (exit code 1)"
let fatal_error = Compile_error "Fatal error: exception Not_found"
let stopped limit ~is_bug = Over_limit { limit; is_bug }
let compile_over limit ~is_bug = Compile_error (show_exit (stopped limit ~is_bug) ^ "\n")
let run_over limit ~is_bug = Ran (stopped limit ~is_bug, "", "")
let assertion = Ran (Exited 2, "", "Fatal error: exception Assert_failure")
let raises text = Ran (Exited 2, "", text)
let aborts text = Ran (Signaled Sys.sigabrt, "", text)

let fails_assertion place assertion =
  let text =
    Printf.sprintf "[00] file runtime/%s ### Assertion failed: %s\n" place assertion
  in
  Ran (Signaled Sys.sigill, "", "### OCaml runtime: debug mode ###\n" ^ text)
;;

let runtime_assertion =
  fails_assertion "interp.c; line 377" "sp <= Stack_high(domain_state->current_stack)"
;;

let cases =
  [ ( "slow compiler that printed a fatal error"
    , [ prints "1"; Compile_error "timeout\n>> Fatal error: A\n" ]
    , Failed "compiler crash: A" )
  ; ( "program without memory"
    , [ prints "1"; run_over Memory ~is_bug:true ]
    , Failed "hang: out of memory" )
  ; ( "failed property before a signal"
    , [ prints (Markers.failure ^ " x"); Ran (Signaled Sys.sigsegv, "", "") ]
    , Failed "signal: SIGSEGV" )
  ; ( "slow compiler before two outputs"
    , [ compile_over Time ~is_bug:false; prints "1"; prints "2" ]
    , Failed "different outputs" )
  ; "same output", [ prints "1"; prints "1" ], Passed
  ; "other output", [ prints "1"; prints "2" ], Failed "different outputs"
  ; "other text on stderr", [ warns "a"; warns "b" ], Passed
  ; "other exit code", [ prints ""; uncaught_exit ], Failed "different outputs"
  ; "the exception Exit everywhere", [ uncaught_exit; uncaught_exit ], Passed
  ; ( "the exception Exit in the toplevel"
    , List.init 2 (fun _ -> Ran (Exited 2, "", "Exception: Stdlib.Exit."))
    , Passed )
  ; "signal", [ prints "1"; Ran (Signaled Sys.sigsegv, "", "") ], Failed "signal: SIGSEGV"
  ; ( "the same signal everywhere"
    , List.init 2 (fun _ -> Ran (Signaled Sys.sigsegv, "", ""))
    , Failed "signal: SIGSEGV" )
  ; "assertion", [ prints "1"; assertion ], Failed "uncaught exception: Assert_failure"
  ; "type error", [ type_error; type_error ], Rejected
  ; ( "one type error"
    , [ prints "1"; type_error ]
    , Failed "compile error: This expression has type" )
  ; ( "fatal error of one compiler"
    , [ prints "1"; fatal_error ]
    , Failed "compiler crash: exception Not_found" )
  ; ( "fatal error of all compilers"
    , [ fatal_error; fatal_error ]
    , Failed "no backend compiled the program: compiler crash: exception Not_found" )
  ; ( "fatal error and type error"
    , [ fatal_error; type_error ]
    , Failed "no backend compiled the program: compiler crash: exception Not_found" )
  ; ( "assembler error of all compilers"
    , [ assembler_error; assembler_error ]
    , Failed
        "no backend compiled the program: compiler crash: Assembler error, input left in \
         file _" )
  ; ( "assembler error and a slow program"
    , [ assembler_error; run_over Time ~is_bug:false ]
    , Failed "compiler crash: Assembler error, input left in file _" )
  ; ( "compiler killed by a signal"
    , [ prints "1"; Compile_error "signal SIGSEGV\n" ]
    , Failed "compiler crash: signal SIGSEGV" )
  ; ( "assertion of the runtime"
    , [ prints "1"; runtime_assertion ]
    , Failed "assertion failed: interp.c: sp <= Stack_high(domain_state->current_stack)" )
  ; ( "fatal error of the runtime"
    , [ prints "1"; aborts "Fatal error: bad opcode (4f)" ]
    , Failed "fatal error: bad opcode _" )
  ; ( "exception with the text of another one"
    , [ prints "1"; raises {|Fatal error: exception Failure("Assertion failed")|} ]
    , Failed "uncaught exception: Failure" )
  ; ( "exit code 2 without a message"
    , [ prints "1"; raises "" ]
    , Failed "uncaught exception: unknown" )
  ; ( "linking error of all compilers"
    , [ linking_error; linking_error ]
    , Failed "no backend compiled the program: linking error" )
  ; "slow compiler", [ prints "1"; compile_over Time ~is_bug:false ], Skipped
  ; "compiler without memory", [ prints "1"; compile_over Memory ~is_bug:false ], Skipped
  ; "all compilers slow", List.init 2 (fun _ -> compile_over Time ~is_bug:false), Skipped
  ; ( "compiler hangs"
    , [ prints "1"; compile_over Time ~is_bug:true ]
    , Failed "compiler hang" )
  ; "slow program", [ prints "1"; run_over Time ~is_bug:false ], Skipped
  ; "program hangs", [ prints "1"; run_over Time ~is_bug:true ], Failed "hang"
  ; ( "slow program and another output"
    , [ prints "1"; run_over Time ~is_bug:false; prints "2" ]
    , Failed "different outputs" )
  ; ( "slow program first, then different outputs"
    , [ run_over Time ~is_bug:false; prints "1"; prints "2" ]
    , Failed "different outputs" )
  ; ( "slow program and a crash"
    , [ prints "1"; run_over Time ~is_bug:false; Ran (Signaled Sys.sigsegv, "", "") ]
    , Failed "signal: SIGSEGV" )
  ; ( "slow program and a fatal error"
    , [ prints "1"; run_over Time ~is_bug:false; fatal_error ]
    , Failed "compiler crash: exception Not_found" )
  ; ( "slow compiler and a fatal error"
    , [ compile_over Time ~is_bug:false; fatal_error ]
    , Failed "no backend compiled the program: compiler crash: exception Not_found" )
  ]
;;

let props_cases =
  [ "props: type error in one version", [ prints "1"; type_error ], Rejected
  ; ( "props: fatal error in one version"
    , [ prints "1"; fatal_error ]
    , Failed "compiler crash: exception Not_found" )
  ; "props: slow compiler", [ prints "1"; compile_over Time ~is_bug:false ], Skipped
  ; ( "props: compiler hangs"
    , [ prints "1"; compile_over Time ~is_bug:true ]
    , Failed "compiler hang" )
  ; ( "props: compiler without memory, unlike a similar one"
    , [ prints "1"; compile_over Memory ~is_bug:true ]
    , Failed "compiler hang: out of memory" )
  ; ( "props: failed property on a later line"
    , List.init 2 (fun _ -> prints ("1\n" ^ Markers.failure ^ " allocates"))
    , Failed "property failure" )
  ; ( "props: the mark of a failed property inside a line"
    , List.init 2 (fun _ -> prints ("1 " ^ Markers.failure))
    , Passed )
  ; ( "props: failed property"
    , List.init 2 (fun _ -> prints (Markers.failure ^ " allocates"))
    , Failed "property failure" )
  ]
;;

let fatal message =
  Compile_error (">> Fatal error: " ^ message ^ "\nFatal error: exception")
;;

(* Results that show the same bug in two programs, so they must have the same kind. *)
let same_bug =
  [ ( "module of an exception"
    , raises "Fatal error: exception Effect.Unhandled"
    , raises "Exception: Stdlib.Effect.Unhandled(E2(1))" )
  ; ( "name in parentheses"
    , fatal "Ssa.check (camlProg__entry): x"
    , fatal "Ssa.check (camlProg_4__entry): x" )
  ; ( "long exception in the toplevel"
    , raises {|Fatal error: exception Failure("long")|}
    , raises "Exception:\nFailure\n \"long\".\n" )
  ; ( "variable in a fatal error"
    , fatal "code ID camlProg__f_12_34_code not bound"
    , fatal "code ID camlM1__g_5_6_code not bound" )
  ; ( "number in a fatal error"
    , fatal "exit(561) outside catch"
    , fatal "exit(7) outside catch" )
  ; "term in a fatal error", fatal "Bad switch: (let x 1)", fatal "Bad switch: (seq 2)"
  ; ( "printed values in a fatal error"
    , fatal "Unexpected vector machtype: anon:X/40 anon:X/43"
    , fatal "Unexpected vector machtype: anon:X/40" )
  ; ( "line of an assertion of the runtime"
    , runtime_assertion
    , fails_assertion "interp.c; line 380" "sp <= Stack_high(domain_state->current_stack)"
    )
  ; ( "opcode in a fatal error of the runtime"
    , aborts "Fatal error: bad opcode (4f)"
    , aborts "Fatal error: bad opcode (a1)" )
  ; ( "stack overflow in the toplevel"
    , raises "Fatal error: exception Stack_overflow"
    , raises "Stack overflow during evaluation (looping recursion?)." )
  ; ( "file of the assembler"
    , assembler_error
    , Compile_error "Error: Assembler error, input left in file /tmp/camlasmabc.s" )
  ; ( "types in a type error"
    , type_error
    , Compile_error "Error: This expression has type float option" )
  ; ( "place of an assertion"
    , raises {|Fatal error: exception Assert_failure("prog.ml", 12, 3)|}
    , raises
        {|Fatal error: exception File "m1.ml", line 2, characters 3-9: Assertion failed|}
    )
  ; ( "exception in the toplevel"
    , raises {|Fatal error: exception Failure("hd")|}
    , raises {|Exception: Failure "tl".|} )
  ; ( "exception of the program"
    , raises "Fatal error: exception Prog.X12(3)"
    , raises "Exception: M1.X7 5." )
  ]
;;

(* Each of these is another bug. *)
let different_bugs =
  [ "segfault", Ran (Signaled Sys.sigsegv, "", "")
  ; "abort", Ran (Signaled Sys.sigabrt, "", "")
  ; "assertion of the runtime", runtime_assertion
  ; ( "other assertion of the runtime"
    , fails_assertion "shared_heap.c; line 738" "wosize > 0" )
  ; ( "other assertion in the same file of the runtime"
    , fails_assertion "interp.c; line 400" "sp == domain_state->current_stack->sp" )
  ; "fatal error of the runtime", aborts "Fatal error: allocation failure during minor GC"
  ; "other fatal error of the runtime", aborts "Fatal error: out of memory"
  ; "assertion in the program", assertion
  ; "other exception in the program", raises "Fatal error: exception Not_found"
  ; "failed property", prints (Markers.failure ^ " allocates")
  ; "fatal error", fatal "Variable x12 not bound in environment"
  ; "other fatal error", fatal "Variable x12 not expected to be free"
  ; ( "fatal error about a function"
    , fatal "Ssa.check (camlProg_4__entry): block B260: handler B187 of a call" )
  ; ( "other fatal error about a function"
    , fatal "Ssa.check (camlProg__entry): block B12: Terminator dbg mismatch" )
  ; "compiler killed by a signal", Compile_error "signal SIGSEGV\n"
  ; ( "assertion in the compiler"
    , Compile_error
        {|Fatal error: exception File "a.ml", line 12, characters 1-2: Assertion failed|}
    )
  ; ( "other assertion in the compiler"
    , Compile_error
        {|Fatal error: exception File "a.ml", line 90, characters 1-2: Assertion failed|}
    )
  ; "compiler hang", compile_over Time ~is_bug:true
  ; "linking error", linking_error
  ; "type error", type_error
  ; "other compile error", Compile_error "Error: Unbound value x12"
  ; "hang", run_over Time ~is_bug:true
  ; "other output", prints "2"
  ]
;;

(* Large numbers show the first failure and small ones the other, so shrinking meets the
   other failure, which is smaller. Returns the kind that Hegel reports and the smallest
   number that showed it. *)
let shrink first other =
  Config.props := false;
  Check.focus := None;
  let smallest = ref None in
  let test tc =
    let size =
      Hegel.draw tc (Hegel.Generators.integers ~min_value:0 ~max_value:1000 ())
    in
    if size > 500
    then (
      try classify first with
      | exn ->
        if Option.is_some (kind exn)
        then smallest := Some (Option.fold ~none:size ~some:(Int.min size) !smallest);
        raise exn)
    else if Option.is_some !smallest && size > 10
    then classify other
  in
  let settings =
    { (Hegel.Settings.create ~test_cases:200 ~seed:1 ()) with
      database = Disabled
    ; print_blob = false
    }
  in
  match Hegel.run_hegel_test ~settings test with
  | () -> None, !smallest
  | exception exn -> kind exn, !smallest
;;

let failed = ref false

let check name ~expected actual =
  if actual <> expected
  then (
    failed := true;
    Printf.printf "%s: expected %s, got %s\n" name expected actual)
;;

let with_passing result = [ prints "1"; result ]
let kind_of results = show (decide ~props:false results)

let check_shrinking (first_name, first) (other_name, other) =
  let show kind smallest =
    Printf.sprintf
      "%s with size %s"
      (Option.value kind ~default:"no failure")
      (Option.fold smallest ~none:"?" ~some:string_of_int)
  in
  let kind, smallest = shrink first other in
  check
    (Printf.sprintf "shrinking %s next to %s" first_name other_name)
    ~expected:(show (Some (kind_of first)) (Some 501))
    (show kind smallest)
;;

(* Only a similar backend that finished quickly shows that a timeout is a hang, so shrinking
   must keep it. *)
let check_hang kind results_of =
  let backend name compiler =
    { name; argv = [ compiler ]; version = Original; heap = "" }
  in
  let backends =
    [ backend "a" "ocamlc"; backend "b" "ocamlopt"; backend "c" "ocamlopt" ]
  in
  Check.focus := None;
  (match Check.classify test_case backends "" ~script:(lazy "") (results_of backends) with
   | () -> ()
   | exception _ -> ());
  match !Check.focus with
  | Some { kind = found; backends = None } when found = kind -> ()
  | _ -> check ("backends for a " ^ kind) ~expected:"all" "some"
;;

let check_hangs () =
  check_hang "hang" (fun backends ->
    classify_runs backends [ Exited 0, 0.1; Exited 0, 0.1; over Time, 30. ]
    |> List.map (fun exit -> Ran (exit, "", "")));
  check_hang "compiler hang" (fun backends ->
    classify_compiles backends [ Exited 0, 0.1; Exited 0, 0.1; over Time, 130. ]
    |> List.map (function
      | Exited _ -> prints "1"
      | status -> Compile_error (show_exit status ^ "\n")))
;;

(* The backends that are kept after the first failure must show its kind again. *)
let check_kept_backends () =
  let results =
    Array.of_list
      (List.map snd different_bugs
       @ List.concat_map (fun (_, results, _) -> results) cases)
  in
  let settings =
    { (Hegel.Settings.create ~test_cases:2000 ~seed:1 ()) with
      database = Disabled
    ; print_blob = false
    }
  in
  Hegel.run_hegel_test ~settings (fun tc ->
    let draw low high =
      Hegel.draw tc (Hegel.Generators.integers ~min_value:low ~max_value:high ())
    in
    let list =
      List.init (draw 2 5) (fun _ -> results.(draw 0 (Array.length results - 1)))
    in
    match decide ~props:false list with
    | Failed first ->
      (match classify list with
       | () -> failwith ("passed with the kept backends: " ^ first)
       | exception exn -> assert (kind exn = Some first))
    | Passed | Skipped | Rejected -> ())
;;

(* The first failure of each other kind is saved, and the kind of the first failure never. *)
let check_other_kinds () =
  Files.with_temp_dir "" (fun dir ->
    Check.save_dir := Some dir;
    Fun.protect
      ~finally:(fun () -> Check.save_dir := None)
      (fun () ->
         Config.props := false;
         Check.focus := None;
         Hashtbl.reset Check.other_kinds;
         let fails script result =
           match classify ~script (with_passing result) with
           | () -> failwith (script ^ " passed")
           | exception _ -> ()
         in
         fails "reported" (Ran (Signaled Sys.sigsegv, "", ""));
         fails "first output" (prints "2");
         fails "second output" (prints "3");
         fails "reported again" (Ran (Signaled Sys.sigsegv, "", ""));
         fails "crash" (fatal "New equation");
         let saved =
           Sys.readdir dir
           |> Array.to_list
           |> List.sort String.compare
           |> List.map (fun name ->
             In_channel.with_open_bin (Filename.concat dir name) In_channel.input_all)
         in
         check
           "saved failures of other kinds"
           ~expected:"first output, crash"
           (String.concat ", " saved)))
;;

let run () =
  let test ~props (name, results, expected) =
    check name ~expected:(show expected) (show (decide ~props results))
  in
  List.iter (test ~props:false) cases;
  List.iter (test ~props:true) props_cases;
  List.iter
    (fun (name, a, b) ->
       check name ~expected:(kind_of (with_passing a)) (kind_of (with_passing b)))
    same_bug;
  check_hangs ();
  check_kept_backends ();
  check_other_kinds ();
  let slow = run_over Time ~is_bug:false in
  let bugs =
    [ "crash of all compilers", [ fatal_error; fatal_error ]
    ; "fatal error before a slow program", [ fatal "New equation"; slow ]
    ; "fatal error after a slow program", [ slow; fatal "Old equation" ]
    ]
    @ List.map (fun (name, result) -> name, with_passing result) different_bugs
  in
  List.iter
    (fun first ->
       List.iter (fun other -> if first != other then check_shrinking first other) bugs)
    bugs
;;

let () =
  (* [classify] and Hegel print each failure to stderr. An exception of the test itself is
     printed after stderr is restored. *)
  let original = Unix.dup Unix.stderr in
  Unix.dup2 (Unix.openfile "/dev/null" [ O_WRONLY ] 0) Unix.stderr;
  let restore () =
    flush stderr;
    Unix.dup2 original Unix.stderr
  in
  Fun.protect ~finally:restore run;
  if !failed then exit 1
;;
