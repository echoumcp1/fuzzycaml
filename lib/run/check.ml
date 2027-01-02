open Hegel
open Backend
open Exec
open Toggles

let cases = ref 0
let compiled = ref 0
let timeouts = ref 0
let rejected = ref 0

let atomic_shim =
  {|module Atomic = struct
  include Atomic
  let[@inline never] exchange a v = let old = get a in set a v; old
  let[@inline never] compare_and_set a o n = if get a == o then (set a n; true) else false
  let[@inline never] fetch_and_add a n = let old = get a in set a (old + n); old
  let[@inline never] incr a = set a (get a + 1)
  let[@inline never] decr a = set a (get a - 1)
end
|}
;;

(* Trunk -linscan ignores the interference that keeps the results of native
   Atomic exchange, compare-and-set and fetch-and-add out of their arguments'
   registers, so on trunk switches, which are named after their commit,
   [atomic_shim] replaces them with ordinary functions. Released versions call
   C for these. *)
let on_trunk name =
  let switch = List.hd (String.split_on_char '/' name) in
  match String.split_on_char '-' switch with
  | [ "fz"; "ocaml"; sha ] | [ "fz"; "ocaml"; sha; "flambda" ] ->
    String.length sha = 10
    && String.for_all
         (function
           | '0' .. '9' | 'a' .. 'f' -> true
           | _ -> false)
         sha
  | _ -> false
;;

(* Programs only raise Exit, so any other uncaught exception is a crash. *)
let crashed_running = function
  | Ran (Signaled _, _, _) -> true
  | Ran (Exited 2, _, err) ->
    (* The debug runtime prints a banner first. *)
    not
      (Text.contains err "Fatal error: exception Stdlib.Exit"
       || Text.contains err "Exception: Stdlib.Exit.")
  | _ -> false
;;

(* The title has the kind of the failure and the details in which two bugs differ. *)
type description =
  { title : string
  ; mutable report : string (* set when the exception is raised *)
  }

(* One for each kind of failure. *)
exception No_backend_compiled of description
exception Assertion_failed of description
exception Fatal_error of description
exception Signal of description
exception Uncaught_exception of description
exception Property_failure of description
exception Compiler_crash of description
exception Compiler_hang of description
exception Linking_error of description
exception Compile_failed of description
exception Hang of description
exception Different_outputs of description

let titled title = { title; report = "" }

let description = function
  | No_backend_compiled d
  | Assertion_failed d
  | Fatal_error d
  | Signal d
  | Uncaught_exception d
  | Property_failure d
  | Compiler_crash d
  | Compiler_hang d
  | Linking_error d
  | Compile_failed d
  | Hang d
  | Different_outputs d -> Some d
  | _ -> None
;;

let failure_report exn = Option.map (fun { report; _ } -> report) (description exn)

(* Where --save writes programs and scripts. *)
let save_dir : string option ref = ref None
let debug_suffix = " (debug runtime)"

let script_path () =
  Option.map
    (fun dir -> Filename.concat dir [%string "failure%{Unix.getpid ()#Int}.sh"])
    !save_dir
;;

(* Programs can print any byte, but Hegel accepts only valid UTF-8. *)
let () =
  let script_line () =
    match script_path () with
    | Some path -> "repeat it with: bash " ^ Filename.quote path
    | None -> "use --save DIR to get a script that repeats it"
  in
  Printexc.register_printer (fun exn ->
    Option.map
      (fun report -> [%string "%{Text.escape_invalid_utf_8 report}\n%{script_line ()}"])
      (failure_report exn))
;;

(* A failure is replayed from here, so the EMI version and the script, which
   only a run computes, are kept. *)
type failure =
  { exn : exn
  ; backtrace : Printexc.raw_backtrace
  ; emi : string
  ; script : string Lazy.t
  }

let outcomes : (string, failure option) Hashtbl.t = Hashtbl.create 1024

let write_script path script =
  try Files.write_file path (Lazy.force script) with
  | Sys_error reason -> prerr_endline ("could not write the script: " ^ reason)
;;

(* Called once for the failure that Hegel reports, so that shrinking does not
   write a script for each attempt. *)
let save_script exn =
  let is_reported = Option.fold ~none:false ~some:(fun failure -> failure.exn == exn) in
  match script_path (), Seq.find is_reported (Hashtbl.to_seq_values outcomes) with
  | Some path, Some (Some { script; _ }) -> write_script path script
  | _ -> ()
;;

let note_emi tc emi = note tc ("(* emi *)\n" ^ Markers.clean (Prelude.prune emi))

let over_limit ~is_bug limit msg =
  String.starts_with ~prefix:(show_exit (Over_limit { limit; is_bug }) ^ "\n") msg
;;

(* The compiler was stopped at a limit, but this is not a bug. *)
let too_slow msg =
  List.exists (fun limit -> over_limit ~is_bug:false limit msg) [ Time; Memory ]
;;

(* A backend without the flags and the heap drawn for the program. *)
let identity b =
  let name = List.hd (String.split_on_char ' ' b.name) in
  name, b.version, String.ends_with ~suffix:debug_suffix b.name
;;

(* A backend that was stopped at a limit gives no result to compare, unless this is a bug. *)
let finished = function
  | Ran (Over_limit { is_bug; _ }, _, _) -> is_bug
  | Compile_error msg -> not (too_slow msg)
  | Ran _ -> true
;;

(* Whether [result] differs from the first backend that finished. *)
let differs results =
  let reference = Option.map observable (List.find_opt finished results) in
  fun result -> finished result && Some (observable result) <> reference
;;

let compile_error fn = function
  | Compile_error msg -> fn msg
  | Ran _ -> false
;;

let printed_failure = function
  | Ran (_, out, _) ->
    String.starts_with ~prefix:Markers.failure out
    || Text.contains out ("\n" ^ Markers.failure)
  | Compile_error _ -> false
;;

(* The text that follows the first [prefix] in [text], up to the end of its line. The toplevel
   can break the line right after "Exception:". *)
let line_after prefix text =
  Option.map
    (fun i ->
       let start = i + String.length prefix in
       let rest = String.sub text start (String.length text - start) in
       List.hd (String.split_on_char '\n' (String.trim rest)))
    (Text.find text prefix)
;;

let has_digit = String.exists (fun c -> c >= '0' && c <= '9')

(* The first words of an error message. What changes while the program gets smaller is
   replaced by [_]: names of variables, which contain digits, numbers, paths, and terms in
   parentheses. A term of several words ends the text. *)
let normalized ~words line =
  let rec go words = function
    | word :: rest when words > 0 ->
      let is_term = word.[0] = '(' in
      if is_term && not (String.contains word ')')
      then [ "_" ]
      else if is_term || has_digit word || String.contains word '/'
      then "_" :: go (words - 1) rest
      else word :: go (words - 1) rest
    | _ -> []
  in
  (* The number of printed values can change too. *)
  let add word = function
    | "_" :: _ as text when word = "_" -> text
    | text -> word :: text
  in
  Text.split_nonempty ' ' line
  |> go words
  |> Fun.flip (List.fold_right add) []
  |> String.concat " "
;;

let error_message ~words prefix msg =
  match line_after prefix msg with
  (* A failed assertion. The line is in the compiler, so it does not change. *)
  | Some line when String.starts_with ~prefix:"exception File " line -> line
  | line -> normalized ~words (Option.value line ~default:"")
;;

(* The name without the module and the arguments. If the program links [Printexc], some
   exceptions are printed as a text, and shrinking can remove that. *)
let exception_name err =
  let printed =
    [ "Assertion failed", "Assert_failure"
    ; "Pattern matching failed", "Match_failure"
    ; "Undefined recursive module", "Undefined_recursive_module"
    ; "Stack overflow", "Stack_overflow"
    ; "Out of memory", "Out_of_memory"
    ]
  in
  let name line =
    match List.find_opt (fun (suffix, _) -> String.ends_with ~suffix line) printed with
    | Some (_, name) -> name
    | None ->
      String.map (fun c -> if c = '(' then ' ' else c) line
      |> String.split_on_char ' '
      |> List.hd
      |> Text.split_nonempty '.'
      |> List.fold_left (fun _ part -> part) ""
      |> normalized ~words:1
  in
  match
    List.find_map
      (fun prefix -> line_after prefix err)
      [ "Fatal error: exception "; "Exception:" ]
  with
  | Some line -> name line
  | None ->
    (* The toplevel prints these without the name. *)
    List.find_opt
      (fun (text, _) -> Text.contains err (text ^ " during evaluation"))
      printed
    |> Option.fold ~none:"unknown" ~some:snd
;;

(* Why the runtime stopped the program, if it printed that. *)
let runtime_failure err =
  match line_after "### Assertion failed: " err, line_after "Fatal error: " err with
  | Some assertion, _ ->
    (* The number of the line is left out, because it differs between compilers. *)
    let file =
      Option.fold (line_after "] file " err) ~none:"" ~some:(fun place ->
        Filename.basename (List.hd (String.split_on_char ';' place)))
    in
    Some (Assertion_failed (titled [%string "assertion failed: %{file}: %{assertion}"]))
  | None, Some message when not (String.starts_with ~prefix:"exception " message) ->
    Some (Fatal_error (titled ("fatal error: " ^ normalized ~words:8 message)))
  | _ -> None
;;

(* The error or the signal that stopped the compiler itself. *)
let compiler_crash msg =
  let detail =
    if Text.contains msg "Fatal error"
    then Some (error_message ~words:8 "Fatal error: " msg)
    else if Text.contains msg "Assembler error"
    then Some (error_message ~words:8 "Error: " msg)
    else if String.starts_with ~prefix:"signal " msg
    then Some (List.hd (String.split_on_char '\n' msg))
    else None
  in
  Option.map (fun detail -> Compiler_crash (titled ("compiler crash: " ^ detail))) detail
;;

(* How the compiler itself failed. [None] if it only rejected the program or was too slow. *)
let compiler_failure msg =
  let over_limit limit = over_limit ~is_bug:true limit msg in
  match compiler_crash msg with
  | Some crash -> Some crash
  | None ->
    if over_limit Time
    then Some (Compiler_hang (titled "compiler hang"))
    else if over_limit Memory
    then Some (Compiler_hang (titled "compiler hang: out of memory"))
    else if Text.contains msg "linking"
    then Some (Linking_error (titled "linking error"))
    else None
;;

let crash status err =
  match runtime_failure err, status with
  | Some failure, _ -> failure
  | None, Signaled signal -> Signal (titled ("signal: " ^ Sys.signal_to_string signal))
  | None, _ -> Uncaught_exception (titled ("uncaught exception: " ^ exception_name err))
;;

(* The failure that one result shows. *)
let result_failure = function
  | Ran (status, _, err) as result when crashed_running result -> Some (crash status err)
  | result when printed_failure result ->
    Some (Property_failure (titled "property failure"))
  | Ran (Over_limit { limit = Time; is_bug = true }, _, _) -> Some (Hang (titled "hang"))
  | Ran (Over_limit { limit = Memory; is_bug = true }, _, _) ->
    Some (Hang (titled "hang: out of memory"))
  | Ran _ -> None
  | Compile_error msg ->
    (match compiler_failure msg with
     (* A slow compiler can have printed its fatal error before it was stopped. *)
     | None when too_slow msg -> None
     | None ->
       (* Types follow the first words, and they can change. *)
       let message = error_message ~words:4 "Error: " msg in
       Some (Compile_failed (titled ("compile error: " ^ message)))
     | failure -> failure)
;;

let all_compile_errors = List.for_all (compile_error (Fun.const true))

type found_failure =
  { exn : exn
  ; title : string
  ; shown_by : Exec.result -> bool
  }

(* The failure that the results of a program show. Its kind is worked out only here. *)
let find_failure results =
  let title_of exn =
    Option.fold ~none:"" ~some:(fun (d : description) -> d.title) (description exn)
  in
  let of_first tests =
    List.find_map (fun test -> List.find_opt test results) tests
    |> Fun.flip Option.bind result_failure
    |> Option.map (fun exn ->
      let title = title_of exn in
      let shown_by result = Option.map title_of (result_failure result) = Some title in
      { exn; title; shown_by })
  in
  let differs = differs results in
  if all_compile_errors results
  then
    of_first [ compile_error (fun msg -> Option.is_some (compiler_failure msg)) ]
    |> Option.map (fun failure ->
      let title = "no backend compiled the program: " ^ failure.title in
      { failure with exn = No_backend_compiled (titled title); title })
  else (
    (* These are failures even if all backends agree or another backend timed out. *)
    match
      of_first
        [ crashed_running
        ; printed_failure
        ; compile_error (fun msg -> Option.is_some (compiler_crash msg))
        ]
    with
    | Some failure -> Some failure
    (* Backends that finished must agree even if another one did not. *)
    | None when List.exists differs results ->
      (match of_first [ (fun result -> Option.is_some (result_failure result)) ] with
       | Some failure -> Some failure
       | None ->
         let title = "different outputs" in
         Some { exn = Different_outputs (titled title); title; shown_by = differs })
    | None -> None)
;;

type focus =
  { kind : string
  ; backends : (string * version * bool) list option (* [None] means all *)
  }

(* After the first failure, other kinds of failures are skipped. Otherwise Hegel goes on with
   the smallest failure, which can be another bug. *)
let focus = ref None

(* The backends that are still run after the first failure. *)
let focused backends =
  match !focus with
  | Some { backends = Some kept; _ } ->
    List.filter (fun b -> List.mem (identity b) kept) backends
  | _ -> backends
;;

(* To make shrinking faster, only two backends are run: the first that finished, and the first
   that failed or, if those are the same, the first with another result. *)
let kept_backends backends results { exn; shown_by; _ } =
  let other =
    if Option.fold ~none:false ~some:shown_by (List.find_opt finished results)
    then differs results
    else shown_by
  in
  let kept =
    List.filter_map (fun keep -> List.find_index keep results) [ finished; other ]
  in
  match exn with
  (* Only the results of similar backends show these. *)
  | Compiler_hang _ | Hang _ -> None
  (* Without a backend that compiled the program, this would be another kind. *)
  | _ when all_compile_errors (List.map (List.nth results) kept) -> None
  | _ -> Some (List.map (fun i -> identity (List.nth backends i)) kept)
;;

(* The titles of the failures that were skipped because they are of another kind. *)
let other_kinds : (string, unit) Hashtbl.t = Hashtbl.create 8

(* A failure of another kind can be a new bug, so the first program of each kind is saved. The
   name does not start with "failure", because other tools take such a script for the reported
   failure. *)
let save_other_kind title script =
  if not (Hashtbl.mem other_kinds title)
  then (
    Hashtbl.add other_kinds title ();
    let count = Hashtbl.length other_kinds in
    let found = [%string "found while shrinking, but not shrunk: %{title}"] in
    match !save_dir with
    | None -> prerr_endline (found ^ " (use --save DIR to get a script that repeats it)")
    | Some dir ->
      let path =
        Filename.concat dir [%string "other-failure%{Unix.getpid ()#Int}-%{count#Int}.sh"]
      in
      write_script path script;
      prerr_endline [%string "%{found}\nrepeat it with: bash %{Filename.quote path}"])
;;

let fail tc backends ~script results failure =
  (* Other tools find failures by this prefix, which is the same for all kinds. *)
  let report = [%string "failure: %{failure.title}\n%{report backends results}"] in
  Option.iter (fun d -> d.report <- report) (description failure.exn);
  (match !focus with
   | Some { kind; _ } when kind <> failure.title ->
     save_other_kind failure.title script;
     assume tc false
   | Some _ -> ()
   | None ->
     prerr_endline report;
     focus
     := Some { kind = failure.title; backends = kept_backends backends results failure });
  raise failure.exn
;;

let name_suffix = function
  | Original -> ""
  | Erased -> " (erased)"
  | Variant -> " (variant)"
  | Emi -> " (emi)"
;;

let compiling version b = { b with name = b.name ^ name_suffix version; version }

(* The versions of a generated program that its source does not hold. The
   erased version is generated separately and the EMI version after a coverage
   run, and both lose the zero_alloc tests the checker rejects. The coverage run
   uses [profiler], the toggles backend without its drawn flags, so that a
   miscompiled profile is not blamed on the EMI version. *)
type versions =
  { mutable erased : string
  ; mutable emi : string
  ; mutable script : string Lazy.t
  ; profiler : backend option
  }

(* In props mode, backends other than the toggles one are upstream compilers,
   which check only the erased version, without the modules they lack. *)
let upstream b = !Config.props && not (toggles b)

(* The debug runtime asserts its invariants as it runs. With this heap it
   collects every 257 words, keeps the major GC as eager as it can be, and
   verifies the whole heap after each major cycle. *)
let on_debug_runtime b =
  { b with
    name = b.name ^ debug_suffix
  ; argv = (if debug_runtime b then b.argv else b.argv @ [ "-runtime-variant"; "d" ])
  ; heap = "s=257,o=1,V=1"
  }
;;

(* Half the runs collect far more often: every 257 words of allocation in the
   minor heap, or with the major GC working as eagerly as it can. The toplevel
   is left out, since its compiler runs under the same settings. *)
let with_heaps tc backends =
  let heaps = [ "s=257"; "s=4k"; "s=257,o=1"; "o=1" ] in
  List.map
    (fun b ->
       if is_toplevel b || b.heap <> "" || not (Draw.bool tc)
       then b
       else { b with heap = Draw.pick tc heaps })
    backends
;;

(* Each program uses the first backend, the reference, and some of the others. Fewer
   builds leave time for more programs. *)
let pick_backends tc = function
  | reference :: (_ :: _ as others) ->
    let always = Draw.pick tc others in
    reference :: List.filter (fun b -> b == always || Draw.bool ~p:0.4 tc) others
  | backends -> backends
;;

let generate ~ox ~effect_syntax backends tc =
  Draw.naming_choices tc
  @@ fun () ->
  let upstreams, backends = List.partition upstream backends in
  let versions =
    { erased = ""; emi = ""; script = lazy ""; profiler = List.nth_opt backends 0 }
  in
  let backends = if !Config.props then backends else pick_backends tc backends in
  let backends =
    if List.exists toggles backends then with_toggles ~ox tc backends else backends
  in
  let source = Program.program ~ox ~effect_syntax tc in
  let debug_copies = List.map on_debug_runtime (List.filter toggles backends) in
  let backends =
    if !Config.props
    then (
      versions.erased <- Prelude.prune (Program.erased ~ox ~effect_syntax tc);
      let erasing b =
        compiling
          Erased
          { b with
            argv = b.argv @ [ "-extension-universe"; "no_extensions"; "-Oclassic" ]
          }
      in
      let upstreams =
        if Prelude.needs_ox_modules versions.erased then [] else upstreams
      in
      backends
      @ debug_copies
      @ List.map erasing backends
      @ List.map (compiling Erased) upstreams
      @ (if Markers.has Markers.wrapper_code source
         then List.map (compiling Variant) backends
         else [])
      @
      if Markers.has Markers.emi_region source
      then List.map (compiling Emi) backends
      else [])
    else backends @ debug_copies
  in
  with_heaps tc backends, source, versions
;;

(* The variant is compiled as one module, so that the split program is compared
   with the whole one. *)
let whole = Text.remove_all Program.module_boundary

let version_source versions b source =
  match b.version with
  | Original -> if !Config.props then Markers.without_wrappers source else source
  | Variant -> whole source
  | Erased -> versions.erased
  | Emi -> versions.emi
;;

let checkable ~ox source b =
  let has_unboxed_values = Text.contains source "#(" || Text.contains source "#{" in
  if ox && has_unboxed_values && not (accepts (compiler b) unboxed_returns)
  then without_flag unboxed_returns.flag b
  else b
;;

let source_for versions b source =
  let source = Prelude.prune (version_source versions b source) in
  let source = if upstream b then Prelude.for_upstream source else source in
  if on_trunk b.name && List.mem "-linscan" b.argv && Text.contains source "Atomic."
  then atomic_shim ^ source
  else source
;;

(* The regions the original evaluates. When the coverage run does not finish,
   nothing is pruned. *)
let emi_hits ~ox versions source =
  match versions.profiler with
  | Some profiler ->
    (match
       run_all
         [ checkable ~ox source profiler ]
         (Prelude.prune (Emi.covered (Markers.without_wrappers source)))
     with
     | [ Ran (Exited (0 | 2), _, err) ] -> Emi.hits err
     | _ -> None)
  | None -> None
;;

(* Compiles and runs every backend's version, and again without the zero_alloc
   test whose function the checker rejects, if any. *)
let rec compile_and_run tc backends versions ~emi_hits source =
  if List.exists (fun b -> b.version = Emi) backends
  then (
    let original = Markers.without_wrappers source in
    versions.emi
    <- Option.fold ~none:original ~some:(fun hits -> Emi.pruned hits original) emi_hits;
    note_emi tc versions.emi);
  let results = run_all ~source_for:(source_for versions) backends source in
  let rejected =
    List.find_map
      (function
        | Compile_error msg -> Zero_alloc.rejected msg
        | Ran _ -> None)
      results
  in
  match rejected with
  | Some fn when Text.contains source (Markers.marker Markers.zero_alloc_test.opening fn)
    ->
    versions.erased <- Zero_alloc.drop fn versions.erased;
    compile_and_run tc backends versions ~emi_hits (Zero_alloc.drop fn source)
  | _ -> source, results
;;

(* Writes the program to the folder of --save, headed by why it was saved and the
   backends it was compiled with. *)
let save backends source kind count why =
  Option.iter
    (fun dir ->
       Files.with_output
         (Filename.concat dir [%string "%{kind}%{Unix.getpid ()#Int}-%{count#Int}.ml"])
         (fun oc ->
            output_string oc [%string "(* %{kind} %{why} *)\n"];
            List.iter
              (fun b ->
                 output_string
                   oc
                   [%string "(* backend %{b.name}: %{String.concat \" \" b.argv} *)\n"])
              backends;
            output_string oc source))
    !save_dir
;;

(* Skips the program, or raises the failure its results show. *)
let classify tc backends source ~script results =
  let save_report kind count =
    save
      backends
      source
      kind
      count
      (String.map (fun c -> if c = '*' then '#' else c) (report backends results))
  in
  (* A program a compiler rejects without crashing is a generator bug. It is
     saved and skipped, so a run goes on. *)
  let reject () =
    incr rejected;
    save_report "rejected" !rejected;
    assume tc false
  in
  (* A program that runs out of time in the compiler or when it runs, when no other
     backend was quick, is usually a big program on a loaded machine. It can also be
     a compiler blowup or an endless loop, so the program is saved. *)
  let skip_timeout () =
    incr timeouts;
    save_report "slow" !timeouts;
    assume tc false
  in
  let failure = find_failure results in
  let all_compile_errors = all_compile_errors results in
  if all_compile_errors && Option.is_none failure
  then
    if List.for_all (compile_error too_slow) results then skip_timeout () else reject ();
  (* In props mode, when one version compiles and another does not, the
     generator rewrote that version wrongly, unless the compiler crashed or ran
     out of time. *)
  if
    !Config.props
    && (not all_compile_errors)
    && List.exists
         (compile_error (fun msg ->
            Option.is_none (compiler_failure msg) && not (too_slow msg)))
         results
  then reject ();
  match failure with
  | Some failure -> fail tc backends ~script results failure
  | None -> if not (List.for_all finished results) then skip_timeout ()
;;

(* The script shows the failing backend and, unless its compiler failed, one
   that ran the program without the failure. *)
let failure_script versions backends source results =
  let { title; shown_by = failed; _ } = Option.get (find_failure results) in
  let shows_expected = function
    | Ran (Exited _, _, _) as result ->
      not (failed result || Option.is_some (result_failure result))
    | _ -> false
  in
  let expected =
    match List.find failed results with
    | Compile_error _ -> None
    | Ran _ -> List.find_index shows_expected results
  in
  let section index =
    let b = List.nth backends index in
    script_section index b (source_for versions b source) (List.nth results index)
  in
  List.filter_map (Option.map section) [ expected; List.find_index failed results ]
  |> List.cons (script_start title)
  |> String.concat ""
;;

let check_source ~ox tc backends source versions =
  let backends = focused backends in
  incr compiled;
  let backends = List.map (checkable ~ox source) backends in
  let emi_hits =
    if List.exists (fun b -> b.version = Emi) backends
    then emi_hits ~ox versions source
    else None
  in
  let source, results = compile_and_run tc backends versions ~emi_hits source in
  versions.script <- lazy (failure_script versions backends source results);
  classify tc backends source ~script:versions.script results
;;

let check ~ox ~effect_syntax backends tc =
  let backends, source, versions = generate ~ox ~effect_syntax backends tc in
  incr cases;
  if !Config.props
  then (
    note tc (Markers.clean (Prelude.prune (Markers.without_wrappers source)));
    note tc ("(* erased *)\n" ^ versions.erased);
    if Markers.has Markers.wrapper_code source
    then note tc ("(* variant *)\n" ^ Markers.clean (Prelude.prune (whole source))))
  else note tc (Prelude.prune source);
  let key = Digest.string (String.concat "\000" (source :: List.map display backends)) in
  if Hashtbl.length outcomes > 100_000 then Hashtbl.reset outcomes;
  match Hashtbl.find_opt outcomes key with
  | Some None -> ()
  | Some (Some { exn; backtrace; emi; _ }) ->
    if emi <> "" then note_emi tc emi;
    Printexc.raise_with_backtrace exn backtrace
  | None ->
    (match check_source ~ox tc backends source versions with
     | () -> Hashtbl.add outcomes key None
     | exception exn
       when exn == Internal.Assume_rejected || Option.is_some (failure_report exn) ->
       let backtrace = Printexc.get_raw_backtrace () in
       Hashtbl.add
         outcomes
         key
         (Some { exn; backtrace; emi = versions.emi; script = versions.script });
       Printexc.raise_with_backtrace exn backtrace)
;;
