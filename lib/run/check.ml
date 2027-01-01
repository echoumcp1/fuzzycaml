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

exception Not_compiled of string
exception Backend_crashed of string
exception Backends_disagree of string
exception Property_failed of string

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
  Printexc.register_printer (function
    | Not_compiled t | Backend_crashed t | Backends_disagree t | Property_failed t ->
      Some [%string "%{Text.escape_invalid_utf_8 t}\n%{script_line ()}"]
    | _ -> None)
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

(* Called once for the failure that Hegel reports, so that shrinking does not
   write a script for each attempt. *)
let save_script exn =
  let is_reported = Option.fold ~none:false ~some:(fun failure -> failure.exn == exn) in
  match script_path (), Seq.find is_reported (Hashtbl.to_seq_values outcomes) with
  | Some path, Some (Some { script; _ }) ->
    (try Files.write_file path (Lazy.force script) with
     | Sys_error reason -> prerr_endline ("could not write the script: " ^ reason))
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

(* After the first failure, only two backends are run, to make shrinking faster: the first
   that finished, and the first that failed or, if those are the same, the first with
   another result. *)
let focus = ref None

let fail backends results ~failed exn msg =
  let text = msg ^ report backends results in
  if Option.is_none !focus
  then (
    prerr_endline text;
    let other =
      if Option.fold ~none:false ~some:failed (List.find_opt finished results)
      then differs results
      else failed
    in
    let kept =
      List.filter_map (fun keep -> List.find_index keep results) [ finished; other ]
    in
    focus := Some (List.map (fun i -> identity (List.nth backends i)) kept));
  raise (exn text)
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
       Out_channel.with_open_bin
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

let compile_error fn = function
  | Compile_error msg -> fn msg
  | Ran _ -> false
;;

(* The compiler itself stopped with an error. *)
let compiler_failed msg =
  List.exists (Text.contains msg) [ "Fatal error"; "Assembler error" ]
;;

let crashed msg =
  List.exists
    (Text.contains msg)
    [ "Fatal error"
    ; "Assembler error"
    ; "linking"
    ; show_exit (Over_limit { limit = Time; is_bug = true })
    ; show_exit (Over_limit { limit = Memory; is_bug = true })
    ]
;;

let printed_failure = function
  | Ran (_, out, _) ->
    String.starts_with ~prefix:Markers.failure out
    || Text.contains out ("\n" ^ Markers.failure)
  | Compile_error _ -> false
;;

(* Skips the program, or raises the failure its results show. *)
let classify tc backends source results =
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
  if List.for_all (compile_error (Fun.const true)) results
  then (
    if not (List.exists (compile_error crashed) results)
    then
      if List.for_all (compile_error too_slow) results then skip_timeout () else reject ();
    raise
      (Not_compiled
         ("compiler crash: no backend compiled the program\n" ^ report backends results)));
  (* In props mode, when one version compiles and another does not, the
     generator rewrote that version wrongly, unless the compiler crashed or ran
     out of time. *)
  if
    !Config.props
    && List.exists (compile_error (fun msg -> not (crashed msg || too_slow msg))) results
  then reject ();
  (* A crash is a failure even if all backends agree or another backend timed out. *)
  if List.exists crashed_running results
  then
    fail
      backends
      results
      ~failed:crashed_running
      (fun t -> Backend_crashed t)
      "backend crashed\n";
  if List.exists printed_failure results
  then
    fail
      backends
      results
      ~failed:printed_failure
      (fun t -> Property_failed t)
      "property failed\n";
  if List.exists (compile_error compiler_failed) results
  then
    fail
      backends
      results
      ~failed:(compile_error compiler_failed)
      (fun t -> Backends_disagree t)
      "backends disagree\n";
  (* Backends that finished must agree even if another one did not. *)
  let differs = differs results in
  if List.exists differs results
  then
    fail
      backends
      results
      ~failed:differs
      (fun t -> Backends_disagree t)
      "backends disagree\n";
  if not (List.for_all finished results) then skip_timeout ()
;;

(* The script shows the failing backend and, unless its compiler failed, one
   that ran the program without the failure. *)
let failure_script versions backends source results =
  let title, failed =
    List.find
      (fun (_, failed) -> List.exists failed results)
      [ "crash of the program", crashed_running
      ; "property failure", printed_failure
      ; "compiler hang", compile_error (over_limit ~is_bug:true Time)
      ; "compiler crash", compile_error crashed
      ; "compile error", compile_error (fun msg -> not (too_slow msg))
      ; ( "hang"
        , function
          | Ran (Over_limit { is_bug; _ }, _, _) -> is_bug
          | _ -> false )
      ; "different outputs", differs results
      ]
  in
  let shows_expected = function
    | Ran (Exited _, _, _) as result -> not (failed result)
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
  let backends =
    match !focus with
    | None -> backends
    | Some kept -> List.filter (fun b -> List.mem (identity b) kept) backends
  in
  incr compiled;
  let backends = List.map (checkable ~ox source) backends in
  let emi_hits =
    if List.exists (fun b -> b.version = Emi) backends
    then emi_hits ~ox versions source
    else None
  in
  let source, results = compile_and_run tc backends versions ~emi_hits source in
  versions.script <- lazy (failure_script versions backends source results);
  classify tc backends source results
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
     | exception
         (( Not_compiled _
          | Backend_crashed _
          | Backends_disagree _
          | Property_failed _
          | Internal.Assume_rejected ) as exn) ->
       let backtrace = Printexc.get_raw_backtrace () in
       Hashtbl.add
         outcomes
         key
         (Some { exn; backtrace; emi = versions.emi; script = versions.script });
       Printexc.raise_with_backtrace exn backtrace)
;;
