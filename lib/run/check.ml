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

let () =
  Printexc.register_printer (function
    | Not_compiled t | Backend_crashed t | Backends_disagree t | Property_failed t ->
      Some t
    | _ -> None)
;;

(* A failure is replayed from here, so the EMI version, which only a run
   computes, is kept to be noted again. *)
type failure =
  { exn : exn
  ; backtrace : Printexc.raw_backtrace
  ; emi : string
  }

let outcomes : (string, failure option) Hashtbl.t = Hashtbl.create 1024
let note_emi tc emi = note tc ("(* emi *)\n" ^ Markers.clean (Prelude.prune emi))

(* After the first failure, only the reference and the first differing backend
   are run, to make shrinking faster. *)
let focus = ref None

let fail backends results exn msg =
  let text = msg ^ report backends results in
  if Option.is_none !focus
  then (
    prerr_endline text;
    let reference = observable (List.hd results) in
    let odd = List.find_index (fun r -> observable r <> reference) results in
    focus := Some (0 :: Option.to_list odd));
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
    name = b.name ^ " (debug runtime)"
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

let generate ~ox ~effect_syntax backends tc =
  Draw.naming_choices tc
  @@ fun () ->
  let upstreams, backends = List.partition upstream backends in
  let versions = { erased = ""; emi = ""; profiler = List.nth_opt backends 0 } in
  let backends = if ox then with_toggles tc backends else backends in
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

(* -dcmm-invariants rejects calls that return unboxed tuples or records. It
   accepts [unit#], so its literal is not counted as a tuple. *)
let checkable ~ox source b =
  let has_unboxed_tuple () = Text.contains (Text.remove_all "#()" source) "#(" in
  if ox && (has_unboxed_tuple () || Text.contains source "#{")
  then without_flag "-dcmm-invariants" b
  else b
;;

let source_for versions b source =
  let source = Prelude.prune (version_source versions b source) in
  let source = if upstream b then Prelude.for_upstream source else source in
  if
    on_trunk b.name
    && String.ends_with ~suffix:"linscan" b.name
    && Text.contains source "Atomic."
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

(* Writes the program to FUZZYCAML_SAVE, headed by why it was saved and the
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
    (Sys.getenv_opt "FUZZYCAML_SAVE")
;;

let compile_error fn = function
  | Compile_error msg -> fn msg
  | Ran _ -> false
;;

let crashed msg =
  List.exists
    (Text.contains msg)
    [ "Fatal error"
    ; "Assembler error"
    ; "linking"
    ; show_exit Hung
    ; show_exit Out_of_memory
    ]
;;

let timed_out msg = String.starts_with ~prefix:(show_exit Timeout ^ "\n") msg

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
  (* A compile that runs out of time or memory, when no other backend compiled
     quickly, is usually a big program on a loaded machine, but it can be a
     compiler blowup, so the program is saved. *)
  let skip_timeout () =
    incr timeouts;
    if List.exists (compile_error timed_out) results then save_report "slow" !timeouts;
    assume tc false
  in
  if List.for_all (compile_error (Fun.const true)) results
  then (
    if not (List.exists (compile_error crashed) results)
    then
      if List.for_all (compile_error timed_out) results
      then skip_timeout ()
      else reject ();
    raise
      (Not_compiled
         ("compiler crash: no backend compiled the program\n" ^ report backends results)));
  (* In props mode, when one version compiles and another does not, the
     generator rewrote that version wrongly, unless the compiler crashed or ran
     out of time. *)
  if
    !Config.props
    && List.exists (compile_error (fun msg -> not (crashed msg || timed_out msg))) results
  then reject ();
  (* A hang is reported even when another run timed out. The debug runtime
     copy of a hanging build only times out, since no other run of its kind
     exists to compare it with. *)
  if
    List.exists
      (function
        | Ran (Timeout, _, _) -> true
        | Compile_error msg -> timed_out msg
        | Ran _ -> false)
      results
    && not
         (List.exists
            (function
              | Ran (Hung, _, _) -> true
              | _ -> false)
            results)
  then skip_timeout ();
  (* A crash is a failure even if all backends agree. *)
  if List.exists crashed_running results
  then fail backends results (fun t -> Backend_crashed t) "backend crashed\n";
  if List.exists printed_failure results
  then fail backends results (fun t -> Property_failed t) "property failed\n";
  match List.map observable results with
  | first :: rest when List.for_all (( = ) first) rest -> ()
  | _ -> fail backends results (fun t -> Backends_disagree t) "backends disagree\n"
;;

let check_source ~ox tc backends source versions =
  let backends =
    match !focus with
    | None -> backends
    | Some keep -> List.filteri (fun i _ -> List.mem i keep) backends
  in
  incr compiled;
  let backends = List.map (checkable ~ox source) backends in
  let emi_hits =
    if List.exists (fun b -> b.version = Emi) backends
    then emi_hits ~ox versions source
    else None
  in
  let source, results = compile_and_run tc backends versions ~emi_hits source in
  classify tc backends source results
;;

let check ~ox ~effect_syntax backends tc =
  incr cases;
  let backends, source, versions = generate ~ox ~effect_syntax backends tc in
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
  | Some (Some { exn; backtrace; emi }) ->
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
       Hashtbl.add outcomes key (Some { exn; backtrace; emi = versions.emi });
       Printexc.raise_with_backtrace exn backtrace)
;;
