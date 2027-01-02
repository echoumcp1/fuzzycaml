open Backend

let cleared_prefixes = [ "OCAML"; "CAML_LD_LIBRARY_PATH"; "OPAM_SWITCH_PREFIX" ]

let clean_env =
  Unix.environment ()
  |> Array.to_list
  |> List.filter (fun kv ->
    not (List.exists (fun prefix -> String.starts_with ~prefix kv) cleared_prefixes))
  |> Array.of_list
;;

(* An 8MB stack, which a loop of a million calls overflows unless they are tail
   calls. *)
let runtime_params b =
  let heap = if b.heap = "" then "" else "," ^ b.heap in
  "OCAMLRUNPARAM=l=1M" ^ heap
;;

let run_env b = Array.append clean_env [| runtime_params b |]
let display b = if b.heap = "" then b.name else [%string "%{b.name} [%{b.heap}]"]

type limit =
  | Time
  | Memory

type exit =
  | Exited of int
  | Signaled of int
  | Over_limit of
      { limit : limit
      ; is_bug : bool (* a similar backend finished quickly, so this is a compiler bug *)
      }

(* [mark_bugs] sets [is_bug] once all backends have ended. *)
let over limit = Over_limit { limit; is_bug = false }

let spawn ?(env = clean_env) ~dir argv =
  let out = Filename.concat dir [%string "out%{Random.bits ()#Int}"] in
  let err = out ^ ".err" in
  let open_for_writing path = Unix.openfile path [ O_WRONLY; O_CREAT; O_TRUNC ] 0o644 in
  let out_fd = open_for_writing out
  and err_fd = open_for_writing err in
  let pid =
    Unix.create_process_env
      (List.hd argv)
      (Array.of_list argv)
      env
      Unix.stdin
      out_fd
      err_fd
  in
  Unix.close out_fd;
  Unix.close err_fd;
  ( pid
  , fun () ->
      ( In_channel.with_open_bin out In_channel.input_all
      , In_channel.with_open_bin err In_channel.input_all ) )
;;

external footprint : int -> int = "fuzzycaml_footprint" [@@noalloc]

let memory_mb pid = footprint pid / 1_048_576

(* Waits for each process at most as long as its own timeout, and until it uses more than
   [max_mb]. Without that limit, a program that allocates without bound fills swap and so
   the disk. Raises [Files.Disk_full] if the disk gets full. *)
let wait_all ?max_mb processes =
  let pids = List.map fst processes in
  let timeouts = Array.of_list (List.map snd processes) in
  let start = Unix.gettimeofday () in
  let finished = Array.make (List.length pids) None in
  let over_memory pid =
    match max_mb with
    | Some max_mb -> memory_mb pid > max_mb
    | None -> false
  in
  (* Polls are milliseconds apart, so a longer gap means the machine slept, and
     that time does not count against the timeout. *)
  let last_poll = ref start in
  let asleep = ref 0. in
  let rec poll () =
    let now = Unix.gettimeofday () in
    if now -. !last_poll > 1. then asleep := !asleep +. (now -. !last_poll);
    last_poll := now;
    let elapsed = now -. start -. !asleep in
    let kill pid status =
      Unix.kill pid Sys.sigkill;
      ignore (Unix.waitpid [] pid);
      Some (status, elapsed)
    in
    List.iteri
      (fun i pid ->
         if Option.is_none finished.(i)
         then (
           match Unix.waitpid [ WNOHANG ] pid with
           | 0, _ when elapsed > timeouts.(i) -> finished.(i) <- kill pid (over Time)
           | 0, _ when over_memory pid -> finished.(i) <- kill pid (over Memory)
           | 0, _ -> ()
           | _, WEXITED c -> finished.(i) <- Some (Exited c, elapsed)
           | _, (WSIGNALED s | WSTOPPED s) -> finished.(i) <- Some (Signaled s, elapsed)))
      pids;
    Files.check_disk ();
    if Array.exists Option.is_none finished
    then (
      Unix.sleepf 0.002;
      poll ())
  in
  let kill_all () =
    List.iteri
      (fun i pid ->
         if Option.is_none finished.(i)
         then (
           Unix.kill pid Sys.sigkill;
           ignore (Unix.waitpid [] pid)))
      pids
  in
  (try poll () with
   | Files.Disk_full _ as exn ->
     kill_all ();
     raise exn);
  Array.to_list (Array.map Option.get finished)
;;

let show_exit = function
  | Exited c -> [%string "exit %{c#Int}"]
  | Signaled s -> "signal " ^ Sys.signal_to_string s
  | Over_limit { limit; is_bug } ->
    let limit =
      match limit with
      | Time -> "timeout"
      | Memory -> "out of memory"
    in
    if is_bug then limit ^ " while a similar backend finished quickly" else limit
;;

(* What makes a backend's runs slow. *)
type speed =
  { bytecode : bool
  ; debug_runtime : bool
  ; verifies_heap : bool
  ; variant : bool
  }

type result =
  | Compile_error of string
  | Ran of exit * string * string

(* Splits a program at its boundary lines into modules. Each opens the ones
   before it, and code is inlined across them. File names differ per backend. *)
let modules ~index source =
  let suffix = if index = 0 then "" else [%string "_%{index#Int}"] in
  let boundary = Program.module_boundary in
  let rec split source =
    match Text.find source boundary with
    | None -> [ source ]
    | Some i ->
      let after_boundary = i + String.length boundary in
      String.sub source 0 i
      :: split (String.sub source after_boundary (String.length source - after_boundary))
  in
  let parts = split source in
  let name position =
    if position = List.length parts - 1 then "prog" else [%string "m%{position + 1#Int}"]
  in
  List.mapi
    (fun position text ->
       let opens =
         List.init position (fun earlier ->
           [%string "open %{String.capitalize_ascii (name earlier)}%{suffix}\n"])
       in
       [%string "%{name position}%{suffix}.ml"], String.concat "" opens ^ text)
    parts
;;

(* Seconds of CPU time, so that a busy machine does not make a slow compile look
   like a hang. *)
let compile_timeout = 120.

(* Several rounds of inlining can take minutes. *)
let compile_timeout_of b = if List.mem "-rounds" b.argv then 600. else compile_timeout

(* A compiler that waits forever uses no CPU time, so real time has a limit too. *)
let real_compile_timeout_of b = 5. *. compile_timeout_of b

(* Runs [argv] with a limit on its CPU time. SIGXCPU stops it at the limit. *)
let with_cpu_limit ~seconds argv =
  [ "/bin/sh"; "-c"; Printf.sprintf {|ulimit -S -t %.0f; exec "$@"|} seconds; "sh" ]
  @ argv
;;

let run_timeout = 30.
let exe dir = Filename.concat dir "prog.exe"
let show_output status out err = [%string "%{show_exit status}\n%{out}%{err}"]

let without_memprof source =
  String.split_on_char '\n' source
  |> List.filter (fun line -> not (Text.contains line "Gc.Memprof.start"))
  |> String.concat "\n"
;;

(* The toplevel takes one script, so its program is not split into modules. It
   also runs without Memprof, which would sample the toplevel's own compiler. *)
let source_files ~index b source =
  if is_toplevel b then [ "prog.ml", without_memprof source ] else modules ~index source
;;

(* Writes each backend's version of the program into its own directory under
   [root], and returns the directory and the files. *)
let write_sources root backends sources =
  List.mapi
    (fun index (b, source) ->
       let dir = Filename.concat root (string_of_int index) in
       Sys.mkdir dir 0o755;
       let files = source_files ~index b source in
       List.iter
         (fun (file, text) -> Files.write_file (Filename.concat dir file) text)
         files;
       dir, List.map (fun (file, _) -> Filename.concat dir file) files)
    (List.combine backends sources)
;;

let compile_command b ~dir ~inputs ~include_dir =
  b.argv @ no_warnings @ [ "-nocwd"; "-I"; include_dir ] @ inputs @ [ "-o"; exe dir ]
;;

(* macOS scans each new executable on first launch, which can take up to 2s.
   Bytecode avoids this by running prog.exe with ocamlrun. *)
let run_command b dir =
  if is_toplevel b
  then b.argv @ no_warnings @ [ "-nocwd"; Filename.concat dir "prog.ml" ]
  else if is_bytecode b
  then
    [ Filename.concat
        (Filename.dirname (compiler b))
        (if debug_runtime b then "ocamlrund" else "ocamlrun")
    ; exe dir
    ]
  else [ exe dir ]
;;

(* For each backend, the earlier backend whose compile it reuses: one that
   differs from it only in its runtime, so it links that one's modules instead
   of compiling the same program again. *)
let reused_compiles backends sources =
  let pairs = Array.of_list (List.combine backends sources) in
  let same i j =
    let b, source = pairs.(i)
    and other, other_source = pairs.(j) in
    (not (is_toplevel other))
    && other.version = b.version
    && without_debug_runtime other.argv = without_debug_runtime b.argv
    && String.equal other_source source
  in
  List.init (Array.length pairs) (fun i ->
    if is_toplevel (fst pairs.(i))
    then None
    else List.find_opt (same i) (List.init i Fun.id))
;;

(* Starts a process for each of [indices] and waits for them all, at most
   [timeout i] and 2GB each. *)
let spawn_all ~timeout indices start =
  let spawned = List.map (fun i -> i, start i) indices in
  let finished =
    wait_all ~max_mb:2048 (List.map (fun (i, (pid, _)) -> pid, timeout i) spawned)
  in
  List.map2
    (fun (i, (_, output)) (status, seconds) ->
       let status = if status = Signaled Sys.sigxcpu then over Time else status in
       i, (output, (status, seconds)))
    spawned
    finished
;;

(* Compiles every backend's program, linking the modules of a reused compile
   instead of compiling again. A link counts the time of the compile it reuses,
   so its speed is compared like a compile's. A backend whose reused compile
   failed reports that failure. *)
let compile_all backends prepared reused =
  let backend = Array.of_list backends in
  let prepared = Array.of_list prepared in
  let reused = Array.of_list reused in
  let build i ~inputs ~include_dir =
    let dir = fst prepared.(i) in
    compile_command backend.(i) ~dir ~inputs ~include_dir
    |> with_cpu_limit ~seconds:(compile_timeout_of backend.(i))
    |> spawn ~dir
  in
  let all = List.init (Array.length backend) Fun.id in
  let timeout i = real_compile_timeout_of backend.(i) in
  let compiled =
    spawn_all
      ~timeout
      (List.filter (fun i -> reused.(i) = None) all)
      (fun i ->
         let dir, files = prepared.(i) in
         if is_toplevel backend.(i)
         then spawn ~dir [ "/usr/bin/true" ]
         else build i ~inputs:files ~include_dir:dir)
  in
  let compiled_ok j = fst (snd (List.assoc j compiled)) = Exited 0 in
  let linked =
    spawn_all
      ~timeout
      (List.filter (fun i -> Option.fold reused.(i) ~none:false ~some:compiled_ok) all)
      (fun i ->
         let j = Option.get reused.(i) in
         let dir, files = prepared.(j) in
         let ext = if is_bytecode backend.(i) then ".cmo" else ".cmx" in
         let objects =
           List.map (fun file -> Filename.remove_extension file ^ ext) files
         in
         build i ~inputs:objects ~include_dir:dir)
  in
  List.map
    (fun i ->
       match reused.(i) with
       | None -> List.assoc i compiled
       | Some j ->
         let source_output, (source_status, source_seconds) = List.assoc j compiled in
         (match List.assoc_opt i linked with
          | Some (output, (status, seconds)) -> output, (status, source_seconds +. seconds)
          | None -> source_output, (source_status, source_seconds)))
    all
;;

(* Whether a backend that [comparable] accepts finished in under a tenth of
   [timeout]. *)
let another_finished_quickly ~timeout ~comparable backends finished =
  List.exists2
    (fun other (status, seconds) -> comparable other status && seconds < timeout /. 10.)
    backends
    finished
;;

let mark_bugs ~is_bug backends finished =
  List.map2
    (fun b (status, _) ->
       match status with
       | Over_limit { limit; _ } -> Over_limit { limit; is_bug = is_bug b }
       | status -> status)
    backends
    finished
;;

(* A compile that times out or runs out of memory is a compiler bug when the
   same compiler compiled another backend's program quickly, and a program too
   big to compile otherwise. The erased program is simplified and compiled with
   few optimizations, so its speed says nothing about the original and does not
   count here. *)
let classify_compiles backends compiled =
  let compiled_quickly b =
    another_finished_quickly
      ~timeout:compile_timeout
      ~comparable:(fun other status ->
        (not (is_toplevel other))
        && other.version <> Erased
        && compiler other = compiler b
        && status = Exited 0)
      backends
      compiled
  in
  mark_bugs
    ~is_bug:(fun b -> compiled_quickly b && not (Toggles.slow_to_compile b))
    backends
    compiled
;;

(* Bytecode, the debug runtime and heap verification are much slower, so a
   timeout is compared only with backends of the same kind. The variant adds
   collections that can run in a loop. The toplevel also compiles as it runs,
   so it is compared with none. *)
let kind b =
  if is_toplevel b
  then None
  else
    Some
      { bytecode = is_bytecode b
      ; debug_runtime = debug_runtime b
      ; verifies_heap = Text.contains b.heap "V=1"
      ; variant = b.version = Variant
      }
;;

let classify_runs backends ran =
  let finished_quickly b =
    kind b <> None
    && another_finished_quickly
         ~timeout:run_timeout
         ~comparable:(fun other status ->
           kind other = kind b
           &&
           match status with
           | Over_limit _ -> false
           | Exited _ | Signaled _ -> true)
         backends
         ran
  in
  mark_bugs ~is_bug:finished_quickly backends ran
;;

let rec combine compiles compiled runs ran =
  match compiles, compiled, runs, ran with
  | [], [], [], _ -> []
  | cout :: compiles, status :: compiled, None :: runs, ran ->
    let out, err = cout () in
    Compile_error (show_output status out err) :: combine compiles compiled runs ran
  | _ :: compiles, _ :: compiled, Some (_, rout) :: runs, status :: ran ->
    let out, err = rout () in
    Ran (status, out, err) :: combine compiles compiled runs ran
  | _ -> assert false
;;

(* The toplevel reports a type error or compiler crash when it runs. *)
let compiled_late b = function
  | Ran ((Exited 2 as status), out, err)
    when is_toplevel b
         && (Text.contains err "Error:" || Text.contains err ">> Fatal error") ->
    Compile_error (show_output status out err)
  | result -> result
;;

let run_all ?(source_for = Fun.const Fun.id) backends source =
  Files.with_temp_dir "" (fun root ->
    let sources = List.map (fun b -> source_for b source) backends in
    let prepared = write_sources root backends sources in
    let dirs = List.map fst prepared in
    let compiles, compiled =
      List.split (compile_all backends prepared (reused_compiles backends sources))
    in
    let compiled = classify_compiles backends compiled in
    let runs =
      List.map2
        (fun (b, dir) status ->
           match status with
           | Exited 0 -> Some (spawn ~env:(run_env b) ~dir (run_command b dir))
           | _ -> None)
        (List.combine backends dirs)
        compiled
    in
    let ran_backends =
      List.filter_map
        (fun (b, run) -> Option.map (fun _ -> b) run)
        (List.combine backends runs)
    in
    let ran =
      wait_all
        ~max_mb:512
        (List.filter_map (Option.map (fun (pid, _) -> pid, run_timeout)) runs)
      |> classify_runs ran_backends
    in
    combine compiles compiled runs ran
    |> List.map2 compiled_late backends
    |> List.map2
         (fun dir -> function
            | Compile_error msg -> Compile_error (Text.remove_all (dir ^ "/") msg)
            | result -> result)
         dirs)
;;

let observable = function
  | Compile_error _ -> `Compile_error
  | Ran (status, out, _) -> `Ran (status, out)
;;

(* A compiler can print more than 100 MB when it crashes, and Hegel needs minutes to
   report a failure with such a message. *)
let shorten text =
  let kept = 50_000 in
  let omitted = String.length text - (2 * kept) in
  if omitted <= 0
  then text
  else (
    let first = String.sub text 0 kept in
    let last = String.sub text (kept + omitted) kept in
    [%string "%{first}\n[%{omitted#Int} bytes omitted]\n%{last}"])
;;

let report backends results =
  let body = function
    | Compile_error msg -> [%string "compile error\n%{msg}"]
    | Ran (status, out, err) -> show_output status out err
  in
  List.fold_left2
    (fun groups b r ->
       let text = body r in
       if List.mem_assoc text groups
       then
         List.map
           (fun (t, names) -> t, if t = text then names @ [ display b ] else names)
           groups
       else groups @ [ text, [ display b ] ])
    []
    backends
    results
  |> List.map (fun (text, names) ->
    [%string {|--- %{String.concat ", " names}: %{shorten text}|}])
  |> String.concat "\n"
;;

let shell_command ~timeout argv =
  let quote arg =
    if String.starts_with ~prefix:"$dir/" arg
    then "\"" ^ arg ^ "\""
    else if String.exists (String.contains " '\"\\$`*?;&|<>()[]{}!#~\t") arg
    then Filename.quote arg
    else arg
  in
  String.concat " " (Printf.sprintf "timeout -s KILL %.0f" timeout :: List.map quote argv)
;;

let here_document (path, text) =
  [%string "cat > \"%{path}\" <<'END_OF_FILE'\n%{text}\nEND_OF_FILE\n"]
;;

(* Compiles and runs one backend's version of the program as [run_all] does,
   but always from its source, also when [run_all] linked another backend's
   modules. *)
let script_section index b source result =
  let dir = [%string "$dir/%{index#Int}"] in
  let in_dir (file, text) = Filename.concat dir file, text in
  let files = List.map in_dir (source_files ~index b source) in
  let is_neon_stubs arg = Filename.basename arg = "neon_stubs.o" in
  let neon_symbols =
    if List.exists is_neon_stubs b.argv
    then List.filter (Text.contains source) (Neon.symbols ())
    else []
  in
  let neon_stubs =
    if neon_symbols = []
    then []
    else [ in_dir ("neon_stubs.c", neon_stub_definitions neon_symbols) ]
  in
  let argv = List.filter (Fun.negate is_neon_stubs) b.argv @ List.map fst neon_stubs in
  let compile =
    if is_toplevel b
    then ""
    else (
      let command =
        shell_command
          ~timeout:(real_compile_timeout_of b)
          (compile_command
             { b with argv }
             ~dir
             ~inputs:(List.map fst files)
             ~include_dir:dir)
      in
      Printf.sprintf "(ulimit -S -t %.0f; %s) &&\n  " (compile_timeout_of b) command)
  in
  let seen =
    match result with
    | Compile_error msg -> "compiler " ^ List.hd (String.split_on_char '\n' msg)
    | Ran (Signaled _, _, _) -> "killed by a signal (exit above 128)"
    | Ran (status, _, _) -> show_exit status
  in
  let heading = Filename.quote [%string "--- %{display b}, in the fuzzer: %{seen}"] in
  [%string
    {|
mkdir "%{dir}"
%{String.concat "" (List.map here_document (files @ neon_stubs))}echo %{heading}
%{compile}%{runtime_params b} %{shell_command ~timeout:run_timeout (run_command b dir)}
echo "exit $?"
|}]
;;

(* Some crashes depend on the length of the program's path, so the directory's
   name is as long as the fuzzer's. *)
let script_start title =
  let cleared = List.map (Printf.sprintf "${!%s@}") cleared_prefixes in
  [%string
    {|#!/bin/bash
# %{title}
unset %{String.concat " " cleared}
command -v timeout > /dev/null || timeout() { shift 3; "$@"; }
tmp=${TMPDIR:-/tmp}
dir=$(mktemp -d "${tmp%/}/fuzzycamlXXXXXX") || exit 1
cd "$dir"
echo "The program is in $dir"
|}]
;;
