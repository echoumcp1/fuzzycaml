open Hegel
open Backend
open Check

(* libhegel names a key's directory by the FNV-1a hash of "native:" and the key. *)
let key_dir dir key =
  let hash =
    String.fold_left
      (fun h c -> Int64.mul (Int64.logxor h (Int64.of_int (Char.code c))) 0x100000001b3L)
      0xcbf29ce484222325L
      ("native:" ^ key)
  in
  Filename.concat dir (Printf.sprintf "%016Lx" hash)
;;

let files dir =
  if Sys.file_exists dir then List.sort compare (Array.to_list (Sys.readdir dir)) else []
;;

(* shortcut: libhegel replays a stored failure without shrinking it unless the
   failure is a secondary entry, so --shrink moves the run's failures there.
   Drop this once libhegel resumes shrinking stored failures. *)
let demote_failures dir =
  let primary = key_dir dir "fuzzycaml" in
  let secondary = key_dir dir "fuzzycaml.secondary" in
  if Sys.file_exists primary && not (Sys.file_exists secondary)
  then Sys.mkdir secondary 0o755;
  List.iter
    (fun f -> Sys.rename (Filename.concat primary f) (Filename.concat secondary f))
    (files primary)
;;

(* Hegel stops shrinking after some minutes. This starts it again until a round changes
   nothing: the stored files are named after what they hold. *)
let rec shrink_fully dir round =
  let before = files (key_dir dir "fuzzycaml") in
  demote_failures dir;
  try round () with
  | exn when files (key_dir dir "fuzzycaml") = before -> raise exn
  | _ -> shrink_fully dir round
;;

(* Runs [test] on [settings.test_cases] programs that contain the forms of --forms.
   Hegel ends a run when it has rejected some hundred programs, so a rare form needs more
   than one run. This fails if the first runs find no program. After the first program it
   goes on, because more will follow. *)
let run_with_forms ~(settings : Settings.t) run =
  let max_empty_runs = 20 in
  let kept_at_start = !Form.programs_kept in
  let rec go round ~left =
    let before = !Form.programs_kept in
    let seed = Option.map (fun seed -> Hashtbl.hash (seed, round)) settings.seed in
    (try
       run
         { settings with
           test_cases = left
         ; seed = (if round = 0 then settings.seed else seed)
         }
     with
     | Failure message when String.starts_with ~prefix:"Unsatisfiable" message -> ());
    let kept = !Form.programs_kept - before in
    if !Form.programs_kept = kept_at_start && round + 1 = max_empty_runs
    then
      failwith
        (Printf.sprintf
           "%d runs in a row generated no program with %s"
           max_empty_runs
           (String.concat ", " !Form.required));
    if kept < left then go (round + 1) ~left:(left - kept)
  in
  if !Form.required = [] || not (List.mem Settings.Generate settings.phases)
  then run settings
  else go 0 ~left:settings.test_cases
;;

(* An exit code. run.sh ends the run for it. *)
let exit_disk_full = 3

(* Hegel would report an exception as a failure, so this exits. *)
let exit_if_disk_full f x =
  try f x with
  | exn when Files.disk_full exn <> None ->
    let reason = Option.get (Files.disk_full exn) in
    (try prerr_endline ("fuzzycaml: stopped because the disk is full: " ^ reason) with
     | Sys_error _ -> ());
    exit exit_disk_full
;;

(* Tests the form in one mode, and says whether the form is valid and runs in it. [None] means
   that the mode was skipped. *)
let test_form_in_mode (options : Options.t) form (mode, ox, props) =
  Config.props := props;
  Form.required := [ form ];
  Form.tested := [ form ];
  let backends = discover ~switches:options.switches ~ox in
  Config.available := probe backends;
  let effect_syntax = effect_syntax backends in
  let skip why =
    Printf.printf "%s: skipped, because %s\n%!" mode why;
    None
  in
  match List.find_opt is_bytecode backends, Form.missing ~ox ~effect_syntax form with
  | None, _ -> skip "no compiler for it is installed"
  | _, Some what -> skip (Printf.sprintf "%s needs %s" form what)
  | Some backend, None ->
    let counts = Form_test.no_counts () in
    let settings =
      { (Settings.create
           ~test_cases:(Option.value options.test_cases ~default:30)
           ?seed:(Option.join options.seed)
           ())
        with
        suppress_health_check = Program.health_checks_off
      ; database = Disabled
      ; phases = [ Generate ]
      }
    in
    run_with_forms ~settings (fun settings ->
      run_hegel_test
        ~settings
        (exit_if_disk_full (fun tc ->
           Form_test.test_program counts backend (Program.program ~ox ~effect_syntax tc))));
    Form_test.show mode form counts;
    Some (counts.rejected = 0 && counts.ran > 0)
;;

let test_form (options : Options.t) form =
  let modes = [ "OCaml", false, false; "--ox", true, false; "--props", true, true ] in
  let selected (_, ox, props) =
    (ox = options.ox && props = options.props) || not (options.ox || options.no_ox)
  in
  match List.filter_map (test_form_in_mode options form) (List.filter selected modes) with
  | [] ->
    prerr_endline ("--test-form: no mode could test " ^ form);
    exit 1
  | passed -> if not (List.for_all Fun.id passed) then exit 1
;;

let fuzz (options : Options.t) =
  let { Options.sample; shrink; defer_shrink; ox; database; _ } = options in
  Config.props := options.props;
  Form.required := options.forms;
  let discover = discover ~switches:options.switches in
  let extra = List.map extra options.extra_backends in
  let test_cases = Option.value options.test_cases ~default:(if sample then 5 else 200) in
  let defaults = Settings.create ~test_cases () in
  let settings =
    { defaults with
      seed = Option.value options.seed ~default:defaults.seed
    ; suppress_health_check = Program.health_checks_off
    ; database =
        (match database with
         | Some dir -> Path dir
         | None -> Disabled)
    ; phases =
        (if shrink
         then [ Reuse; Shrink ]
         else if defer_shrink
         then List.filter (( <> ) Settings.Shrink) defaults.phases
         else defaults.phases)
    }
  in
  (* The programs of --sample go to stdout, so nothing else does. *)
  let header = if sample then stderr else stdout in
  Option.iter
    (fun config -> Printf.fprintf header "%s\n%!" (Config_file.describe config))
    options.config;
  if sample
  then (
    let backends = discover ~ox in
    Config.available := probe backends;
    let effect_syntax = effect_syntax backends in
    Form.check_available ~ox ~effect_syntax;
    run_with_forms ~settings (fun settings ->
      run_hegel_test ~settings (fun tc ->
        print_endline
          (Prelude.prune
             (Draw.naming_choices tc (fun () -> Program.program ~ox ~effect_syntax tc)));
        if !Config.props
        then (
          print_endline "(* ==== erased *)";
          print_endline (Prelude.prune (Program.erased ~ox ~effect_syntax tc)));
        print_endline "(* ---- *)")))
  else (
    exit_if_disk_full Files.check_disk ();
    let backends =
      if !Config.props
      then
        List.filter toggles (discover ~ox)
        @ List.filter
            (fun b -> String.ends_with ~suffix:"/ocamlopt" b.name)
            (discover ~ox:false)
        @ extra
      else discover ~ox @ extra
    in
    let backends =
      match options.backends with
      | [] -> backends
      | names ->
        let known name = List.exists (fun b -> b.name = name) backends in
        List.iter
          (fun name -> if not (known name) then failwith ("no backend " ^ name))
          names;
        List.filter (fun b -> List.mem b.name names) backends
    in
    List.iter
      (fun b -> Printf.printf "backend %s: %s\n%!" b.name (String.concat " " b.argv))
      backends;
    if ox
    then
      List.iter
        (fun b ->
           let report reason = function
             | [] -> ()
             | flags ->
               Printf.printf "%s by %s: %s\n%!" reason b.name (String.concat ", " flags)
           in
           report "unsupported" (Toggles.unsupported (compiler b));
           report
             "rejected with the reaper or unboxed values"
             (rejected_flags (compiler b) (unboxed_returns :: reaper_probes)))
        (List.filter toggles backends);
    let needed = if !Config.props then 1 else 2 in
    if List.length backends < needed
    then failwith (Printf.sprintf "need at least %d backends" needed);
    Config.available := probe backends;
    Printf.printf "available: %s\n%!" (String.concat " " !Config.available);
    (* run.sh stops workers with SIGTERM; exiting prints the counts below. *)
    Sys.set_signal Sys.sigterm (Signal_handle (fun _ -> exit 1));
    at_exit (fun () ->
      try
        Printf.printf
          "ran %d programs, compiled %d, %d timed out, %d rejected\n%!"
          !cases
          !compiled
          !timeouts
          !rejected
      with
      (* The exit code must not change if the log is on a full disk. *)
      | Sys_error _ -> ());
    let effect_syntax = effect_syntax backends in
    Form.check_available ~ox ~effect_syntax;
    Printf.printf "effect syntax: %b\n%!" effect_syntax;
    let failure_blobs = Option.to_list options.failure_blob in
    let run () =
      try
        run_with_forms ~settings (fun settings ->
          run_hegel_test
            ~settings
            ~database_key:"fuzzycaml"
            ~failure_blobs
            (exit_if_disk_full (check ~ox ~effect_syntax backends)))
      with
      | exn ->
        save_script exn;
        raise exn
    in
    match database with
    | Some dir when shrink -> shrink_fully dir run
    | _ -> run ())
;;

let () =
  let open Cmdliner in
  let run (options : Options.t) =
    if options.print_config
    then Ok (Config_file.print options.config options.settings)
    else if options.shrink && options.database = None
    then Error "--shrink needs --database"
    else (
      Check.save_dir := options.save;
      Config.swarm
      := { forced = options.forced_features
         ; pool =
             (if options.allowed_features = []
              then Config.all_features
              else options.allowed_features)
         ; chance = Option.value options.feature_probability ~default:0.5
         };
      match
        if options.sample then () else Option.iter Files.make_writable_dir options.save
      with
      | () ->
        Ok
          (match options.test_form with
           | Some form -> test_form options form
           | None -> fuzz options)
      | exception Sys_error reason ->
        Error ("cannot write to the folder of --save: " ^ reason))
  in
  let info =
    Cmd.info
      "fuzzycaml"
      ~doc:"test OCaml and OxCaml compilers with random programs"
      ~exits:
        (Cmd.Exit.info exit_disk_full ~doc:"if the disk is full." :: Cmd.Exit.defaults)
      ~man:
        [ `S Manpage.s_description
        ; `P
            "Generates random programs, compiles and runs them with several compilers, \
             and reports compiler crashes and different outputs."
        ; `P
            "Most options can also be set in $(b,fuzzycaml.toml), with $(b,_) in place \
             of $(b,-) in their names. A flag overrides an environment variable, and an \
             environment variable overrides the file. An empty variable is ignored."
        ]
  in
  let env name =
    Option.bind (Sys.getenv_opt name) (function
      | "" -> None
      | value -> Some value)
  in
  exit (Cmd.eval_result ~catch:false ~env (Cmd.v info Term.(const run $ Options.term)))
;;
