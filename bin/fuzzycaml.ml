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

(* Runs [test] on [settings.test_cases] programs that contain the forms of FUZZYCAML_FORMS.
   Hegel ends a run when it has rejected some hundred programs, so a rare form needs more
   than one run. *)
let run_with_forms ~(settings : Settings.t) run =
  let max_empty_runs = 20 in
  let rec go round ~left ~empty =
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
    let empty = if kept = 0 then empty + 1 else 0 in
    if empty = max_empty_runs
    then
      failwith
        (Printf.sprintf
           "FUZZYCAML_FORMS: %d runs in a row generated no program with these forms"
           max_empty_runs);
    if kept < left then go (round + 1) ~left:(left - kept) ~empty
  in
  if Lazy.force Form.required = [] || not (List.mem Settings.Generate settings.phases)
  then run settings
  else go 0 ~left:settings.test_cases ~empty:0
;;

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let sample = List.mem "--sample" args in
  let shrink = List.mem "--shrink" args in
  let defer_shrink = List.mem "--defer-shrink" args in
  Config.props := List.mem "--props" args;
  let ox = List.mem "--ox" args || !Config.props in
  let test_cases =
    match
      List.filter
        (fun a ->
           not
             (List.mem a [ "--sample"; "--ox"; "--props"; "--shrink"; "--defer-shrink" ]))
        args
    with
    | [ n ] -> int_of_string n
    | _ -> if sample then 5 else 200
  in
  let database = Sys.getenv_opt "FUZZYCAML_DATABASE" in
  if shrink && database = None then failwith "--shrink needs FUZZYCAML_DATABASE";
  let defaults = Settings.create ~test_cases () in
  let settings =
    { defaults with
      suppress_health_check =
        [ Too_slow; Test_cases_too_large; Large_initial_test_case; Filter_too_much ]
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
    let backends =
      if !Config.props
      then
        List.filter toggles (discover ~ox)
        @ List.filter
            (fun b -> String.ends_with ~suffix:"/ocamlopt" b.name)
            (discover ~ox:false)
        @ extra ()
      else discover ~ox @ extra ()
    in
    let backends =
      match Sys.getenv_opt "FUZZYCAML_BACKENDS" with
      | None | Some "" -> backends
      | Some names ->
        let names = String.split_on_char ',' names in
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
      Printf.printf
        "ran %d programs, compiled %d, %d timed out, %d rejected\n%!"
        !cases
        !compiled
        !timeouts
        !rejected);
    let effect_syntax = effect_syntax backends in
    Form.check_available ~ox ~effect_syntax;
    Printf.printf "effect syntax: %b\n%!" effect_syntax;
    let failure_blobs =
      match Sys.getenv_opt "FUZZYCAML_REPLAY" with
      | Some blob -> [ blob ]
      | None -> []
    in
    let run () =
      try
        run_with_forms ~settings (fun settings ->
          run_hegel_test
            ~settings
            ~database_key:"fuzzycaml"
            ~failure_blobs
            (check ~ox ~effect_syntax backends))
      with
      | exn ->
        save_script exn;
        raise exn
    in
    match database with
    | Some dir when shrink -> shrink_fully dir run
    | _ -> run ())
;;
