open Hegel
open Backend
open Check

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let sample = List.mem "--sample" args in
  Config.props := List.mem "--props" args;
  let ox = List.mem "--ox" args || !Config.props in
  let test_cases =
    match
      List.filter (fun a -> not (List.mem a [ "--sample"; "--ox"; "--props" ])) args
    with
    | [ n ] -> int_of_string n
    | _ -> if sample then 5 else 200
  in
  let settings =
    { (Settings.create ~test_cases ()) with
      suppress_health_check = [ Too_slow; Test_cases_too_large; Large_initial_test_case ]
    ; database =
        (match Sys.getenv_opt "FUZZYCAML_DATABASE" with
         | Some dir -> Path dir
         | None -> Disabled)
    }
  in
  if sample
  then (
    let backends = discover ~ox in
    Config.available := probe backends;
    let effect_syntax = effect_syntax ~ox backends in
    run_hegel_test ~settings (fun tc ->
      print_endline (Prelude.prune (Program.program ~ox ~effect_syntax tc));
      if !Config.props
      then (
        print_endline "(* ==== erased *)";
        print_endline (Prelude.prune (Program.erased ~ox ~effect_syntax tc)));
      print_endline "(* ---- *)"))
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
    List.iter
      (fun b -> Printf.printf "backend %s: %s\n%!" b.name (String.concat " " b.argv))
      backends;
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
    let effect_syntax = effect_syntax ~ox backends in
    Printf.printf "effect syntax: %b\n%!" effect_syntax;
    let failure_blobs =
      match Sys.getenv_opt "FUZZYCAML_REPLAY" with
      | Some blob -> [ blob ]
      | None -> []
    in
    run_hegel_test
      ~settings
      ~database_key:"fuzzycaml"
      ~failure_blobs
      (check ~ox ~effect_syntax backends))
;;
