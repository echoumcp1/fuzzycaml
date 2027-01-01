(* Compares flags, environment variables and fuzzycaml.toml with --print-config, which shows the
   options of a run. Then it checks that runs use the options. *)

let failed = ref false

let fail name text =
  failed := true;
  Printf.printf "%s:\n%s\n" name text
;;

(* Runs fuzzycaml in [dir] without the variables of the caller, which could be options. Without
   opam, it finds no compilers. *)
let run ?(env = []) ~dir fuzzycaml args =
  let output = Filename.concat dir "output" in
  let assignments =
    List.map
      (fun (name, value) -> name ^ "=" ^ value)
      (("PATH", Sys.getenv "PATH") :: ("OPAMROOT", "/nonexistent") :: env)
  in
  let command =
    Filename.quote_command
      "env"
      ~stdout:output
      ~stderr:output
      (("-i" :: assignments) @ (fuzzycaml :: args))
  in
  let status = Sys.command (Printf.sprintf "cd %s && %s" (Filename.quote dir) command) in
  status, In_channel.with_open_bin output In_channel.input_all
;;

let print_config ?env ~dir fuzzycaml args =
  run ?env ~dir fuzzycaml ("--print-config" :: args)
;;

(* The lines "KEY = VALUE" of a printed file, sorted. *)
let settings output =
  String.split_on_char '\n' output
  |> List.filter (fun line ->
    Text.contains line " = " && not (String.starts_with ~prefix:"default = " line))
  |> List.sort compare
;;

let one_line text =
  String.map (fun c -> if c = '\n' then ' ' else c) text
  |> Text.split_nonempty ' '
  |> String.concat " "
;;

let file =
  {|default = "small"
[profiles.small]
switches = ["a", "b"]
test_cases = 20
[profiles.ox]
switches = ["c"]
ox = true
feature_probability = 0.1234567890123456
[profiles.more]
extends = "ox"
seed = 3
forms = ["for_loop"]
save = "saved"
[profiles.cleared]
extends = "more"
seed = "none"
forms = []
save = ""
|}
;;

let small = [ "switches", {|["a", "b"]|}; "test_cases", "20" ]
let probability = "feature_probability", "0.1234567890123456"

(* Arguments, environment variables, and the options that they give, sorted. *)
let accepted =
  [ "default profile", [], [], small
  ; "the name default", [ "--profile"; "default" ], [], small
  ; ( "profile without extends"
    , [ "--profile"; "ox" ]
    , []
    , [ probability; "ox", "true"; "switches", {|["c"]|}; "test_cases", "20" ] )
  ; ( "profile that extends another"
    , [ "--profile"; "more" ]
    , []
    , [ probability
      ; "forms", {|["for_loop"]|}
      ; "ox", "true"
      ; "save", {|"saved"|}
      ; "seed", "3"
      ; "switches", {|["c"]|}
      ; "test_cases", "20"
      ] )
  ; ( "profile that clears options"
    , [ "--profile"; "cleared" ]
    , []
    , [ probability
      ; "forms", "[]"
      ; "ox", "true"
      ; "save", {|""|}
      ; "seed", {|"none"|}
      ; "switches", {|["c"]|}
      ; "test_cases", "20"
      ] )
  ; ( "flag and variable"
    , [ "--switches"; "x" ]
    , [ "FUZZYCAML_SWITCHES", "y" ]
    , [ "switches", {|["x"]|}; "test_cases", "20" ] )
  ; ( "variable and file"
    , []
    , [ "FUZZYCAML_SWITCHES", "y" ]
    , [ "switches", {|["y"]|}; "test_cases", "20" ] )
  ; "HEGEL_SEED and file", [], [ "HEGEL_SEED", "9" ], ("seed", "9") :: small
  ; ( "--seed and HEGEL_SEED"
    , [ "--seed"; "8" ]
    , [ "HEGEL_SEED", "9" ]
    , ("seed", "8") :: small )
  ; ( "a flag turns an option of the file off"
    , [ "--profile"; "ox"; "--no-ox"; "7" ]
    , []
    , [ probability; "ox", "false"; "switches", {|["c"]|}; "test_cases", "7" ] )
  ; ( "a number after a flag without a value"
    , [ "--defer-shrink"; "--props"; "--ox"; "7" ]
    , []
    , [ "defer_shrink", "true"
      ; "ox", "true"
      ; "props", "true"
      ; "switches", {|["a", "b"]|}
      ; "test_cases", "7"
      ] )
  ; ( "empty variables"
    , []
    , List.map
        (fun name -> name, "")
        [ "HEGEL_SEED"
        ; "FUZZYCAML_BACKENDS"
        ; "FUZZYCAML_CONFIG"
        ; "FUZZYCAML_DATABASE"
        ; "FUZZYCAML_EXTRA"
        ; "FUZZYCAML_FEATURES"
        ; "FUZZYCAML_FORMS"
        ; "FUZZYCAML_PROFILE"
        ; "FUZZYCAML_REPLAY"
        ; "FUZZYCAML_SAVE"
        ; "FUZZYCAML_SWARM"
        ; "FUZZYCAML_SWARM_P"
        ; "FUZZYCAML_SWITCHES"
        ]
    , small )
  ]
;;

(* A value of the wrong type in a profile that is not used. *)
let wrong_type (key, value) =
  ( key ^ " = " ^ value
  , Printf.sprintf "[profiles.a]\n%s = %s\n" key value
  , []
  , "fuzzycaml.toml: profiles.a." ^ key ^ ": " )
;;

(* A file, arguments, and a part of the error message. *)
let refused =
  [ "unknown form", file, [ "--forms"; "nope" ], "unknown form nope"
  ; "unknown profile", file, [ "--profile"; "nope" ], "no profile nope"
  ; "probability", file, [ "--feature-probability"; "2" ], "from 0 to 1"
  ; "syntax error", "default =", [], "fuzzycaml.toml"
  ; "option outside of a profile", "seed = 3\n", [], "unknown key seed"
  ; ( "unknown key"
    , "[profiles.a]\nswitch = \"x\"\n"
    , []
    , "unknown key switch in profiles.a" )
  ; "profile with the name default", "[profiles.default]\n", [], "cannot have the name"
  ; "unknown parent", "[profiles.a]\nextends = \"ci\"\n", [], "no profile ci"
  ; ( "number that is too large"
    , "[profiles.a]\nseed = 99999999999999999999\n"
    , []
    , "profiles.a.seed: " )
  ; ( "no default profile"
    , "[profiles.a]\n"
    , [ "--profile"; "default" ]
    , "no default profile" )
  ; ( "circle"
    , "[profiles.a]\nextends = \"b\"\n[profiles.b]\nextends = \"a\"\n"
    , []
    , "a -> b -> a" )
  ; ( "circle through the default profile"
    , "default = \"b\"\n\
       [profiles.a]\n\
       extends = \"default\"\n\
       [profiles.b]\n\
       extends = \"a\"\n"
    , []
    , "b -> a -> b" )
  ; "default that is no text", "default = 3\n", [], "fuzzycaml.toml: default: "
  ; ( "wrong value that a flag overrides"
    , "default = \"a\"\n[profiles.a]\nseed = \"1\"\n"
    , [ "--seed"; "1" ]
    , "profiles.a.seed: " )
  ]
  @ List.map
      wrong_type
      [ "test_cases", {|"12"|}
      ; "test_cases", "-1"
      ; "ox", {|"true"|}
      ; "seed", {|"1"|}
      ; "switches", {|"a,b"|}
      ; "switches", {|[["a"]]|}
      ; "forms", {|["nope"]|}
      ; "feature_probability", "2.5"
      ; "extends", "3"
      ]
;;

(* What --print-config prints gives the same options when it is used as the file. Call it
   while [file] is still in place. *)
let read_back ~dir fuzzycaml =
  let _, printed = print_config ~dir fuzzycaml [ "--profile"; "cleared"; "--no-ox" ] in
  Files.write_file (Filename.concat dir "printed.toml") printed;
  let _, again = print_config ~dir fuzzycaml [ "--config"; "printed.toml" ] in
  if settings printed = [] || settings printed <> settings again
  then fail "read back" again
;;

(* [quick], the default profile, extends [common], which takes nothing from it. *)
let file_with_common =
  {|default = "quick"
[profiles.common]
switches = ["a"]
[profiles.quick]
extends = "common"
test_cases = 10
[profiles.plain]
seed = 1
|}
;;

(* Call it after [file_with_common] is written. *)
let check_common ~dir fuzzycaml =
  let switches = "switches = [\"a\"]" in
  List.iter
    (fun (args, expected) ->
       let _, output = print_config ~dir fuzzycaml args in
       if settings output <> expected then fail "default profile that extends" output)
    [ [], [ switches; "test_cases = 10" ]
    ; [ "--profile"; "common" ], [ switches ]
    ; [ "--profile"; "plain" ], [ "seed = 1"; switches; "test_cases = 10" ]
    ]
;;

(* The options that cannot be in the file. *)
let only_on_the_command_line =
  [ "config"
  ; "failure-blob"
  ; "help"
  ; "print-config"
  ; "profile"
  ; "sample"
  ; "shrink"
  ; "test-form"
  ]
;;

(* Every other option of --help is a key of the file. A table is a wrong value for all of
   them, so the message names the key, or says that it is unknown. An option that is missing
   from [all_settings] in bin/options.ml is not in --help, but it makes every run fail. *)
let check_keys ~dir ~write fuzzycaml =
  let _, help = run ~dir fuzzycaml [ "--help=plain" ] in
  let names =
    String.split_on_char '\n' help
    |> List.filter_map (fun line ->
      match String.split_on_char ' ' (String.trim line) with
      | option :: _ when String.starts_with ~prefix:"       --" line ->
        let name = List.hd (String.split_on_char '=' option) in
        let name = List.hd (String.split_on_char '[' name) in
        Some (String.sub name 2 (String.length name - 2))
      | _ -> None)
    |> List.filter (fun name ->
      not (List.mem name only_on_the_command_line || String.starts_with ~prefix:"no-" name))
  in
  if List.length names < 13 then fail "options of --help" help;
  List.iter
    (fun name ->
       let key = String.map (fun char -> if char = '-' then '_' else char) name in
       write (Printf.sprintf "[profiles.a]\n%s = {}\n" key);
       let _, output = print_config ~dir fuzzycaml [] in
       if not (Text.contains (one_line output) ("profiles.a." ^ key ^ ": "))
       then fail ("key for --" ^ name) output)
    names
;;

(* How often [word] is in [text]. *)
let count word text =
  let rec go from =
    match Text.find ~from text word with
    | None -> 0
    | Some i -> 1 + go (i + String.length word)
  in
  go 0
;;

(* Options that change the programs. --sample prints them and needs no compiler. *)
let check_samples ~dir fuzzycaml =
  let sample args =
    let status, output = run ~dir fuzzycaml ("--sample" :: args) in
    if status <> 0 then fail (String.concat " " ("--sample" :: args)) output;
    output
  in
  let expect name output is_right = if not is_right then fail name output in
  let programs = count "(* ---- *)" in
  let seed_1 = sample [ "--seed"; "1"; "3" ] in
  expect "number of programs" seed_1 (programs seed_1 = 3);
  expect "--seed 1 twice" seed_1 (sample [ "--seed"; "1"; "3" ] = seed_1);
  expect "another --seed" seed_1 (sample [ "--seed"; "2"; "3" ] <> seed_1);
  let forms = sample [ "--forms"; "recursive_module"; "--seed"; "1"; "3" ] in
  let each_has word output =
    String.split_on_char '\n' output
    |> List.fold_left
         (fun (missing, found) line ->
            if line = "(* ---- *)"
            then (if found then missing else missing + 1), false
            else missing, found || Text.contains line word)
         (0, false)
    |> fst
    |> ( = ) 0
  in
  expect "--forms" forms (each_has "module rec" forms);
  let only_loops = "(* features: loops *)" in
  let features args =
    sample (args @ [ "--allow-features"; "loops"; "--seed"; "1"; "5" ])
  in
  let allowed = features [ "--feature-probability"; "1" ] in
  expect "--allow-features" allowed (count only_loops allowed = 5);
  let none = features [ "--feature-probability"; "0" ] in
  expect "--feature-probability" none (count only_loops none = 0);
  let forced = features [ "--feature-probability"; "0"; "--force-features"; "loops" ] in
  expect "--force-features" forced (count only_loops forced = 5);
  (* This form is an error without OxCaml, so this also shows that --props includes --ox. *)
  let props =
    sample
      [ "--props"
      ; "--forms"
      ; "array_comprehension"
      ; "--allow-features"
      ; "arrayops,comprehensions"
      ; "--seed"
      ; "1"
      ; "1"
      ]
  in
  expect "--props" props (count "(* ==== erased *)" props = 1)
;;

(* Options for compilers and files, with a compiler that always crashes. *)
let check_run ~dir fuzzycaml =
  let compiler = Filename.concat dir "crash" in
  Files.write_file compiler "#!/bin/sh\necho 'Fatal error: fake' >&2\nexit 2\n";
  Unix.chmod compiler 0o755;
  let extra = List.map (fun name -> name ^ "/ocamlc=" ^ compiler) [ "a"; "b"; "c" ] in
  let run args =
    run
      ~dir
      fuzzycaml
      ([ "--extra-backends"; String.concat ";" extra; "--seed"; "1" ] @ args)
  in
  Sys.mkdir (Filename.concat dir "saved") 0o755;
  let status, output =
    run
      [ "--backends"
      ; "a/ocamlc,c/ocamlc"
      ; "--save"
      ; "saved"
      ; "--database"
      ; "db"
      ; "--defer-shrink"
      ; "5"
      ]
  in
  let files folder =
    let path = Filename.concat dir folder in
    if Sys.file_exists path then Array.to_list (Sys.readdir path) else []
  in
  let is_right =
    status <> 0
    && List.map
         (fun name -> count ("backend " ^ name ^ "/ocamlc: ") output)
         [ "a"; "b"; "c" ]
       = [ 1; 0; 1 ]
    && List.exists (String.starts_with ~prefix:"failure") (files "saved")
    && files "db" <> []
  in
  if not is_right then fail "--backends, --save and --database" output;
  List.iter
    (fun (args, message) ->
       let status, output = run args in
       if status = 0 || not (Text.contains (one_line output) message)
       then fail (String.concat " " args) output)
    [ [ "--backends"; "d/ocamlc" ], "no backend d/ocamlc"
    ; [ "--shrink" ], "--shrink needs --database"
    ; [ "--test-form"; "option_match" ], "no mode could test option_match"
    ]
;;

let () =
  let fuzzycaml =
    let path = Sys.argv.(1) in
    if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path
  in
  Files.with_temp_dir "options"
  @@ fun dir ->
  let write = Files.write_file (Filename.concat dir "fuzzycaml.toml") in
  write file;
  List.iter
    (fun (name, args, env, expected) ->
       let expected = List.map (fun (key, value) -> key ^ " = " ^ value) expected in
       let status, output = print_config ~env ~dir fuzzycaml args in
       if status <> 0 || settings output <> expected then fail name output)
    accepted;
  read_back ~dir fuzzycaml;
  write file_with_common;
  check_common ~dir fuzzycaml;
  List.iter
    (fun (name, file, args, message) ->
       write file;
       let status, output = print_config ~dir fuzzycaml args in
       if status = 0 || not (Text.contains (one_line output) message)
       then fail name output)
    refused;
  check_keys ~dir ~write fuzzycaml;
  (* An empty file, so that the runs do not use one of a parent directory. *)
  write "";
  check_samples ~dir fuzzycaml;
  check_run ~dir fuzzycaml;
  if !failed then exit 1
;;
