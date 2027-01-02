(* The options of fuzzycaml. Each setting can come from a flag, an environment variable or
   fuzzycaml.toml, and the first of these that has it counts. *)
open! Cmdliner
module Toml = Config_file.Toml

type t =
  { test_cases : int option
  ; sample : bool
  ; shrink : bool
  ; defer_shrink : bool
  ; ox : bool
  ; no_ox : bool (* Something turns [ox] off, so --test-form tests only OCaml. *)
  ; props : bool
  ; seed : int option option (* [Some None] asks for a random seed. *)
  ; switches : string list
  ; backends : string list
  ; extra_backends : (string * string list) list
  ; forms : string list
  ; test_form : string option
  ; forced_features : string list
  ; allowed_features : string list
  ; feature_probability : float option
  ; database : string option
  ; save : string option
  ; failure_blob : string option
  ; print_config : bool
  ; config : Config_file.t option
  ; settings : Config_file.settings (* What --print-config prints. *)
  }

(* The values of a setting. [of_toml] raises [Toml.Type_error] for a wrong value. *)
type 'a kind =
  { conv : 'a Arg.conv
  ; to_toml : 'a -> Toml.t
  ; of_toml : Toml.t -> 'a
  }

let boolean =
  { conv = Arg.bool
  ; to_toml = Toml.boolean
  ; of_toml = (fun value -> Toml.get_boolean value)
  }
;;

(* [get] and [make] convert between TOML and the text that [conv] reads and prints. *)
let kind conv ~(get : Toml.t -> string) ~make =
  { conv
  ; to_toml = (fun value -> make (Format.asprintf "%a" (Arg.Conv.pp conv) value))
  ; of_toml =
      (fun value ->
        match Arg.Conv.parser conv (get value) with
        | Ok value -> value
        | Error message -> raise (Toml.Type_error message))
  }
;;

let string conv = kind conv ~get:(fun value -> Toml.get_string value) ~make:Toml.string
let folder = string Arg.string

let list ?sep item =
  let { to_toml; of_toml; _ } = string item in
  { conv = Arg.list ?sep item
  ; to_toml = (fun items -> Toml.array (List.map to_toml items))
  ; of_toml = Toml.get_array of_toml
  }
;;

let count =
  let parser text =
    match int_of_string_opt text with
    | Some number when number >= 0 -> Ok number
    | _ -> Error ("expected a number of programs, got " ^ text)
  in
  let conv = Arg.Conv.make ~docv:"N" ~parser ~pp:Format.pp_print_int () in
  kind conv ~get:(fun value -> Toml.get_integer value) ~make:Toml.integer
;;

(* Hegel accepts seeds of 64 bits. One that does not fit in an [int] loses its highest bit,
   as in Hegel. *)
let seed_or_none =
  let parser text =
    match text, int_of_string_opt text, Int64.of_string_opt ("0u" ^ text) with
    | "none", _, _ -> Ok None
    | _, Some seed, _ -> Ok (Some seed)
    | _, None, Some seed -> Ok (Some (Int64.to_int seed))
    | _, None, None ->
      Error ("expected an integer of at most 64 bits or none, got " ^ text)
  in
  let print ppf seed =
    Format.pp_print_string ppf (Option.fold ~none:"none" ~some:string_of_int seed)
  in
  kind
    (Arg.Conv.make ~docv:"N" ~parser ~pp:print ())
    ~get:(function
      | TomlString "none" -> "none"
      | value -> Toml.get_integer value)
    ~make:(function
      | "none" -> Toml.string "none"
      | seed -> Toml.integer seed)
;;

let probability =
  let parser text =
    match float_of_string_opt text with
    | Some number when number >= 0. && number <= 1. -> Ok number
    | _ -> Error ("expected a number from 0 to 1, got " ^ text)
  in
  (* Uses as many digits as it takes to read the same number again. *)
  let print ppf number =
    let text digits = Printf.sprintf "%.*g" digits number in
    let is_exact digits = float_of_string (text digits) = number in
    Format.pp_print_string ppf (text (List.find is_exact [ 15; 16; 17 ]))
  in
  kind
    (Arg.Conv.make ~docv:"P" ~parser ~pp:print ())
    ~get:(fun value -> Toml.get_float value)
    ~make:Toml.float
;;

let name_of what known =
  let parser name =
    if List.mem name known
    then Ok name
    else
      Error
        (Printf.sprintf
           "unknown %s %s. The %ss are: %s"
           what
           name
           what
           (String.concat ", " known))
  in
  Arg.Conv.make ~docv:(String.uppercase_ascii what) ~parser ~pp:Format.pp_print_string ()
;;

let extra_backend =
  let parser text =
    match String.index_opt text '=' with
    | None -> Error ("expected NAME=COMMAND, got " ^ text)
    | Some i ->
      let command = String.sub text (i + 1) (String.length text - i - 1) in
      (match Text.split_nonempty ' ' command with
       | [] -> Error ("no command in " ^ text)
       | argv -> Ok (String.sub text 0 i, argv))
  in
  let print ppf (name, argv) = Format.fprintf ppf "%s=%s" name (String.concat " " argv) in
  Arg.Conv.make ~docv:"NAME=COMMAND" ~parser ~pp:print ()
;;

(* An option that can also be in fuzzycaml.toml. *)
type 'a setting =
  { key : string
  ; kind : 'a kind
  ; from_command_line : 'a option Term.t
  }

let flag_name key = String.map (fun char -> if char = '_' then '-' else char) key

let setting ?env key kind ~docv ~doc =
  let env = Option.map (fun name -> Cmd.Env.info name) env in
  let about = Arg.info [ flag_name key ] ~docv ?env ~doc in
  { key; kind; from_command_line = Arg.(value (opt (some kind.conv) None about)) }
;;

(* The flags --KEY and --no-KEY. The last one on the command line counts. *)
let boolean_setting key ~doc =
  let name = flag_name key in
  let no_doc = Printf.sprintf "Turn $(b,--%s) off if $(b,fuzzycaml.toml) sets it." name in
  let flags =
    Arg.(
      value
      & vflag_all
          []
          [ true, info [ name ] ~doc; false, info [ "no-" ^ name ] ~doc:no_doc ])
  in
  let last flags = List.nth_opt (List.rev flags) 0 in
  { key; kind = boolean; from_command_line = Term.map last flags }
;;

(* A flag that is not in fuzzycaml.toml. [flag_all] also accepts it twice, as [vflag_all]
   does for the others. *)
let flag name ~doc = Term.map (( <> ) []) Arg.(value & flag_all & info [ name ] ~doc)

let test_cases =
  { key = "test_cases"
  ; kind = count
  ; from_command_line =
      Arg.(
        value
        & pos 0 (some count.conv) None
        & info
            []
            ~docv:"TEST_CASES"
            ~doc:"How many programs to test. The default is 200, or 5 with $(b,--sample).")
  }
;;

let ox =
  boolean_setting
    "ox"
    ~doc:
      "Generate OxCaml-only features, and test only OxCaml compilers (those with \
       flambda2)."
;;

let props =
  boolean_setting
    "props"
    ~doc:
      "Compile several versions of each program, which have to print the same. This \
       includes $(b,--ox)."
;;

let defer_shrink =
  boolean_setting
    "defer_shrink"
    ~doc:"Store a failure in the database without shrinking it."
;;

let seed =
  setting
    "seed"
    seed_or_none
    ~env:"HEGEL_SEED"
    ~docv:"N"
    ~doc:
      "Generate the same programs as another run with the seed $(docv). With $(b,none), \
       every run has a new seed."
;;

let switches =
  setting
    "switches"
    (list Arg.string)
    ~env:"FUZZYCAML_SWITCHES"
    ~docv:"SWITCHES"
    ~doc:"Test only the compilers of these opam switches, in this order."
;;

let backends =
  setting
    "backends"
    (list Arg.string)
    ~env:"FUZZYCAML_BACKENDS"
    ~docv:"BACKENDS"
    ~doc:
      "Use only these backends. Their names are in the $(b,backend) lines that fuzzycaml \
       prints at the start."
;;

let extra_backends =
  setting
    "extra_backends"
    (list ~sep:';' extra_backend)
    ~env:"FUZZYCAML_EXTRA"
    ~docv:"NAME=COMMAND;..."
    ~doc:"Add backends. A command is a compiler with its flags."
;;

let forms =
  setting
    "forms"
    (list (name_of "form" Config.all_forms))
    ~env:"FUZZYCAML_FORMS"
    ~docv:"FORMS"
    ~doc:
      "Test only programs that contain all of these forms. Other programs are skipped \
       before they are compiled."
;;

let forced_features =
  setting
    "force_features"
    (list (name_of "feature" Config.all_features))
    ~env:"FUZZYCAML_FEATURES"
    ~docv:"FEATURES"
    ~doc:
      "Enable these features in every program. A program can still have none of the \
       forms of a feature. $(b,--forms) requires a form."
;;

let allowed_features =
  setting
    "allow_features"
    (list (name_of "feature" Config.all_features))
    ~env:"FUZZYCAML_SWARM"
    ~docv:"FEATURES"
    ~doc:"Choose the features of each program only from this list."
;;

let feature_probability =
  setting
    "feature_probability"
    probability
    ~env:"FUZZYCAML_SWARM_P"
    ~docv:"P"
    ~doc:"Enable each feature with this probability. The default is 0.5."
;;

let database =
  setting
    "database"
    folder
    ~env:"FUZZYCAML_DATABASE"
    ~docv:"DIR"
    ~doc:"Save failures in $(docv). Later runs first replay the saved failures."
;;

let save =
  setting
    "save"
    folder
    ~env:"FUZZYCAML_SAVE"
    ~docv:"DIR"
    ~doc:
      "Write the programs that were rejected or that timed out to $(docv), and a bash \
       script that repeats the reported failure. Shrinking can find other kinds of \
       failures, and the first one of each kind gets a script too. Creates $(docv) if it \
       does not exist."
;;

type any_setting = Any : 'a setting -> any_setting

(* All settings have to be in this list. [term] fails for one that is not. *)
let all_settings =
  [ Any test_cases
  ; Any ox
  ; Any props
  ; Any defer_shrink
  ; Any seed
  ; Any switches
  ; Any backends
  ; Any extra_backends
  ; Any forms
  ; Any forced_features
  ; Any allowed_features
  ; Any feature_probability
  ; Any database
  ; Any save
  ]
;;

(* The settings that are flags or environment variables. *)
let command_line : Config_file.settings Term.t =
  let add (Any { key; kind; from_command_line }) rest =
    let cons value rest =
      match value with
      | Some value -> (key, kind.to_toml value) :: rest
      | None -> rest
    in
    Term.(const cons $ from_command_line $ rest)
  in
  List.fold_right add all_settings (Term.const [])
;;

let config =
  let path =
    Arg.(
      value
      & opt (some non_dir_file) None
      & info
          [ "config" ]
          ~docv:"FILE"
          ~env:(Cmd.Env.info "FUZZYCAML_CONFIG")
          ~doc:
            "Read the settings from $(docv). Without this, $(tool) uses the closest \
             $(b,fuzzycaml.toml) in the working directory and the directories above it.")
  in
  let profile =
    Arg.(
      value
      & opt (some Arg.string) None
      & info
          [ "profile" ]
          ~docv:"NAME"
          ~env:(Cmd.Env.info "FUZZYCAML_PROFILE")
          ~doc:"Use the profile $(docv) of $(b,fuzzycaml.toml) instead of its default.")
  in
  let checks =
    List.map
      (fun (Any { key; kind; _ }) -> key, fun value -> ignore (kind.of_toml value))
      all_settings
  in
  let load path profile =
    match if path = None then Config_file.find () else path with
    | None when profile <> None -> Error (`Msg "--profile needs a fuzzycaml.toml")
    | None -> Ok None
    | Some path ->
      (match Config_file.load ~checks ~path ~profile with
       | config -> Ok (Some config)
       | exception Config_file.Invalid message -> Error (`Msg message))
  in
  Term.(term_result (const load $ path $ profile))
;;

let term =
  let open Term.Syntax in
  let+ command_line
  and+ config
  and+ sample =
    flag
      "sample"
      ~doc:
        "Print generated programs without testing them, separated by $(b,(* ---- *\\))."
  and+ shrink =
    flag
      "shrink"
      ~doc:
        "Shrink the failure that an earlier run with $(b,--defer-shrink) stored in the \
         database. Use the same binary and the same settings as that run."
  and+ failure_blob =
    Arg.(
      value
      & opt (some Arg.string) None
      & info
          [ "failure-blob" ]
          ~docv:"BLOB"
          ~env:(Cmd.Env.info "FUZZYCAML_REPLAY")
          ~doc:
            "Replay the failure from the $(b,rerun with) line of a report, without \
             shrinking it.")
  and+ test_form =
    Arg.(
      value
      & opt (some (name_of "form" Config.all_forms)) None
      & info
          [ "test-form" ]
          ~docv:"FORM"
          ~doc:
            "Test the generator instead of the compilers: in each mode that supports \
             $(docv), count how many programs with this form are valid, how many run it, \
             and how often the output changes if the result of the form is wrong. Each \
             mode uses the first $(b,ocamlc) of $(b,--switches). $(b,--ox), $(b,--no-ox) \
             or $(b,--props) selects one mode. TEST_CASES is the number of programs for \
             each mode, 30 by default. The exit status is 1 if a program is rejected, if \
             no program of a mode runs the form, or if no mode has a compiler.")
  and+ print_config =
    flag
      "print-config"
      ~doc:"Print the settings of this run as a fuzzycaml.toml, and exit."
  in
  let settings =
    let inherited =
      Option.fold ~none:[] ~some:(fun file -> file.Config_file.settings) config
    in
    Config_file.override command_line inherited
  in
  let get { key; kind; _ } =
    assert (List.exists (fun (Any setting) -> setting.key = key) all_settings);
    Option.map kind.of_toml (List.assoc_opt key settings)
  in
  let is_on setting = get setting = Some true in
  let list setting = Option.value (get setting) ~default:[] in
  (* An empty name clears the one of the file, as an empty list does. *)
  let folder setting =
    Option.bind (get setting) (fun dir -> if dir = "" then None else Some dir)
  in
  { test_cases = get test_cases
  ; sample
  ; shrink
  ; defer_shrink = is_on defer_shrink
  ; ox = is_on ox || is_on props
  ; no_ox = get ox = Some false && not (is_on props)
  ; props = is_on props
  ; seed = get seed
  ; switches = list switches
  ; backends = list backends
  ; extra_backends = list extra_backends
  ; forms = list forms
  ; test_form
  ; forced_features = list forced_features
  ; allowed_features = list allowed_features
  ; feature_probability = get feature_probability
  ; database = folder database
  ; save = folder save
  ; failure_blob
  ; print_config
  ; config
  ; settings
  }
;;
