(* Reads fuzzycaml.toml: an optional [default], which names a profile, and one
   [profiles.NAME] table of settings for each profile. A profile takes the settings that it
   does not have from the profile in [extends], or else from the default profile. *)

(* Numbers stay as they are written, so that none is rounded, and one that is too large is
   reported with its key. *)
module Number = struct
  type int = string
  type float = string

  let int_of_string = Fun.id
  let int_to_string = Fun.id
  let float_of_string = Fun.id
  let float_to_string = Fun.id
  let int_of_float = Fun.id
  let float_of_int = Fun.id
  let int_of_boolean = string_of_bool
  let int_to_boolean = bool_of_string
  let float_of_boolean = string_of_bool
  let float_to_boolean = bool_of_string
end

module Toml = Otoml.Base.Make (Number) (Otoml.Base.StringDate)

type settings = (string * Toml.t) list

type t =
  { path : string
  ; profile : string option
  ; settings : settings
  }

exception Invalid of string

let invalid path message = raise (Invalid (Printf.sprintf "%s: %s" path message))

(* All settings of [first], and those of [second] that [first] does not have. *)
let override first second =
  first @ List.filter (fun (key, _) -> not (List.mem_assoc key first)) second
;;

(* The closest fuzzycaml.toml in the working directory and the directories above it. *)
let find () =
  let rec search dir =
    let path = Filename.concat dir "fuzzycaml.toml" in
    let parent = Filename.dirname dir in
    if Sys.file_exists path && not (Sys.is_directory path)
    then Some path
    else if parent = dir
    then None
    else search parent
  in
  search (Sys.getcwd ())
;;

(* Applies [get], which raises [Toml.Type_error] for a wrong value. *)
let read path ~key get value =
  try get value with
  | Toml.Type_error message -> invalid path (Printf.sprintf "%s: %s" key message)
;;

let check_keys path ~where ~known entries =
  List.iter
    (fun (key, _) ->
       if not (List.mem key known)
       then
         invalid
           path
           (Printf.sprintf
              "unknown key %s in %s. The keys are: %s"
              key
              where
              (String.concat ", " known)))
    entries
;;

let parse path =
  match Toml.Parser.from_file_result path with
  | Ok toml -> Toml.get_table toml
  | Error message -> invalid path message
;;

(* The profiles of [file] with their settings. [checks] has the keys of the settings, each
   with a function that raises [Toml.Type_error] for a wrong value. *)
let read_profiles path ~checks file =
  let checks = ("extends", fun value -> ignore (Toml.get_string value)) :: checks in
  let read_profile (name, table) =
    if name = "default"
    then
      invalid
        path
        "a profile cannot have the name default. Choose the default profile with default \
         = \"NAME\"";
    let where = "profiles." ^ name in
    let settings = read path ~key:where Toml.get_table table in
    check_keys path ~where ~known:(List.map fst checks) settings;
    List.iter
      (fun (key, value) ->
         read path ~key:(where ^ "." ^ key) (List.assoc key checks) value)
      settings;
    name, settings
  in
  match List.assoc_opt "profiles" file with
  | None -> []
  | Some table -> List.map read_profile (read path ~key:"profiles" Toml.get_table table)
;;

(* The settings of [profile], or of the default profile. All profiles are checked, so that a
   mistake in one shows before it is used. *)
let load ~checks ~path ~profile =
  let file = parse path in
  check_keys
    path
    ~where:"the file, outside of [profiles.NAME]"
    ~known:[ "default"; "profiles" ]
    file;
  let profiles = read_profiles path ~checks file in
  let default =
    Option.map
      (read path ~key:"default" (fun value -> Toml.get_string value))
      (List.assoc_opt "default" file)
  in
  let resolve name =
    match default with
    | Some default when name = "default" -> default
    | None when name = "default" ->
      invalid path "there is no default profile. Choose one with default = \"NAME\""
    | _ -> name
  in
  let settings_of name =
    match List.assoc_opt name profiles with
    | Some settings -> settings
    | None -> invalid path ("no profile " ^ name)
  in
  (* [name], the profile that it extends, the one that this profile extends, and so on. *)
  let rec chain ?(extended_by = []) name =
    let names = extended_by @ [ name ] in
    if List.mem name extended_by
    then invalid path ("the profiles extend each other: " ^ String.concat " -> " names);
    match List.assoc_opt "extends" (settings_of name) with
    | None -> names
    | Some parent -> chain ~extended_by:names (resolve (Toml.get_string parent))
  in
  let default_chain = Option.fold ~none:[] ~some:(fun name -> chain name) default in
  (* A profile that the default profile extends takes nothing from the default profile. *)
  let full_chain name =
    let names = chain name in
    if List.exists (fun name -> List.mem name default_chain) names
    then names
    else names @ default_chain
  in
  List.iter (fun (name, _) -> ignore (chain name)) profiles;
  let profile =
    match profile with
    | None -> default
    | Some name -> Some (resolve name)
  in
  let settings =
    Option.fold ~none:[] ~some:full_chain profile
    |> List.map settings_of
    |> List.fold_left override []
    |> List.remove_assoc "extends"
  in
  { path; profile; settings }
;;

let describe { path; profile; _ } =
  match profile with
  | Some profile -> Printf.sprintf "settings from %s, profile %s" path profile
  | None -> Printf.sprintf "settings from %s, no profile" path
;;

(* A fuzzycaml.toml whose default profile has these settings. *)
let print config settings =
  let profile = Option.bind config (fun config -> config.profile) in
  let name = Option.value profile ~default:"main" in
  let comment =
    Option.fold ~none:"" ~some:(fun config -> "# " ^ describe config ^ "\n") config
  in
  let toml =
    Toml.table
      [ "default", Toml.string name
      ; "profiles", Toml.table [ name, Toml.table settings ]
      ]
  in
  print_string
    (comment ^ Toml.Printer.to_string ~indent_width:0 ~collapse_tables:true toml)
;;
