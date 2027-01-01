let write_file path text =
  Out_channel.with_open_bin path (fun oc -> output_string oc text)
;;

let rec make_dir dir =
  if not (Sys.file_exists dir)
  then (
    make_dir (Filename.dirname dir);
    (* Another fuzzer can create it at the same time. *)
    try Sys.mkdir dir 0o755 with
    | Sys_error _ when Sys.file_exists dir -> ())
;;

(* Creates [dir] if it does not exist. Raises [Sys_error] if no file can be written there. *)
let make_writable_dir dir =
  make_dir dir;
  Sys.remove (Filename.temp_file ~temp_dir:dir "fuzzycaml" "")
;;

(* Runs [f] on a new temporary directory, which is removed afterwards. *)
let with_temp_dir suffix f =
  let dir = Filename.temp_dir "fuzzycaml" suffix in
  Fun.protect
    ~finally:(fun () -> ignore (Sys.command (Filename.quote_command "rm" [ "-rf"; dir ])))
    (fun () -> f dir)
;;
