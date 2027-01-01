(* [with_open_bin] ignores errors when it closes the file, so [f]'s output is flushed first. *)
let with_output path f =
  Out_channel.with_open_bin path (fun oc ->
    f oc;
    flush oc)
;;

let write_file path text = with_output path (fun oc -> output_string oc text)

exception Disk_full of string

external free_mb : string -> int = "fuzzycaml_free_mb" [@@noalloc]

(* A program that cannot write fails like one with a bug, or loses its output without an
   error. So this raises [Disk_full] before the disk is completely full. *)
let check_disk () =
  let dir = Filename.get_temp_dir_name () in
  let min_free_mb = 50 in
  if free_mb dir < min_free_mb
  then raise (Disk_full [%string "less than %{min_free_mb#Int} MB free in %{dir}"])
;;

(* Why [exn] means that the disk is full, if it does. *)
let disk_full = function
  | Disk_full reason -> Some reason
  | Sys_error reason when Text.contains reason "No space left on device" -> Some reason
  | Unix.Unix_error (ENOSPC, _, path) -> Some ("cannot write " ^ path)
  | _ -> None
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
