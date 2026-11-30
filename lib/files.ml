let write_file path text =
  Out_channel.with_open_bin path (fun oc -> output_string oc text)
;;

(* Runs [f] on a new temporary directory, which is removed afterwards. *)
let with_temp_dir suffix f =
  let dir = Filename.temp_dir "fuzzycaml" suffix in
  Fun.protect
    ~finally:(fun () -> ignore (Sys.command (Filename.quote_command "rm" [ "-rf"; dir ])))
    (fun () -> f dir)
;;
