(* Without opam, FuzzyCaml finds no compilers, but it still works with --extra-backends. *)

let () =
  Unix.putenv "PATH" "/nonexistent";
  if Backend.discover ~switches:[] ~ox:false <> []
  then (
    print_endline "found compilers without opam";
    exit 1)
;;
