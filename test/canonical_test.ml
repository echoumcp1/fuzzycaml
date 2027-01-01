(* OxCaml assigns the fields of [{ r with ... }] in a copy of [r] if the record has 256 or more
   fields, also counting fields that take no space. The check must leave out these records. *)
open Ty

let () =
  let field ty index = { name = Printf.sprintf "f%d" index; ty; is_mutable = false } in
  let is_checked ~ints ~units =
    let fields =
      (field (Unboxed Int16_u) 0 :: List.init ints (fun i -> field Int (i + 1)))
      @ List.init units (fun i -> field Unboxed_unit (ints + i + 1))
    in
    Printer.canonical_check fields <> None
  in
  assert (is_checked ~ints:254 ~units:0);
  assert (not (is_checked ~ints:255 ~units:0));
  assert (is_checked ~ints:253 ~units:1);
  assert (not (is_checked ~ints:253 ~units:2))
;;
