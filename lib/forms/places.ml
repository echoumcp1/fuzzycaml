(* For --test-form: marks the places where the tested form gives a result, and makes versions
   of the program that tell which places run, or that change the result of one place. *)
open Ctx

(* Markers that are not in the code of a place, so that checks on the text of a form do not
   see what the versions add. *)
let place = { Markers.opening = "(*?"; closing = "(*/" }

(* The code before and after each place that changes its result. A type without a printer has
   none, because the program cannot tell if the result has changed. *)
let changes : (string, string * string) Hashtbl.t = Hashtbl.create 16
let start_program () = Hashtbl.reset changes

(* The program drops functions that nothing uses, but these versions can need them. *)
let code_of_changes () =
  Hashtbl.fold (fun _ (before, after) code -> before ^ after ^ code) changes ""
;;

(* Some numbers give the same value again, and a type with one value has no other. So the
   program compares the values, and reports when it really uses another one.

   The functions that [depend_on] and the printers call do not accept a local result. So
   another value replaces a local result as a whole, and [Reader] compares the two. The new
   value is not local, but it can be used in place of a local one. *)
let change ctx ~is_local ty =
  let result = fresh ctx "result" in
  let changed = fresh ctx "changed" in
  let number = fresh ctx "number" in
  let mode = if is_local then Config.local_mode () else "" in
  let equal, show =
    if is_local
    then "Stdlib.Int.equal", Reader.read ctx ty
    else
      "Stdlib.String.equal", fun value -> [%string "%{Printer.short_printer ty} %{value}"]
  in
  let changed_result =
    if is_local
    then Dependency.from_number ctx number ty
    else Dependency.depend_on ctx number ty result
  in
  let try_number n =
    let other = [%string "(%{changed} %{n#Int})"] in
    [%string
      "if not (%{equal} (%{show other}) (%{show result})) then (form_changed (); \
       %{other}) else "]
  in
  ( [%string "(let %{result} : %{ty#Ty}%{mode} = "]
  , [%string
      " in let %{changed} (%{number} : int) : %{ty#Ty} = %{changed_result} in \
       %{try_number 1}%{try_number 2}%{try_number 3}%{result})"] )
;;

let starts_with_tested_form code =
  String.starts_with ~prefix:Form.opening code
  && List.mem (fst (Markers.read_key code ~opening:Form.opening 0)) !Form.tested
;;

let mark ?(is_local = false) ctx ty code =
  if starts_with_tested_form code
  then (
    let key = fresh ctx "place" in
    if Printer.shows ty then Hashtbl.replace changes key (change ctx ~is_local ty);
    Markers.mark place key code)
  else code
;;

(* For top-level items without a single result. This only tells if they run. *)
let mark_items ctx name items =
  if List.mem name !Form.tested
  then (
    let marked = Markers.mark place (fresh ctx "place") (Form.mark name "()") in
    [%string "%{items}let () = %{marked}\n"])
  else Form.mark name items
;;

(* The name of each tested form in the program, and whether it has a place there. --test-form
   cannot see a form without one. *)
let uses source =
  let rec go uses ~after from =
    match Text.find ~from source Form.opening with
    | None -> uses
    | Some start ->
      let name, stop = Markers.read_key source ~opening:Form.opening start in
      let before = String.sub source after (start - after) in
      (* The marker of a place is directly before the form. *)
      let has_place =
        match String.rindex_opt before '(' with
        | None -> false
        | Some i ->
          let comment = String.sub before i (String.length before - i) in
          String.starts_with ~prefix:place.opening comment
          && Text.find comment "*)" = Some (String.length comment - 2)
      in
      go ((name, has_place) :: uses) ~after:stop stop
  in
  go [] ~after:0 0
;;

let replace_markers source ~before ~after =
  source
  |> Markers.relabel ~opening:place.opening before
  |> Markers.relabel ~opening:place.closing after
;;

let ran_prefix = "form ran at "

(* This version prints the name of each place that runs to stderr. *)
let telling source =
  [%string
    {|let form_places : (string, unit) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 16
let[@inline never] form_ran place =
  if not (Stdlib.Hashtbl.mem form_places place)
  then (
    Stdlib.Hashtbl.add form_places place ();
    Stdlib.prerr_endline ("%{ran_prefix}" ^ place))
|}]
  ^ replace_markers
      source
      ~before:(fun key -> [%string "(form_ran \"%{key}\"; "])
      ~after:(Fun.const ")")
;;

let that_ran stderr =
  String.split_on_char '\n' stderr
  |> List.filter_map (fun line ->
    if String.starts_with ~prefix:ran_prefix line
    then (
      let start = String.length ran_prefix in
      Some (String.sub line start (String.length line - start)))
    else None)
;;

let can_change key = Hashtbl.mem changes key
let changed_line = "form result changed"

let with_changed_result source key =
  let before, after = Hashtbl.find changes key in
  let only text other = if other = key then text else "" in
  [%string
    {|let form_has_changed = Stdlib.ref false
let[@inline never] form_changed () =
  if not (Stdlib.( ! ) form_has_changed)
  then (
    Stdlib.( := ) form_has_changed true;
    Stdlib.prerr_endline "%{changed_line}")
|}]
  ^ replace_markers source ~before:(only before) ~after:(only after)
;;

let has_changed stderr = List.mem changed_line (String.split_on_char '\n' stderr)
