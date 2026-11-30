(* In props mode, generated code marks the parts that only some versions of the
   program keep with comments that each version's text is cut from. A part
   named [k] runs from [opening ^ k ^ "*)"] to [closing ^ k ^ "*)"]. *)
type kind =
  { opening : string
  ; closing : string
  }

(* A neutral wrapper's own code. *)
let wrapper_code = { opening = "(*{"; closing = "(*}" }
let zero_alloc_test = { opening = "(*["; closing = "(*]" }
let emi_region = { opening = "(*<"; closing = "(*>" }

(* Each prelude definition is marked with its name, so that each compiled
   version keeps only the definitions it uses. Compiling all of them costs as
   much as a small program. *)
let prelude_definition = { opening = "(*+"; closing = "(*-" }
let marker opening k = [%string "%{opening}%{k}*)"]
let mark kind k code = marker kind.opening k ^ code ^ marker kind.closing k
let wrapper = mark wrapper_code
let test = mark zero_alloc_test
let region = mark emi_region

let definition name code =
  mark
    prelude_definition
    name
    (if String.ends_with ~suffix:"\n" code then code else code ^ "\n")
;;

let definitions pairs =
  String.concat "" (List.map (fun (name, code) -> definition name code) pairs)
;;

let has kind source = Text.contains source kind.opening

(* A line that a program prints when one of its checks fails. *)
let failure = "!! "

let read_key s ~opening from =
  let start = from + String.length opening in
  let stop = Option.get (Text.find ~from:start s "*)") in
  String.sub s start (stop - start), stop + 2
;;

(* Replaces each part of [kind] with [by k], for the [k] that [keep] rejects. *)
let cut ?(by = Fun.const "") kind ~keep s =
  let { opening; closing } = kind in
  let rec go s from =
    match Text.find ~from s opening with
    | None -> s
    | Some i ->
      let k, after_marker = read_key s ~opening i in
      if keep k
      then go s after_marker
      else (
        let close = closing ^ k ^ "*)" in
        let j = Option.get (Text.find ~from:after_marker s close) + String.length close in
        let replacement = by k in
        go
          (String.sub s 0 i ^ replacement ^ String.sub s j (String.length s - j))
          (i + String.length replacement))
  in
  go s 0
;;

(* Each part of [kind], with its [k]. *)
let parts kind s =
  let { opening; closing } = kind in
  let rec go acc from =
    match Text.find ~from s opening with
    | None -> List.rev acc
    | Some i ->
      let k, start = read_key s ~opening i in
      let stop = Option.get (Text.find ~from:start s (closing ^ k ^ "*)")) in
      go ((k, String.sub s start (stop - start)) :: acc) stop
  in
  go [] 0
;;

(* Replaces each marker [opening ^ k ^ "*)"] with [by k]. *)
let relabel ~opening by s =
  let rec go s from =
    match Text.find ~from s opening with
    | None -> s
    | Some i ->
      let k, after_marker = read_key s ~opening i in
      let replacement = by k in
      go
        (String.sub s 0 i
         ^ replacement
         ^ String.sub s after_marker (String.length s - after_marker))
        (i + String.length replacement)
  in
  go s 0
;;

(* The source without the markers of [kind], keeping what they mark. *)
let strip kind s =
  relabel ~opening:kind.opening (Fun.const "") s
  |> relabel ~opening:kind.closing (Fun.const "")
;;

let without_wrappers = cut wrapper_code ~keep:(Fun.const false)

(* The source without markers, for reports. *)
let clean s =
  List.fold_left
    (fun s kind -> strip kind s)
    s
    [ wrapper_code; zero_alloc_test; emi_region ]
;;

let without_all words s = List.fold_left (fun s word -> Text.remove_all word s) s words
