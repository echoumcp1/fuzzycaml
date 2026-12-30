let occurs_at s i sub =
  let n = String.length sub in
  let rec go j = j = n || (s.[i + j] = sub.[j] && go (j + 1)) in
  i + n <= String.length s && go 0
;;

let find ?(from = 0) s sub =
  let rec go i =
    if i + String.length sub > String.length s
    then None
    else if occurs_at s i sub
    then Some i
    else go (i + 1)
  in
  go from
;;

let contains s sub = find s sub <> None

let replace_all sub ~by s =
  let b = Buffer.create (String.length s) in
  let i = ref 0 in
  while !i < String.length s do
    if occurs_at s !i sub
    then (
      Buffer.add_string b by;
      i := !i + String.length sub)
    else (
      Buffer.add_char b s.[!i];
      incr i)
  done;
  Buffer.contents b
;;

let remove_all sub s = replace_all sub ~by:"" s

let is_alphanumeric = function
  | '0' .. '9' | 'a' .. 'z' | 'A' .. 'Z' -> true
  | _ -> false
;;

(* Whether [s] contains [word] with no letter or digit on either side. *)
let mentions s word =
  let n = String.length word in
  let rec go from =
    match find ~from s word with
    | None -> false
    | Some i ->
      ((i = 0 || not (is_alphanumeric s.[i - 1]))
       && (i + n = String.length s || not (is_alphanumeric s.[i + n])))
      || go (i + 1)
  in
  go 0
;;

(* The pieces of [s] between [sep]s, without the empty ones. *)
let split_nonempty sep s = String.split_on_char sep s |> List.filter (( <> ) "")

(* [s] with each byte that is not valid UTF-8 written as an OCaml escape, such
   as \150. *)
let escape_invalid_utf_8 s =
  let b = Buffer.create (String.length s) in
  let rec go i =
    if i < String.length s
    then (
      let decoded = String.get_utf_8_uchar s i in
      let length = Uchar.utf_decode_length decoded in
      let bytes = String.sub s i length in
      Buffer.add_string
        b
        (if Uchar.utf_decode_is_valid decoded then bytes else String.escaped bytes);
      go (i + length))
  in
  go 0;
  Buffer.contents b
;;
