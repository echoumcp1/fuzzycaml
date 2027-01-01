open Ty

let rec printer = function
  | Int -> "string_of_int"
  | Bool -> "string_of_bool"
  | Float -> "show_float"
  | Char -> "Char.escaped"
  | Int64 -> "Int64.to_string"
  | String -> "show_string"
  | List t -> [%string "(show_list %{printer t})"]
  | Option t -> [%string "(show_option %{printer t})"]
  | Pair (a, b) -> [%string "(show_pair %{printer a} %{printer b})"]
  | Arrow _ -> {|(fun _ -> "<fun>")|}
  | Array t when not (restricted t) ->
    [%string
      {|(fun a -> "[|" ^ String.concat "; " (Array.to_list (Array.map %{printer t} a)) ^ "|]")|}]
  | Array t ->
    [%string
      {|(fun a -> "[|" ^ String.concat "; " (List.init (array_length a) (fun i -> %{printer t} (array_get a i))) ^ "|]")|}]
  | Unboxed_bool ->
    [%string
      {|(function %{Config.unboxed_bool true} -> "true" | %{Config.unboxed_bool false} -> "false")|}]
  | Unboxed_unit -> [%string {|(fun %{Config.unboxed_unit ()} -> "()")|}]
  | Unboxed_tuple ts ->
    let xs = List.mapi (fun i _ -> "x" ^ string_of_int i) ts in
    let shown =
      String.concat
        {| ^ ", " ^ |}
        (List.map2 (fun x t -> [%string "%{printer t} %{x}"]) xs ts)
    in
    let pattern = Config.unboxed_tuple xs in
    [%string {|(fun %{pattern} -> "#(" ^ %{shown} ^ ")")|}]
  | Named i -> [%string "show_t%{i#Int}"]
  | t when is_num t ->
    if is_float t
    then [%string {|(fun (x : %{t#Ty}) -> show_float %{convert t Float "x"})|}]
    else [%string {|(fun (x : %{t#Ty}) -> Int64.to_string %{convert t Int64 "x"})|}]
  | Or_null t ->
    let null = Config.null_constructor () in
    let this = Config.this_constructor () in
    [%string
      {|(function %{null} -> "Null" | %{this} v -> "This (" ^ %{printer t} v ^ ")")|}]
  | _ -> {|(fun _ -> "<unprintable>")|}
;;

(* The program defines each of these functions once, under a name that belongs to its
   type. *)
type named_functions =
  { prefix : string
  ; mutable names : (ty * string) list
  }

let name_for functions ty =
  match List.assoc_opt ty functions.names with
  | Some name -> name
  | None ->
    let name = [%string "%{functions.prefix}%{List.length functions.names#Int}"] in
    functions.names <- (ty, name) :: functions.names;
    name
;;

let printers = { prefix = "show_a"; names = [] }
let observers = { prefix = "seen_"; names = [] }

(* The same function as [printer], but the text is short. *)
let rec short_printer = function
  | (Int | Bool | Float | Char | Int64 | String | Named _) as ty -> printer ty
  | List t -> [%string "(show_list %{short_printer t})"]
  | Option t -> [%string "(show_option %{short_printer t})"]
  | Pair (a, b) -> [%string "(show_pair %{short_printer a} %{short_printer b})"]
  | ty -> name_for printers ty
;;

(* An int that depends on [value]. Its lowest bit often decides a branch. [Hashtbl.hash] is
   even for both "true" and "false", so a bool gives 1 or 0. *)
let hash ty value =
  match ty with
  | Bool -> [%string "Bool.to_int %{value}"]
  | Unboxed_bool ->
    [%string
      "(match %{value} with %{Config.unboxed_bool true} -> 1 | %{Config.unboxed_bool \
       false} -> 0)"]
  | _ -> [%string "Hashtbl.hash (%{short_printer ty} %{value})"]
;;

(* Code that shows its value to [track]. A polymorphic function such as [seen] cannot take
   an unboxed value, so each unboxed type has its own function. *)
let observed ty code =
  if restricted ty
  then [%string "(%{name_for observers ty} %{code})"]
  else [%string "(seen %{short_printer ty} %{code})"]
;;

(* The definitions that the program uses, each with its name. Writing an observer can add a
   printer to the list, so [printers] is read last. An observer calls a printer, so the
   printers come first in the program. *)
let definitions () =
  let observers =
    List.map
      (fun (ty, name) ->
         ( [ name ]
         , [%string
             "let[@inline never] %{name} (value : %{ty#Ty}) = track (%{short_printer ty} \
              value); value\n"] ))
      observers.names
  in
  let printers =
    List.map
      (fun (ty, name) ->
         [ name ], [%string "let[@inline never] %{name} = %{printer ty}\n"])
      printers.names
  in
  printers @ observers
;;

(* Whether the text that [printer] makes depends on the value. *)
let rec shows = function
  | Arrow _ | Unboxed_unit -> false
  | Int | Bool | Float | Char | Int64 | String | Num _ | Unboxed _ | Unboxed_bool -> true
  | List _ | Option _ | Or_null _ | Array _ | Named _ -> true
  | Pair (first, second) -> shows first || shows second
  | Unboxed_tuple component_tys -> List.exists shows component_tys
;;

(* An int8#, int16# or int32# field takes a whole word, sign extended when the
   record is built at run time and zero extended in static data. Assignment
   writes only the low bytes, so only immutable fields are checked. For a record of
   [max_young_words] fields or more, [{ r with ... }] copies [r] and assigns the new
   fields, so such a record is not checked. Bytecode and the erased version box these
   fields. *)
let canonical_check fields =
  let multiword = function
    | Unboxed_tuple _ -> true
    | Named j -> !Declared.unboxed_records.(j)
    | _ -> false
  in
  let flat = function
    | Unboxed _ | Unboxed_bool -> true
    | _ -> false
  in
  let check word { name; ty; is_mutable } =
    let field = "v." ^ name in
    match ty with
    | (Unboxed Int8_u | Unboxed Int16_u | Unboxed Int32_u) when not is_mutable ->
      let mask = Printf.sprintf "0x%Xn" ((1 lsl width ty) - 1) in
      let as_int64 = convert ty Int64 field in
      Some
        [%string
          "(let w = Obj.raw_field o %{word#Int} and n = Int64.to_nativeint %{as_int64} \
           in w = n || w = Nativeint.logand n %{mask})"]
    | Unboxed_bool when not is_mutable ->
      Some
        [%string
          "Obj.raw_field o %{word#Int} = (match %{field} with #true -> 1n | #false -> 0n)"]
    | _ -> None
  in
  let stored = List.filter (fun field -> field.ty <> Unboxed_unit) fields in
  if
    !Config.erase
    || List.length fields >= max_young_words
    || List.exists (fun field -> multiword field.ty) fields
  then None
  else (
    (* A mixed record stores its value fields first. *)
    let flats, values = List.partition (fun field -> flat field.ty) stored in
    let first_flat = List.length values in
    match
      List.mapi (fun k f -> check (first_flat + k) f) flats |> List.filter_map Fun.id
    with
    | [] -> None
    | checks ->
      Some
        [%string
          "(Sys.backend_type <> Sys.Native || let o = Obj.repr v in %{String.concat \" \
           && \" checks})"])
;;

let field_decl { name; ty; is_mutable } =
  [%string {|%{if is_mutable then "mutable " else ""}%{name} : %{ty#Ty}|}]
;;

let declaration ?parent i decl =
  match decl with
  | Record fields ->
    let show { name; ty; _ } = [%string {|"%{name} = " ^ %{printer ty} v.%{name}|}] in
    (* OxCaml requires a layout attribute on records of only boxed and unboxed
       floats. *)
    let has ty = List.exists (fun field -> field.ty = ty) fields in
    let flatten =
      if
        List.for_all (fun field -> field.ty = Float || field.ty = unboxed_float) fields
        && has Float
        && has unboxed_float
      then Config.ox_syntax " [@@flatten_floats]" ""
      else ""
    in
    let decls = String.concat "; " (List.map field_decl fields) in
    let shows = String.concat {| ^ "; " ^ |} (List.map show fields) in
    let canonical =
      match canonical_check fields with
      | Some check -> [%string {| ^ (if %{check} then "" else " <noncanonical>")|}]
      | None -> ""
    in
    [%string "type t%{i#Int} = { %{decls} }%{flatten}\n"]
    ^ [%string
        {|let[@inline never] show_t%{i#Int} (v : t%{i#Int}) = "{" ^ %{shows} ^ "}"%{canonical}|}]
    ^ "\n"
  | Record_unboxed_product fields ->
    let field_decl (field, field_ty) = [%string "%{field} : %{field_ty#Ty}"] in
    let decls = String.concat "; " (List.map field_decl fields) in
    let hash = Config.unboxed_hash () in
    let show (field, field_ty) =
      [%string {|"%{field} = " ^ %{printer field_ty} v.%{hash}%{field}|}]
    in
    let shows = String.concat {| ^ "; " ^ |} (List.map show fields) in
    [%string "type t%{i#Int} = %{hash}{ %{decls} }\n"]
    ^ [%string
        {|let[@inline never] show_t%{i#Int} (v : t%{i#Int}) = "#{" ^ %{shows} ^ "}"|}]
    ^ "\n"
  | Variant constrs ->
    let constr (c, args) =
      match args, inline_fields c args with
      | [], _ -> c
      | _, Some fields ->
        [%string {|%{c} of { %{String.concat "; " (List.map field_decl fields)} }|}]
      | _, None -> [%string {|%{c} of %{String.concat " * " (List.map show_ty args)}|}]
    in
    let show (c, args) =
      match args with
      | [] -> [%string {|%{c} -> "%{c}"|}]
      | _ ->
        let xs = List.mapi (fun j _ -> [%string "a%{j#Int}"]) args in
        let shown =
          String.concat
            {| ^ ", " ^ |}
            (List.map2 (fun x t -> [%string "%{printer t} %{x}"]) xs args)
        in
        [%string {|%{Literal.construct c xs} -> "%{c} (" ^ %{shown} ^ ")"|}]
    in
    let alts cs = String.concat " | " (List.map constr cs) in
    let body =
      match parent, List.assoc_opt i !Declared.extensions with
      | Some (j, inherited), _ ->
        let own = List.filter (fun c -> not (List.mem c inherited)) constrs in
        [%string "[ t%{j#Int} | %{alts own} ]"]
      | None, Some Extensible -> [%string "..\ntype t%{i#Int} += %{alts constrs}"]
      | None, Some Exception ->
        String.concat
          "\n"
          ("exn" :: List.map (fun c -> [%string "exception %{constr c}"]) constrs)
      | None, None when (fst (List.hd constrs)).[0] = '`' ->
        [%string "[ %{alts constrs} ]"]
      | None, None -> alts constrs
    in
    let shows = String.concat " | " (List.map show constrs) in
    [%string
      "type t%{i#Int} = %{body}\n\
       let[@inline never] show_t%{i#Int} (v : t%{i#Int}) = match v with %{shows}\n"]
;;
