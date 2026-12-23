open Config
open Ty
open Ctx
open Literal

let field_reads record fields =
  List.map (fun field -> [%string "%{record}.%{field.name}"], field.ty) fields
;;

type constant =
  | Integer of int64
  | Real of float
  | Letter of char
  | Text of string

let int_constant ctx =
  choose
    ctx
    [ (fun () -> 0L)
    ; (fun () -> Int64.of_int (int_in ctx (-2) 5))
    ; (fun () -> int_value ctx Int)
    ]
;;

let float_constant ctx =
  let magnitude =
    choose
      ctx
      [ (fun () -> 0.)
      ; (fun () -> 1.)
      ; (fun () -> float_of_int (int_in ctx 0 2) +. 0.5)
      ; (fun () ->
          pick ctx [ epsilon_float; min_float; Float.succ 0.; max_float; infinity ])
      ]
  in
  if flip ctx then Float.neg magnitude else magnitude
;;

(* OxCaml rejects float32 patterns. Small integer literals are an extension, and
   the erased program in props mode is compiled without extensions. *)
let has_constants = function
  | Num F32 | Unboxed UFloat32 -> false
  | Num (I8 | I16) | Unboxed (UInt8 | UInt16) -> not !props
  | Int | Char | Str | Float | Int64 | Num _ | Unboxed _ -> true
  | _ -> false
;;

let new_constant ctx = function
  | Int -> Integer (int_constant ctx)
  | Char -> Letter (char_value ctx)
  | Str -> Text (string_value ctx)
  | ty when is_float ty -> Real (float_constant ctx)
  | ty -> Integer (int_value ctx ty)
;;

let next_constant ty = function
  | Integer value when value = max_value ty -> Integer (min_value ty)
  | Integer value -> Integer (Int64.succ value)
  | Real value -> Real (Float.succ value)
  | Letter char -> Letter (Char.chr ((Char.code char + 1) land 255))
  | Text text -> Text (text ^ "a")
;;

(* The compiler can turn consecutive constants into a jump table. When a constant is repeated
   in another column or arm, it has to split or share arms. *)
let constant ?(repeats = true) ctx earlier ty =
  let same_type = List.filter (fun (other_ty, _) -> other_ty = ty) !earlier in
  let drawn =
    match same_type with
    | (_, latest) :: _ when flip ~p:0.6 ctx ->
      if repeats && flip ~p:0.3 ctx
      then snd (pick ctx same_type)
      else next_constant ty latest
    | _ -> new_constant ctx ty
  in
  earlier := (ty, drawn) :: !earlier;
  drawn
;;

let show_constant ty constant =
  let number ~is_negative magnitude =
    let hash =
      match ty with
      | Unboxed _ -> unboxed_hash ()
      | _ -> ""
    in
    let unsigned = hash ^ magnitude ^ literal_suffix ty in
    if is_negative then [%string "(-%{unsigned})"] else unsigned
  in
  match constant with
  | Integer value ->
    number
      ~is_negative:(Int64.compare value 0L < 0)
      (Printf.sprintf "%Lu" (Int64.abs value))
  | Real value ->
    let magnitude = Float.abs value in
    number
      ~is_negative:(Float.sign_bit value)
      (if magnitude = infinity then "1e999" else Printf.sprintf "%h" magnitude)
  | Letter char -> Printf.sprintf "%C" char
  | Text text -> Printf.sprintf "%S" text
;;

type pattern =
  { text : string
  ; bound : (string * ty) list
  ; example : unit -> string (* draws a value that the pattern matches *)
  }

let hidden value = [%string "(Sys.opaque_identity %{value})"]

let char_range ctx =
  let first, last =
    if flip ctx
    then (
      let first = int_in ctx 0 255 in
      first, int_in ctx first (min 255 (first + int_in ctx 0 30)))
    else (
      let first = int_in ctx (Char.code 'a') (Char.code 'h') in
      first, int_in ctx first (Char.code 'h'))
  in
  { text = Printf.sprintf "(%C .. %C)" (Char.chr first) (Char.chr last)
  ; bound = []
  ; example = (fun () -> hidden (Printf.sprintf "%C" (Char.chr (int_in ctx first last))))
  }
;;

(* A pattern for [ty]. At the root of a match it is never only a variable. Both sides of an
   or-pattern must bind the same variables, so they are drawn with [~binds:false], which
   binds none. [constants] holds the constants drawn so far for the same match. *)
let rec pattern ?(at_root = false) ?(constants = ref []) ctx ty depth ~binds =
  let exactly text = { text; bound = []; example = (fun () -> hidden text) } in
  let anything text bound = { text; bound; example = (fun () -> literal ctx ty) } in
  let var_pattern () =
    if binds
    then (
      let bound_var = fresh ctx "q" in
      anything bound_var [ bound_var, ty ])
    else anything "_" []
  in
  let smaller elem_ty = pattern ~constants ctx elem_ty (depth - 1) ~binds in
  (* At the root, usually at least one part is more than a variable. Otherwise the first arm
     would often match every value, and the later arms would never run. *)
  let parts tys =
    let tested =
      if at_root && tys <> [] && flip ~p:0.95 ctx
      then int_in ctx 0 (List.length tys - 1)
      else -1
    in
    List.mapi
      (fun index part_ty ->
         pattern ~at_root:(index = tested) ~constants ctx part_ty (depth - 1) ~binds)
      tys
  in
  let same_place = pattern ~at_root ~constants ctx ty (depth - 1) in
  let combine parts build =
    { text = build (List.map (fun part -> part.text) parts)
    ; bound = List.concat_map (fun part -> part.bound) parts
    ; example = (fun () -> build (List.map (fun part -> part.example ()) parts))
    }
  in
  let either alternatives =
    { text =
        [%string
          "(%{String.concat \" | \" (List.map (fun part -> part.text) alternatives)})"]
    ; bound = []
    ; example = (fun () -> (pick ctx alternatives).example ())
    }
  in
  (* [show] adds the braces of the record type around the text of the fields. *)
  let some_fields fields picked show =
    let picked = if picked = [] then [ List.hd fields ] else picked in
    let names, tys = List.split picked in
    let parts = List.combine names (parts tys) in
    let assigned field value = [%string "%{field} = %{value}; "] in
    { text =
        show
          (String.concat
             ""
             (List.map (fun (field, part) -> assigned field part.text) parts)
           ^ "_")
    ; bound = List.concat_map (fun (_, part) -> part.bound) parts
    ; example =
        (fun () ->
          let value (field, field_ty) =
            match List.assoc_opt field parts with
            | Some part -> assigned field (part.example ())
            | None -> assigned field (literal ctx field_ty)
          in
          show (String.concat "" (List.map value fields)))
    }
  in
  let structural =
    match ty with
    | Bool -> [ (fun () -> exactly "true"); (fun () -> exactly "false") ]
    | (Int | Char | Str | Float | Int64 | Num _ | Unboxed _) when has_constants ty ->
      let one ?repeats () =
        exactly (show_constant ty (constant ?repeats ctx constants ty))
      in
      let single () = one () in
      [ single
      ; single
      ; single
      ; (fun () ->
          let max_length = if flip ~p:0.1 ctx then 8 else 4 in
          either (repeat ctx 2 max_length (fun _ -> one ~repeats:false ())))
      ]
      @ if ty = Char then [ (fun () -> char_range ctx) ] else []
    | Int | Char | Str | Float | Int64 | Num _ | Unboxed _ | Arrow _ | Or_null _ -> []
    | Arr elem_ty ->
      let array elems = [%string "[| %{String.concat \"; \" elems} |]"] in
      [ (fun () -> exactly "[||]")
      ; (fun () ->
          let elems = combine (repeat ctx 1 3 (fun _ -> smaller elem_ty)) array in
          { elems with example = (fun () -> hidden (elems.example ())) })
      ]
    | UBool -> [ (fun () -> exactly (ubool true)); (fun () -> exactly (ubool false)) ]
    | UUnit -> [ (fun () -> anything (uunit ()) []) ]
    | UTuple tys -> [ (fun () -> combine (parts tys) utuple) ]
    | List elem_ty ->
      let list_of show tys () =
        combine (parts tys) (function
          | [ first; second ] -> show first second
          | _ -> assert false)
      in
      [ (fun () -> exactly "[]")
      ; list_of (fun head tail -> [%string "(%{head} :: %{tail})"]) [ elem_ty; ty ]
      ; list_of
          (fun first second -> [%string "[%{first}; %{second}]"])
          [ elem_ty; elem_ty ]
      ]
    | Option elem_ty ->
      [ (fun () -> exactly "None")
      ; (fun () ->
          combine (parts [ elem_ty ]) (fun content ->
            [%string "(Some %{String.concat \"\" content})"]))
      ]
    | Pair (first, second) ->
      [ (fun () ->
          combine
            (parts [ first; second ])
            (fun parts -> [%string "(%{String.concat \", \" parts})"]))
      ]
    | Named decl ->
      (match ctx.decls.(decl) with
       | Record fields ->
         [ (fun () ->
             (* Compiling or-patterns takes time exponential in how many fields
                hold one, so a big record mentions only a few. *)
             let picked = List.filteri (fun i _ -> i < 8) (subset ctx 4 fields) in
             some_fields (field_types fields) (field_types picked) (fun fields ->
               [%string "{ %{fields} }"]))
         ]
       | Variant constrs ->
         List.map
           (fun (constructor, args) () ->
              let parts = parts args in
              let drawn = combine parts (construct constructor) in
              match inline_fields constructor args with
              | Some fields when binds && on "inline_records" && flip ctx ->
                let record = fresh ctx "r" in
                let patterns = inline_record (List.map (fun part -> part.text) parts) in
                { drawn with
                  text = [%string "(%{constructor} (%{patterns} as %{record}))"]
                ; bound = field_reads record fields @ drawn.bound
                }
              | _ -> drawn)
           constrs
       | URecord fields ->
         [ (fun () -> some_fields fields (subset ctx 4 fields) urecord) ])
  in
  let either_of_two () =
    let first = same_place ~binds:false in
    let second = same_place ~binds:false in
    either [ first; second ]
  in
  let named () =
    let inner = same_place ~binds in
    let bound_var = fresh ctx "q" in
    { inner with
      text = [%string "(%{inner.text} as %{bound_var})"]
    ; bound = (bound_var, ty) :: inner.bound
    }
  in
  if (depth <= 0 && not at_root) || structural = [] || not (at_root || flip ~p:0.75 ctx)
  then choose ctx [ (fun () -> anything "_" []); var_pattern ]
  else if depth > 1 && flip ~p:0.25 ctx
  then choose ctx (either_of_two :: (if binds then [ named ] else []))
  else choose ctx structural
;;
