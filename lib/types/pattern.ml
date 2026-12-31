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
  | Num Float32 | Unboxed Float32_u -> false
  | Num (Int8 | Int16) | Unboxed (Int8_u | Int16_u) -> not !props
  | Int | Char | String | Float | Int64 | Num _ | Unboxed _ -> true
  | _ -> false
;;

let new_constant ctx = function
  | Int -> Integer (int_constant ctx)
  | Char -> Letter (char_value ctx)
  | String -> Text (string_value ctx)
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

(* What a pattern matches, without variables. For a value, [Anything] is a part that is not
   known. *)
type shape =
  | Anything
  | Block of string * shape list (* a constructor or a constant, and its parts *)
  | One_of of shape list
  | Characters of char * char

let show_char = Printf.sprintf "%C"

(* [None] if it depends on a part of the value that is not known. *)
let rec matches pattern value =
  let every results =
    if List.mem (Some false) results
    then Some false
    else if List.mem None results
    then None
    else Some true
  in
  match pattern, value with
  | Anything, _ -> Some true
  | One_of patterns, _ ->
    let results = List.map (fun pattern -> matches pattern value) patterns in
    if List.mem (Some true) results
    then Some true
    else if List.mem None results
    then None
    else Some false
  | Block (name, parts), Block (value_name, value_parts) ->
    if name = value_name && List.compare_lengths parts value_parts = 0
    then every (List.map2 matches parts value_parts)
    else Some false
  | Characters (first, last), Block (name, []) ->
    let in_range code = name = show_char (Char.chr code) in
    let first = Char.code first in
    Some (List.exists in_range (List.init (Char.code last - first + 1) (( + ) first)))
  | (Block _ | Characters _), (Anything | One_of _ | Characters _) | Characters _, Block _
    -> None
;;

type example =
  { value : string
  ; value_shape : shape
  }

type pattern =
  { text : string
  ; bound : (string * ty) list
  ; shape : shape
  ; example : unit -> example (* draws a value that the pattern matches *)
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
  ; shape = Characters (Char.chr first, Char.chr last)
  ; example =
      (fun () ->
        let char = show_char (Char.chr (int_in ctx first last)) in
        { value = hidden char; value_shape = Block (char, []) })
  }
;;

(* A pattern for [ty]. At the root of a match it is never only a variable. Both sides of an
   or-pattern must bind the same variables, so they are drawn with [~binds:false], which
   binds none. [constants] holds the constants drawn so far for the same match. *)
let rec pattern ?(at_root = false) ?(constants = ref []) ctx ty depth ~binds =
  let exactly ?name text =
    let shape = Block (Option.value name ~default:text, []) in
    { text
    ; bound = []
    ; shape
    ; example = (fun () -> { value = hidden text; value_shape = shape })
    }
  in
  let anything text bound =
    { text
    ; bound
    ; shape = Anything
    ; example = (fun () -> { value = literal ctx ty; value_shape = Anything })
    }
  in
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
  let combine ?(shape_of = fun parts -> Block ("", parts)) parts build =
    { text = build (List.map (fun part -> part.text) parts)
    ; bound = List.concat_map (fun part -> part.bound) parts
    ; shape = shape_of (List.map (fun part -> part.shape) parts)
    ; example =
        (fun () ->
          let examples = List.map (fun part -> part.example ()) parts in
          { value = build (List.map (fun { value; _ } -> value) examples)
          ; value_shape =
              shape_of (List.map (fun { value_shape; _ } -> value_shape) examples)
          })
    }
  in
  let either alternatives =
    { text =
        [%string
          "(%{String.concat \" | \" (List.map (fun part -> part.text) alternatives)})"]
    ; bound = []
    ; shape = One_of (List.map (fun part -> part.shape) alternatives)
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
    ; shape =
        Block
          ( ""
          , List.map
              (fun (field, _) ->
                 match List.assoc_opt field parts with
                 | Some part -> part.shape
                 | None -> Anything)
              fields )
    ; example =
        (fun () ->
          let examples =
            List.map
              (fun (field, field_ty) ->
                 match List.assoc_opt field parts with
                 | Some part -> part.example ()
                 | None -> { value = literal ctx field_ty; value_shape = Anything })
              fields
          in
          let value (field, _) { value; _ } = assigned field value in
          { value = show (String.concat "" (List.map2 value fields examples))
          ; value_shape =
              Block ("", List.map (fun { value_shape; _ } -> value_shape) examples)
          })
    }
  in
  let empty_or_filled ~empty ~filled elem_ty =
    let shape_of parts = Block (filled, parts) in
    [ (fun () -> exactly empty)
    ; (fun () ->
        combine ~shape_of (parts [ elem_ty ]) (fun content ->
          [%string "(%{filled} %{String.concat \"\" content})"]))
    ]
  in
  let structural =
    match ty with
    | Bool -> [ (fun () -> exactly "true"); (fun () -> exactly "false") ]
    | (Int | Char | String | Float | Int64 | Num _ | Unboxed _) when has_constants ty ->
      let one ?repeats () =
        let drawn = constant ?repeats ctx constants ty in
        (* The pattern [-0.] also matches [0.], so both have the same shape. *)
        let matched = if drawn = Real 0. then Real 0. else drawn in
        exactly ~name:(show_constant ty matched) (show_constant ty drawn)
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
    | Int | Char | String | Float | Int64 | Num _ | Unboxed _ | Arrow _ -> []
    | Array elem_ty ->
      let array elems = [%string "[| %{String.concat \"; \" elems} |]"] in
      [ (fun () -> exactly "[||]")
      ; (fun () ->
          let shape_of parts = Block ("[|", parts) in
          let elems =
            combine ~shape_of (repeat ctx 1 3 (fun _ -> smaller elem_ty)) array
          in
          { elems with
            example =
              (fun () ->
                let example = elems.example () in
                { example with value = hidden example.value })
          })
      ]
    | Unboxed_bool ->
      [ (fun () -> exactly (unboxed_bool true))
      ; (fun () -> exactly (unboxed_bool false))
      ]
    | Unboxed_unit -> [ (fun () -> anything (unboxed_unit ()) []) ]
    | Unboxed_tuple tys -> [ (fun () -> combine (parts tys) unboxed_tuple) ]
    | List elem_ty ->
      let list_of ~shape_of show tys () =
        combine ~shape_of (parts tys) (function
          | [ first; second ] -> show first second
          | _ -> assert false)
      in
      [ (fun () -> exactly "[]")
      ; list_of
          ~shape_of:(fun parts -> Block ("::", parts))
          (fun head tail -> [%string "(%{head} :: %{tail})"])
          [ elem_ty; ty ]
      ; list_of
          ~shape_of:(fun parts ->
            List.fold_right
              (fun head tail -> Block ("::", [ head; tail ]))
              parts
              (Block ("[]", [])))
          (fun first second -> [%string "[%{first}; %{second}]"])
          [ elem_ty; elem_ty ]
      ]
    | Option elem_ty -> empty_or_filled ~empty:"None" ~filled:"Some" elem_ty
    | Or_null elem_ty ->
      let empty = null_constructor () in
      empty_or_filled ~empty ~filled:(this_constructor ()) elem_ty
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
              let shape_of parts = Block (constructor, parts) in
              let drawn = combine ~shape_of parts (construct constructor) in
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
       | Record_unboxed_product fields ->
         [ (fun () -> some_fields fields (subset ctx 4 fields) unboxed_record) ])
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

(* Whether a pattern matches every value of its type. *)
let rec irrefutable ctx = function
  | Anything -> true
  | Block (name, parts) ->
    (* A polymorphic variant type can include the tags of a smaller one, so a tag that is
       the only one of its type can be one of several in another type. *)
    let siblings =
      Array.to_list ctx.decls
      |> List.filter_map (function
        | Variant constructors when List.mem_assoc name constructors -> Some constructors
        | _ -> None)
    in
    let is_only_constructor =
      siblings <> [] && List.for_all (fun group -> List.length group = 1) siblings
    in
    (name = "" || is_only_constructor) && List.for_all (irrefutable ctx) parts
  | One_of shapes -> List.exists (irrefutable ctx) shapes
  | Characters _ -> false
;;
