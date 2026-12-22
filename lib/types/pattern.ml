open Config
open Ty
open Ctx
open Literal

let small_int ctx = paren (string_of_int (int_in ctx (-2) 5))

let pattern_int ctx =
  choose
    ctx
    [ (fun () -> "0")
    ; (fun () -> small_int ctx)
    ; (fun () -> small_int ctx)
    ; (fun () -> "1")
    ; (fun () -> "(-1)")
    ; (fun () -> paren (string_of_int (int_in ctx (-100) 100)))
    ; (fun () -> paren (string_of_int (1 lsl int_in ctx 0 61)))
    ; (fun () -> "4611686018427387903")
    ]
;;

let field_reads record fields =
  List.map (fun field -> [%string "%{record}.%{field.name}"], field.ty) fields
;;

(* A pattern for [ty] and the variables it binds. At the root of a match it is
   never only a variable. Both sides of an or-pattern must bind the same
   variables, so they are drawn with [~binds:false], which binds none. *)
let rec pattern ?(at_root = false) ctx ty depth ~binds =
  let without_vars pattern = pattern, [] in
  let var_pattern () =
    if binds
    then (
      let bound_var = fresh ctx "q" in
      bound_var, [ bound_var, ty ])
    else without_vars "_"
  in
  let smaller elem_ty = pattern ctx elem_ty (depth - 1) ~binds in
  let structural =
    match ty with
    | Int -> [ (fun () -> without_vars (pattern_int ctx)) ]
    | Bool -> [ (fun () -> without_vars "true"); (fun () -> without_vars "false") ]
    | Char ->
      [ (fun () -> without_vars (char_literal ctx))
      ; (fun () ->
          let first = int_in ctx 0 255 in
          let second = int_in ctx first (min 255 (first + int_in ctx 0 30)) in
          without_vars (Printf.sprintf "(%C .. %C)" (Char.chr first) (Char.chr second)))
      ; (fun () ->
          let first = int_in ctx (Char.code 'a') (Char.code 'h') in
          let second = int_in ctx first (Char.code 'h') in
          without_vars (Printf.sprintf "(%C .. %C)" (Char.chr first) (Char.chr second)))
      ]
    | Int64 ->
      [ (fun () ->
          without_vars
            (choose
               ctx
               [ (fun () -> show_int64 (Int64.of_int (int_in ctx (-2) 5)))
               ; (fun () -> "0L")
               ; (fun () -> "9223372036854775807L")
               ; (fun () -> show_int64 (Int64.shift_left 1L (int_in ctx 0 62)))
               ]))
      ]
    | Str -> [ (fun () -> without_vars (string_literal ctx)) ]
    | Float | Arrow _ | Num _ | Unboxed _ | Or_null _ | Arr _ -> []
    | UBool ->
      [ (fun () -> without_vars (ubool true)); (fun () -> without_vars (ubool false)) ]
    | UUnit -> [ (fun () -> without_vars (uunit ())) ]
    | UTuple tys ->
      [ (fun () ->
          let parts = List.map smaller tys in
          utuple (List.map fst parts), List.concat_map snd parts)
      ]
    | List elem_ty ->
      [ (fun () -> without_vars "[]")
      ; (fun () ->
          let head_pattern, head_vars = smaller elem_ty in
          let tail_pattern, tail_vars = smaller ty in
          [%string "(%{head_pattern} :: %{tail_pattern})"], head_vars @ tail_vars)
      ; (fun () ->
          let first, first_vars = smaller elem_ty in
          let second, second_vars = smaller elem_ty in
          [%string "[%{first}; %{second}]"], first_vars @ second_vars)
      ]
    | Option elem_ty ->
      [ (fun () -> without_vars "None")
      ; (fun () ->
          let first, first_vars = smaller elem_ty in
          [%string "(Some %{first})"], first_vars)
      ]
    | Pair (first, second) ->
      [ (fun () ->
          let first_pattern, first_vars = smaller first in
          let second_pattern, second_vars = smaller second in
          [%string "(%{first_pattern}, %{second_pattern})"], first_vars @ second_vars)
      ]
    | Named decl ->
      (match ctx.decls.(decl) with
       | Record fields ->
         [ (fun () ->
             (* Compiling or-patterns takes time exponential in how many fields
                hold one, so a big record mentions only a few. *)
             let picked =
               match List.filteri (fun i _ -> i < 8) (subset ctx 4 fields) with
               | [] -> [ List.hd fields ]
               | picked -> picked
             in
             let parts = List.map (fun field -> field.name, smaller field.ty) picked in
             ( Printf.sprintf
                 "{ %s_ }"
                 (String.concat
                    ""
                    (List.map
                       (fun (field, (pat, _)) -> [%string "%{field} = %{pat}; "])
                       parts))
             , List.concat_map (fun (_, (_, bound)) -> bound) parts ))
         ]
       | Variant constrs ->
         List.map
           (fun (constructor, args) () ->
              let parts = List.map smaller args in
              let patterns, bound = List.map fst parts, List.concat_map snd parts in
              match inline_fields constructor args with
              | Some fields when binds && on "inline_records" && flip ctx ->
                let record = fresh ctx "r" in
                ( [%string "(%{constructor} (%{inline_record patterns} as %{record}))"]
                , field_reads record fields @ bound )
              | _ -> construct constructor patterns, bound)
           constrs
       | URecord fields ->
         [ (fun () ->
             let picked =
               match subset ctx 4 fields with
               | [] -> [ List.hd fields ]
               | picked -> picked
             in
             let parts =
               List.map (fun (name, field_ty) -> name, smaller field_ty) picked
             in
             ( urecord
                 (String.concat
                    ""
                    (List.map
                       (fun (name, (pat, _)) -> [%string "%{name} = %{pat}; "])
                       parts)
                  ^ "_")
             , List.concat_map (fun (_, (_, bound)) -> bound) parts ))
         ])
  in
  let combined =
    if structural = []
    then []
    else
      [ (fun () ->
          let first, _ = pattern ctx ty (depth - 1) ~binds:false in
          let second, _ = pattern ctx ty (depth - 1) ~binds:false in
          without_vars [%string "(%{first} | %{second})"])
      ]
      @
      if binds
      then
        [ (fun () ->
            let inner, inner_vars = smaller ty in
            let bound_var = fresh ctx "q" in
            [%string "(%{inner} as %{bound_var})"], (bound_var, ty) :: inner_vars)
        ]
      else []
  in
  if depth > 0 && structural <> [] && (at_root || flip ~p:0.75 ctx)
  then choose ctx (structural @ combined)
  else choose ctx [ (fun () -> without_vars "_"); var_pattern ]
;;
