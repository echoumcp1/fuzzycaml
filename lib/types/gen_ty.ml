open Config
open Ty
open Ctx

type params =
  { first_order : bool
  ; unboxed : bool
  ; depth : int
  ; only : ty list option (* only these, numbers *)
  ; boxed : bool (* only lists, options, pairs and declared types *)
  }

let value_types =
  { first_order = false; unboxed = false; depth = 2; only = None; boxed = false }
;;

let all_types = { value_types with unboxed = true }
let first_order_types = { value_types with first_order = true }

type shape =
  | Is of ty
  | Any of params
  | List_of of shape
  | Option_of of shape
  | Pair_of of shape * shape
  | Or_null_of of shape
  | Unboxed_tuple_of of shape list
  | Arr_of of int (* an array, its element type drawn at this depth *)

type slot =
  | Base of ty
  | Float_u (* [float#] where unboxed types are allowed *)
  | Named_ of int (* one slot per declaration, so a declared type is one choice *)
  | List_
  | Option_
  | Pair_
  | Arr_
  | Arrow_
  | Unboxed_tuple_
  | Or_null_

let max_decls = 12

let slots =
  Array.of_list
    ([ Base Int
     ; Base Bool
     ; Base Float
     ; Base Float
     ; Base Float
     ; Base Char
     ; Base Int64
     ; Base String
     ; List_
     ; Option_
     ; Pair_
     ; Arr_
     ; Arrow_
     ]
     @ List.init max_decls (fun i -> Named_ i)
     @ [ Float_u ]
     @ List.map (fun n -> Base (Num n)) boxed_numbers
     @ List.map (fun u -> Base (Unboxed u)) unboxed_numbers
     @ [ Base Unboxed_bool; Base Unboxed_unit; Unboxed_tuple_; Or_null_ ])
;;

let index_of slot =
  let rec go i =
    if i = Array.length slots
    then invalid_arg "Gen_ty.index_of: no slot"
    else if slots.(i) = slot
    then i
    else go (i + 1)
  in
  go 0
;;

let list_slot = index_of List_
let option_slot = index_of Option_
let pair_slot = index_of Pair_
let arr_slot = index_of Arr_
let or_null_slot = index_of Or_null_
let unboxed_tuple_slot = index_of Unboxed_tuple_

let slot_of = function
  | Unboxed Float_u -> index_of Float_u
  | ( Int
    | Bool
    | Float
    | Char
    | Int64
    | String
    | Num _
    | Unboxed _
    | Unboxed_bool
    | Unboxed_unit ) as t -> index_of (Base t)
  | Named i -> index_of (Named_ i)
  | List _ -> list_slot
  | Option _ -> option_slot
  | Pair _ -> pair_slot
  | Array _ -> arr_slot
  | Arrow _ -> index_of Arrow_
  | Unboxed_tuple _ -> index_of Unboxed_tuple_
  | Or_null _ -> index_of Or_null_
;;

let named ctx { first_order; unboxed; _ } =
  List.filter
    (fun i ->
       ((not first_order) || not !Declared.not_first_order.(i))
       && (unboxed || not !Declared.unboxed_records.(i)))
    (List.init (Array.length ctx.decls) Fun.id)
;;

let allowed ctx params =
  let ox f = !ox_mode && on f in
  let named = named ctx params in
  fun i ->
    match slots.(i), params.only with
    | (List_ | Option_ | Pair_), _ when params.boxed -> params.depth > 0
    | Named_ i, _ when params.boxed -> List.mem i named
    | _, _ when params.boxed -> false
    | Base t, Some tys -> List.mem t tys && slot_of t = i
    | Float_u, Some tys -> List.mem unboxed_float tys
    | _, Some _ -> false
    | Base (Int | Bool | Float | Char | Int64), None -> true
    | Base String, None -> on "strings"
    | Base (Num n), None -> ox "numbers" && ((not params.first_order) || n <> Float32)
    | Base (Unboxed _), None -> params.unboxed && ox "numbers"
    | Base Unboxed_bool, None -> params.unboxed && ox "unboxed_bools"
    | Base Unboxed_unit, None -> params.unboxed && ox "unboxed_units"
    | Base _, None -> false
    | Float_u, None -> params.unboxed && !ox_mode
    | Named_ i, None -> List.mem i named
    | (List_ | Option_ | Pair_), None -> params.depth > 0
    | Arr_, None -> (not params.first_order) && params.depth > 0 && on "arrays"
    | Arrow_, None -> params.depth > 0 && not params.first_order
    | Unboxed_tuple_, None -> params.unboxed && params.depth > 0 && ox "unboxed_tuples"
    | Or_null_, None -> params.unboxed && params.depth > 0 && ox "or_null"
;;

type elem =
  | Elem of ty
  | Elem_any
  | Elem_float_u
  | Elem_arr
  | Elem_product
  | Elem_record

let elems =
  Array.of_list
    ([ Elem Int; Elem Float; Elem Int64; Elem Float; Elem_any; Elem_arr; Elem_float_u ]
     @ List.map (fun t -> Elem t) newer_numbers
     @ [ Elem Unboxed_bool; Elem_product; Elem_record ])
;;

(* An unboxed product in an array holds only values the GC scans or only values it
   ignores, so its components come from one of these. *)
let scanned () = [ Int; Bool; Float; Int64 ] @ if on "strings" then [ String ] else []

let ignored () =
  [ Int; Bool; Char; unboxed_float ]
  @ (if on "unboxed_bools" then [ Unboxed_bool ] else [])
  @
  if on "numbers"
  then
    [ Unboxed Int64_u
    ; Unboxed Int32_u
    ; Unboxed Float32_u
    ; Unboxed Int8_u
    ; Unboxed Nativeint_u
    ]
  else []
;;

let array_product ts =
  List.for_all (fun t -> List.mem t (scanned ())) ts
  || List.for_all (fun t -> List.mem t (ignored ())) ts
;;

let product_parts ts = if List.for_all (fun t -> List.mem t (scanned ())) ts then 0 else 1

let rec leaves ctx t =
  match t with
  | Named i when !Declared.unboxed_records.(i) ->
    (match ctx.decls.(i) with
     | Record_unboxed_product fields ->
       List.concat_map (fun (_, t) -> leaves ctx t) fields
     | Record _ | Variant _ -> [ t ])
  | Unboxed_tuple ts -> List.concat_map (leaves ctx) ts
  | t -> [ t ]
;;

(* Unboxed records an array may hold: like a product, one holds only values or
   only what the GC ignores. *)
let array_records ctx =
  List.filter
    (fun i ->
       !Declared.unboxed_records.(i)
       &&
       let ts = leaves ctx (Named i) in
       List.for_all (fun t -> not (restricted t)) ts
       || List.for_all (fun t -> List.mem t (ignored ())) ts)
    (List.init (Array.length ctx.decls) Fun.id)
;;

let elem_allowed ctx depth i =
  match elems.(i) with
  | Elem (Int | Int64) -> true
  | Elem Float -> i < 3 || not !ox_mode
  | Elem_any -> not !ox_mode
  | Elem_arr -> depth > 0
  | Elem_float_u -> !ox_mode && not (on "numbers")
  | Elem_product -> !ox_mode && on "unboxed_tuples"
  | Elem_record -> !ox_mode && array_records ctx <> []
  | Elem Unboxed_bool -> !ox_mode && on "unboxed_bools"
  | Elem _ -> !ox_mode && on "numbers"
;;

let any_slot = Option.get (Array.find_index (( = ) Elem_any) elems)

let elem_slot ctx t =
  let rec go i =
    if i >= Array.length elems
    then any_slot
    else (
      match elems.(i), t with
      | Elem s, _ when s = t && elem_allowed ctx 1 i -> i
      | Elem_float_u, Unboxed Float_u when elem_allowed ctx 1 i -> i
      | Elem_arr, Array _ -> i
      | Elem_product, Unboxed_tuple _ -> i
      | Elem_record, Named j when !Declared.unboxed_records.(j) -> i
      | _ -> go (i + 1))
  in
  go 0
;;

let array_elem ctx t =
  on "arrays"
  && elem_allowed ctx 1 (elem_slot ctx t)
  &&
  match t with
  | Unboxed_tuple ts -> array_product ts
  | Named i -> List.mem i (array_records ctx)
  | _ -> true
;;

let draw_index ctx allowed last_index =
  let rec go () =
    let index = int_in ctx 0 last_index in
    if allowed index then index else go ()
  in
  go ()
;;

let last allowed count =
  let rec go index =
    if index < 0
    then invalid_arg "no slot"
    else if allowed index
    then index
    else go (index - 1)
  in
  go (count - 1)
;;

(* Mostly 2 or 3 components, which shrink to 2, and sometimes wide ones. *)
let unboxed_tuple_widths =
  Array.init 64 (fun i -> if i < 60 then 2 + (i mod 2) else [| 5; 8; 12; 16 |].(i - 60))
;;

let unboxed_tuple_width_index n =
  let rec go i = if unboxed_tuple_widths.(i) = n then i else go (i + 1) in
  go 0
;;

let rec decode ctx params =
  let allowed_slot = allowed ctx params in
  let inner = { params with unboxed = false; boxed = false; depth = params.depth - 1 } in
  let unboxed_inner = { inner with unboxed = true } in
  match slots.(draw_index ctx allowed_slot (last allowed_slot (Array.length slots))) with
  | Base t -> t
  | Float_u -> unboxed_float
  | Named_ i -> Named i
  | List_ -> List (decode ctx inner)
  | Option_ -> Option (decode ctx inner)
  | Pair_ ->
    let first = decode ctx inner in
    Pair (first, decode ctx inner)
  | Arr_ -> Array (decode_elem ctx (params.depth - 1))
  | Arrow_ ->
    let first = decode ctx unboxed_inner in
    Arrow (first, decode ctx unboxed_inner)
  | Unboxed_tuple_ ->
    Unboxed_tuple
      (List.init
         unboxed_tuple_widths.(int_in ctx 0 63)
         (fun _ -> decode ctx unboxed_inner))
  | Or_null_ -> Or_null (decode ctx inner)

and decode_elem ctx depth =
  let allowed_slot = elem_allowed ctx depth in
  match elems.(draw_index ctx allowed_slot (last allowed_slot (Array.length elems))) with
  | Elem t -> t
  | Elem_any -> decode ctx { value_types with depth }
  | Elem_float_u -> unboxed_float
  | Elem_arr -> Array (decode_elem ctx (depth - 1))
  | Elem_product ->
    let components = if int_in ctx 0 1 = 0 then scanned () else ignored () in
    Unboxed_tuple (List.init (int_in ctx 2 3) (fun _ -> pick ctx components))
  | Elem_record ->
    let records = array_records ctx in
    Named (pick ctx records)
;;

let draw_fixed ctx i = ignore (int_in ctx i i)

let rec encode ctx ty =
  draw_fixed ctx (slot_of ty);
  match ty with
  | List inner | Option inner | Or_null inner -> encode ctx inner
  | Pair (first, second) | Arrow (first, second) ->
    encode ctx first;
    encode ctx second
  | Unboxed_tuple component_tys ->
    draw_fixed ctx (unboxed_tuple_width_index (List.length component_tys));
    List.iter (encode ctx) component_tys
  | Array inner -> encode_elem ctx inner
  | Int
  | Bool
  | Float
  | Char
  | Int64
  | String
  | Num _
  | Unboxed _
  | Unboxed_bool
  | Unboxed_unit
  | Named _ -> ()

and encode_elem ctx elem_ty =
  let slot = elem_slot ctx elem_ty in
  draw_fixed ctx slot;
  match elems.(slot), elem_ty with
  | Elem_any, _ -> encode ctx elem_ty
  | Elem_arr, Array elem_ty -> encode_elem ctx elem_ty
  | Elem_product, Unboxed_tuple component_tys ->
    let parts_index = product_parts component_tys in
    let components = if parts_index = 0 then scanned () else ignored () in
    draw_fixed ctx parts_index;
    draw_fixed ctx (List.length component_tys);
    List.iter
      (fun component ->
         draw_fixed ctx (Option.get (List.find_index (( = ) component) components)))
      component_tys
  | Elem_record, Named i ->
    draw_fixed ctx (Option.get (List.find_index (( = ) i) (array_records ctx)))
  | _ -> ()
;;

let draw_ty ctx ?(candidates = []) ?(p = 0.85) shape =
  let free =
    match shape with
    | Is _ -> false
    | _ -> true
  in
  if flip ~p:(if free && candidates <> [] then p else 0.) ctx
  then pick ctx candidates
  else (
    let rec draw_shape = function
      | Is ty ->
        encode ctx ty;
        ty
      | Any params -> decode ctx params
      | List_of inner_shape ->
        draw_fixed ctx list_slot;
        List (draw_shape inner_shape)
      | Option_of inner_shape ->
        draw_fixed ctx option_slot;
        Option (draw_shape inner_shape)
      | Pair_of (first, b) ->
        draw_fixed ctx pair_slot;
        let first = draw_shape first in
        Pair (first, draw_shape b)
      | Or_null_of inner_shape ->
        draw_fixed ctx or_null_slot;
        Or_null (draw_shape inner_shape)
      | Unboxed_tuple_of shapes ->
        draw_fixed ctx unboxed_tuple_slot;
        draw_fixed ctx (unboxed_tuple_width_index (List.length shapes));
        Unboxed_tuple (List.map draw_shape shapes)
      | Arr_of depth ->
        draw_fixed ctx arr_slot;
        Array (decode_elem ctx depth)
    in
    draw_shape shape)
;;

let value_type ctx = decode ctx value_types
let any_type ctx = decode ctx all_types
let first_order_type ctx = decode ctx first_order_types

(* A record or variant declaration, from the types declared before it. *)
let gen_decl ctx =
  let unboxed () = pick ctx (unboxed_scalars ()) in
  if on "records" && flip ctx
  then (
    let field field_ty =
      { name = fresh ctx "f"; ty = field_ty; is_mutable = flip ~p:0.3 ctx }
    in
    (* A big mixed record is scanned in the major heap without passing through
       the minor heap. A [unit#] field takes no space. *)
    if !ox_mode && flip ~p:0.02 ctx
    then (
      let stored = List.filter (( <> ) Unboxed_unit) (unboxed_scalars ()) in
      Record
        (List.init
           (int_in ctx (max_young_words + 1) (max_young_words + 8))
           (fun _ -> field (if flip ~p:0.4 ctx then pick ctx stored else Int))))
    else (
      let all_float = flip ~p:0.3 ctx in
      let float_ty = if !ox_mode && flip ctx then unboxed_float else Float in
      let unboxed_records =
        List.filter
          (fun i -> !Declared.unboxed_records.(i))
          (List.init (Array.length ctx.decls) Fun.id)
      in
      Record
        (repeat ctx 1 6 (fun _ ->
           field
             (if all_float
              then float_ty
              else if unboxed_records <> [] && flip ~p:0.3 ctx
              then Named (pick ctx unboxed_records)
              else if !ox_mode && flip ~p:0.4 ctx
              then unboxed ()
              else first_order_type ctx)))))
  else (
    let poly = (not !ox_mode) && on "polymorphism" && flip ~p:0.35 ctx in
    (* Extension constructors cannot hold unboxed values. *)
    let extension =
      if (not poly) && on "inline_records" && flip ~p:0.4 ctx
      then Some (if on "exceptions" && flip ctx then Declared.Exception else Extensible)
      else None
    in
    let inline_chance = if on "inline_records" then 0.6 else 0.3 in
    let own_constructors () =
      repeat ctx 1 4 (fun _ ->
        let constructor = fresh ctx (if poly then "`C" else "C") in
        (* Unboxed arguments make the constructor's block mixed. *)
        let args =
          repeat ctx 0 3 (fun _ ->
            if !ox_mode && (not poly) && extension = None && flip ~p:0.3 ctx
            then unboxed ()
            else first_order_type ctx)
        in
        if (not poly) && args <> [] && flip ~p:inline_chance ctx
        then (
          let mutability =
            List.map (fun _ -> on "inline_records" && flip ~p:0.4 ctx) args
          in
          Declared.inline_records := (constructor, mutability) :: !Declared.inline_records);
        constructor, args)
    in
    Option.iter
      (fun extension ->
         Declared.extensions
         := (Array.length ctx.decls, extension) :: !Declared.extensions)
      extension;
    let poly_variants =
      List.filter_map
        (fun (parent, decl) ->
           match decl with
           | Variant ((constructor, _) :: _ as constructors) when constructor.[0] = '`' ->
             Some (parent, constructors)
           | _ -> None)
        (indexed_decls ctx)
    in
    if poly && poly_variants <> [] && flip ctx
    then (
      let parent, inherited = pick ctx poly_variants in
      Declared.extended_variants
      := (Array.length ctx.decls, parent) :: !Declared.extended_variants;
      Variant (inherited @ own_constructors ()))
    else Variant (own_constructors ()))
;;
