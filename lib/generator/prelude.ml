open Config
open Ty

(* Float-to-integer conversion that saturates, since the result of an
   out-of-range conversion is unspecified. *)
let saturating_conversion =
  Markers.definition
    "fsat"
    {|let fsat w f =
  let b = Float.ldexp 1. (w - 1) in
  if Float.is_nan f then 0L
  else if f >= b then (if w = 64 then Int64.max_int else Int64.pred (Int64.shift_left 1L (w - 1)))
  else if f < -. b then (if w = 64 then Int64.min_int else Int64.neg (Int64.shift_left 1L (w - 1)))
  else Int64.of_float f|}
;;

let vector_modules ~erase =
  if !props && !neon && on "simd" then Neon.prelude ~erase else ""
;;

(* Separate from the externals for other arrays, because with [@local_opt] the compiler
   moves an array literal that only these use to the stack. *)
let local_array_externals ~any ~poly =
  let array = ox_syntax "('a array[@local_opt])" "'a array" in
  let external_ name signature primitive =
    name, [%string {|external %{name} : %{any}%{signature} = "%{primitive}"%{poly}|}]
  in
  [ external_ "local_array_get" [%string "%{array} -> int -> 'a"] "%array_safe_get"
  ; external_
      "local_array_set"
      [%string "%{array} -> int -> 'a -> unit"]
      "%array_safe_set"
  ; external_ "local_array_length" [%string "%{array} -> int"] "%array_length"
  ]
;;

(* Writes over the first 129 words above the current end of the local stack, where a local
   of the caller is if its region ended too early. The bits of this float are neither
   those of a small int or a constant constructor nor a valid address, and programs rarely
   use it. So most reads of such a local give another value or crash. *)
let overwrite_stack () =
  let elements = String.concat "; " (List.init 128 (Fun.const "0x1.8p900")) in
  let mode = local_mode () in
  let stack = ox_syntax "stack_ " "" in
  ( "overwrite_stack"
  , [%string
      "let[@inline never] overwrite_stack () = let block : float array%{mode} = \
       %{stack}[| %{elements} |] in ignore (Sys.opaque_identity (local_array_get \
       (Sys.opaque_identity block) 0))"] )
;;

let array_externals ~layout_poly =
  let any, poly =
    if layout_poly then "('a : any mod separable). ", " [@@layout_poly]" else "", ""
  in
  let copies =
    if layout_poly
    then
      [ ( "array_make_uninit"
        , [%string
            {|external array_make_uninit : %{any}int -> 'a array = "%makearray_dynamic_uninit"%{poly}|}]
        )
      ; ( "array_blit"
        , [%string
            {|external array_blit : %{any}'a array -> int -> 'a array -> int -> int -> unit = "%arrayblit"%{poly}|}]
        )
      ; ( "iarray_blit"
        , [%string
            {|external iarray_blit : %{any}'a iarray -> int -> 'a array -> int -> int -> unit = "%arrayblit_src_immut"%{poly}|}]
        )
      ; ( "iarray_get"
        , [%string
            {|external iarray_get : %{any}'a iarray -> int -> 'a = "%array_safe_get"%{poly}|}]
        )
      ; ( "iarray_length"
        , [%string
            {|external iarray_length : %{any}'a iarray -> int = "%array_length"%{poly}|}]
        )
      ]
    else
      [ ( "array_blit"
        , "let array_blit a start b b_start count = Array.blit a start b b_start count" )
      ]
  in
  let make = if layout_poly then "%makearray_dynamic" else "caml_make_vect" in
  Markers.definitions
    ([ ( "array_make"
       , [%string
           {|external array_make : %{any}int -> 'a -> 'a array = "%{make}"%{poly}|}] )
     ; ( "array_get"
       , [%string
           {|external array_get : %{any}'a array -> int -> 'a = "%array_safe_get"%{poly}|}]
       )
     ; ( "array_set"
       , [%string
           {|external array_set : %{any}'a array -> int -> 'a -> unit = "%array_safe_set"%{poly}|}]
       )
     ; ( "array_length"
       , [%string
           {|external array_length : %{any}'a array -> int = "%array_length"%{poly}|}] )
     ]
     @ (if !ox_mode then local_array_externals ~any ~poly @ [ overwrite_stack () ] else [])
     @ copies)
;;

(* Constant folding does not preserve NaN's sign, so all NaNs print as nan.
   compare only specifies the sign (flambda folds it to the difference of
   chars), so its result goes through sgn. Types are not marked, since programs
   use their constructors and fields without naming them. The functions that print or
   observe a value are never inlined, because compiling the copies takes much time and
   tests little. *)
let prelude () =
  Markers.definitions
    [ ( "show_float"
      , {|let[@inline never] show_float f = if Float.is_nan f then "nan" else Printf.sprintf "%h" f|}
      )
    ; "show_string", {|let[@inline never] show_string s = Printf.sprintf "%S" s|}
    ; ( "show_list"
      , {|let[@inline never] show_list show l = "[" ^ String.concat "; " (List.map show l) ^ "]"|}
      )
    ; ( "show_option"
      , {|let[@inline never] show_option show = function None -> "None" | Some v -> "Some (" ^ show v ^ ")"|}
      )
    ; ( "show_pair"
      , {|let[@inline never] show_pair show_first show_second (a, b) = "(" ^ show_first a ^ ", " ^ show_second b ^ ")"|}
      )
    ; "sdiv", {|let sdiv a b = if b = 0 then a else a / b|}
    ; "smod", {|let smod a b = if b = 0 then a else a mod b|}
    ; "sgn", {|let sgn c = if c < 0 then -1 else if c > 0 then 1 else 0|}
    ; "i64div", {|let i64div a b = if b = 0L then a else Int64.div a b|}
    ; "i64rem", {|let i64rem a b = if b = 0L then a else Int64.rem a b|}
    ; ( "ssub"
      , {|let ssub s i n = let l = String.length s in let i = (i land max_int) mod (l + 1) in String.sub s i ((n land max_int) mod (l - i + 1))|}
      )
    ; ( "float_at"
      , {|let float_at x position = if Float.abs x < 1000. then x +. float_of_int position else float_of_int position|}
      )
    ; "ticks", {|let ticks = ref 0|}
    ; "obs", {|let obs = ref 0|}
    ; "trace", {|let trace = ref 0|}
    ; "track", {|let[@inline never] track s = obs := !obs + Hashtbl.hash s|}
    ; "seen", {|let[@inline never] seen show value = track (show value); value|}
    ; "collect", {|let[@inline never] collect x = Gc.minor (); x|}
    ; "Innermost", {|type _ Effect.t += Innermost : int -> int Effect.t|}
    ; ( "limited_collection"
      , {|let full_collections = ref 0
let[@inline never] limited_collection collect =
  if !full_collections < 8 then (incr full_collections; collect ()) else Gc.minor ()|}
      )
    ; ( "check_copy"
      , [%string
          {|let check_copy count copied expected = for i = 0 to count - 1 do if not (String.equal (copied i) (expected i)) then print_endline "%{Markers.failure}wrong copy" done|}]
      )
    ; ( "take"
      , {|let rec take n l = if n <= 0 then [] else match l with [] -> [] | x :: r -> x :: take (n - 1) r|}
      )
    ]
  ^ {|type _ gx =
  | GInt : int -> int gx
  | GBool : bool -> bool gx
  | GAdd : int gx * int gx -> int gx
  | GLe : int gx * int gx -> bool gx
  | GIf : bool gx * 'a gx * 'a gx -> 'a gx
  | GPair : 'a gx * 'b gx -> ('a * 'b) gx
  | GFst : ('a * 'b) gx -> 'a gx
  | GSnd : ('a * 'b) gx -> 'b gx
  | GLit : 'a -> 'a gx
|}
  ^ Markers.definitions
      [ ( "geval"
        , {|let rec geval : type a. a gx -> a = function
  | GInt n -> n
  | GBool b -> b
  | GAdd (a, b) -> let x = geval a in x + geval b
  | GLe (a, b) -> let x = geval a in x <= geval b
  | GIf (c, a, b) -> if geval c then geval a else geval b
  | GPair (a, b) -> let x = geval a in (x, geval b)
  | GFst q -> fst (geval q)
  | GSnd q -> snd (geval q)
  | GLit v -> v|}
        )
      ; "arr_poly", {|let[@inline never] arr_poly n x = Array.make n x|}
      ; "arr_copy", {|let[@inline never] arr_copy a = Array.map (fun x -> x) a|}
      ]
  ^ (if has "atomic_loc"
     then (
       let content = if !ox_mode then ox_syntax "('a : value_or_null)" "'a" else "'a" in
       let plain =
         [%string
           "type %{content} atomics = { mutable ap : int; mutable ax : 'a [@atomic] }\n"]
       in
       if !ox_mode && on "block_indices"
       then
         [%string
           "%{plain}type %{content} mixed_atomics = { mutable mf : %{unboxed_float#Ty}; \
            mutable mx : 'a [@atomic] }\n"]
       else plain)
     else "")
  ^
  if !ox_mode && !erase
  then
    (* The unboxed modules erased to their boxed counterparts. *)
    Markers.definitions
      [ "box_float", {|let box_float x = x|}
      ; "unbox_float", {|let unbox_float x = x|}
      ; "fu_add", {|let[@inline always] fu_add x y = x +. y|}
      ; "fu_sub", {|let[@inline always] fu_sub x y = x -. y|}
      ; "fu_mul", {|let[@inline always] fu_mul x y = Sys.opaque_identity (x *. y)|}
      ; "fu_div", {|let[@inline never] fu_div x y = x /. y|}
      ; "fu_sqrt", {|let fu_sqrt x = sqrt x|}
      ; "F32", {|module F32 = Stdlib_stable.Float32|}
      ; "I8", {|module I8 = Stdlib_stable.Int8|}
      ; "I16", {|module I16 = Stdlib_stable.Int16|}
      ; ( "F32u"
        , {|module F32u = struct include F32 let of_float32 x = x let to_float32 x = x end|}
        )
      ; "I8u", {|module I8u = struct include I8 let of_int8 x = x let to_int8 x = x end|}
      ; ( "I16u"
        , {|module I16u = struct include I16 let of_int16 x = x let to_int16 x = x end|} )
      ; ( "Iu"
        , {|module Iu = struct include Int let of_int x = x let to_int x = x
  let unsigned x = Int64.logand (Int64.of_int x) Int64.max_int
  let unsigned_div x y = Int64.to_int (Int64.div (unsigned x) (unsigned y))
  let unsigned_rem x y = Int64.to_int (Int64.rem (unsigned x) (unsigned y)) end|}
        )
      ; ( "Fu"
        , {|module Fu = struct include Float let of_float x = x let to_float x = x end|} )
      ; ( "I32u"
        , {|module I32u = struct include Int32 let of_int32 x = x let to_int32 x = x end|}
        )
      ; ( "I64u"
        , {|module I64u = struct include Int64 let of_int64 x = x let to_int64 x = x end|}
        )
      ; ( "Natu"
        , {|module Natu = struct include Nativeint let of_nativeint x = x let to_nativeint x = x end|}
        )
      ]
    ^ array_externals ~layout_poly:false
    ^ saturating_conversion
    ^ vector_modules ~erase:true
  else if !ox_mode
  then
    Markers.definitions
      [ "box_float", {|external box_float : float# -> (float[@local_opt]) = "%box_float"|}
      ; ( "unbox_float"
        , {|external unbox_float : (float[@local_opt]) -> float# = "%unbox_float"|} )
      ; ( "fu_add"
        , {|let[@inline always] fu_add x y = unbox_float (box_float x +. box_float y)|} )
      ; ( "fu_sub"
        , {|let[@inline always] fu_sub x y = unbox_float (box_float x -. box_float y)|} )
      ; ( "fu_mul"
        , {|let[@inline always] fu_mul x y = unbox_float (Sys.opaque_identity (box_float x *. box_float y))|}
        )
      ; ( "fu_div"
        , {|let[@inline never] fu_div x y = unbox_float (box_float x /. box_float y)|} )
      ; "fu_sqrt", {|let fu_sqrt x = unbox_float (sqrt (box_float x))|}
      ; ( "opaque_any"
        , {|external opaque_any : ('a : any). 'a -> 'a = "%opaque" [@@layout_poly]|} )
      ; "F32", {|module F32 = Stdlib_stable.Float32|}
      ; "F32u", {|module F32u = Stdlib_stable.Float32_u|}
      ; "I8", {|module I8 = Stdlib_stable.Int8|}
      ; "I8u", {|module I8u = Stdlib_stable.Int8_u|}
      ; "I16", {|module I16 = Stdlib_stable.Int16|}
      ; "I16u", {|module I16u = Stdlib_stable.Int16_u|}
      ; "Iu", {|module Iu = Stdlib_stable.Int_u|}
      ; "Fu", {|module Fu = Stdlib_upstream_compatible.Float_u|}
      ; "I32u", {|module I32u = Stdlib_upstream_compatible.Int32_u|}
      ; "I64u", {|module I64u = Stdlib_upstream_compatible.Int64_u|}
      ; "Natu", {|module Natu = Stdlib_upstream_compatible.Nativeint_u|}
      ]
    ^ array_externals ~layout_poly:true
    ^ (if !props
       then
         Markers.definition
           "minor_words"
           {|external minor_words : unit -> float# = "caml_gc_minor_words" "caml_gc_minor_words_unboxed"|}
       else "")
    ^ saturating_conversion
    ^ vector_modules ~erase:false
  else array_externals ~layout_poly:false
;;

(* The program with only the prelude definitions that the rest of it uses,
   directly or through other definitions. A name counts as used wherever it
   appears as a word, so a definition is sometimes kept that is not needed. *)
let prune source =
  let kind = Markers.prelude_definition in
  let definitions = Markers.parts kind source in
  let rest = Markers.cut kind ~keep:(Fun.const false) source in
  let used = Hashtbl.create 64 in
  let rec mark text =
    List.iter
      (fun (name, code) ->
         if (not (Hashtbl.mem used name)) && Text.mentions text name
         then (
           Hashtbl.replace used name ();
           mark code))
      definitions
  in
  mark rest;
  Markers.cut kind ~keep:(Hashtbl.mem used) source |> Markers.strip kind
;;

(* The erased prelude's modules that upstream OCaml's standard library lacks.
   The modules built on them have names that start the same. *)
let ox_modules = [ "F32"; "I8"; "I16" ]

let for_upstream source =
  String.split_on_char '\n' source
  |> List.filter (fun line ->
    not
      (List.exists (fun m -> String.starts_with ~prefix:("module " ^ m) line) ox_modules))
  |> String.concat "\n"
;;

(* Whether the program uses those modules beyond their definitions, so that
   upstream OCaml cannot compile it. *)
let needs_ox_modules source = List.exists (Text.contains (for_upstream source)) ox_modules
