open Config
open Ty
open Ctx
open Env
open Gen_ty

type container =
  { module_name : string
  ; array_ty : string
  ; elem_ty : ty
  ; primitives : (string * string) list
    (* The functions of a module that the program defines itself with compiler
       primitives. The list is empty for a module of the standard library. *)
  }

let plain elem_ty =
  { module_name = "Array"; array_ty = show_ty (Array elem_ty); elem_ty; primitives = [] }
;;

let floats =
  { module_name = "Float.Array"
  ; array_ty = "Float.Array.t"
  ; elem_ty = Float
  ; primitives = []
  }
;;

(* The array is not bound in [stage_env]: it may be empty, which readers of
   arrays in an environment do not expect. *)
type stage =
  { lets : string
  ; array : string
  ; container : container
  ; stage_env : env
  ; failures : string list
    (* One variable for each copy that may be out of bounds. It holds a hash of the
       exception, or 0 if the copy raised none. *)
  }

(* A start or length in [0, bound], which every function here accepts. *)
let clamped value bound = [%string "((%{value} land max_int) mod (%{bound} + 1))"]

(* Like [clamped], but the result may also be -1 or [bound] + 1, which is out of
   bounds. [bound] may be -1, when it depends on a start that is out of bounds. *)
let around value bound = [%string "((%{value} land max_int) mod (%{bound} + 3) - 1)"]

(* Arrays of these are never flat, though some point to floats. Functions are left
   out because they all print the same, so a wrong copy of one would not show. *)
let element ctx =
  pick
    ctx
    ([ Int; Bool; Char; Int64; Option Float; Pair (Float, Int); Array Float ]
     @ if on "strings" then [ String ] else [])
;;

(* The compiler rejects an uninitialized array if its elements contain an OCaml
   value, even an [int]. *)
let may_be_uninitialized ctx elem_ty =
  List.for_all
    (function
      | Unboxed _ -> true
      | _ -> false)
    (leaves ctx elem_ty)
;;

(* [Array]'s functions for the type [elem]. The program defines them for each element
   type because a function cannot take elements of every layout. The erased version
   calls [Array] instead, so these must raise the same exceptions as [Array] and
   visit the elements in the same order. *)
let primitives ~uninitialized =
  let create ~count ~first =
    if uninitialized
    then [%string "(array_make_uninit %{count} : elem array)"]
    else [%string "(if %{count} = 0 then [||] else array_make %{count} %{first})"]
  in
  let built elem_at_index =
    [%string
      "if count = 0 then [||] else (let index = 0 in let made = array_make count \
       (%{elem_at_index}) in for index = 1 to count - 1 do array_set made index \
       (%{elem_at_index}) done; made)"]
  in
  let blit ~name ~source ~length ~primitive =
    ( name
    , [%string
        "let %{name} (a : elem %{source}) start (b : elem array) b_start count = if \
         count < 0 || start < 0 || b_start < 0 || start > %{length} a - count || b_start \
         > array_length b - count then invalid_arg \"Array.blit\"; %{primitive} a start \
         b b_start count"] )
  in
  [ "length", "let length (a : elem array) = array_length a"
  ; "get", "let get (a : elem array) index = array_get a index"
  ; "set", "let set (a : elem array) index value = array_set a index value"
  ; "make", "let make count (value : elem) = array_make count value"
  ; "init", [%string "let init count (f : int -> elem) = %{built \"f index\"}"]
  ; ( "map"
    , [%string
        "let map (f : elem -> elem) (a : elem array) = let count = array_length a in \
         %{built \"f (array_get a index)\"}"] )
  ; ( "mapi"
    , [%string
        "let mapi (f : int -> elem -> elem) (a : elem array) = let count = array_length \
         a in %{built \"f index (array_get a index)\"}"] )
  ; ( "copy"
    , [%string
        "let copy (a : elem array) = let count = array_length a in let made = %{create \
         ~count:\"count\" ~first:\"(array_get a 0)\"} in array_blit a 0 made 0 count; \
         made"] )
  ; ( "sub"
    , [%string
        "let sub (a : elem array) start count = if start < 0 || count < 0 || start > \
         array_length a - count then invalid_arg \"Array.sub\"; let made = %{create \
         ~count:\"count\" ~first:\"(array_get a start)\"} in array_blit a start made 0 \
         count; made"] )
  ; ( "append"
    , [%string
        "let append (a : elem array) (b : elem array) = let a_count = array_length a in \
         let count = a_count + array_length b in let made = %{create ~count:\"count\" \
         ~first:\"(if a_count = 0 then array_get b 0 else array_get a 0)\"} in \
         array_blit a 0 made 0 a_count; array_blit b 0 made a_count (count - a_count); \
         made"] )
  ; blit ~name:"blit" ~source:"array" ~length:"array_length" ~primitive:"array_blit"
  ; blit ~name:"iblit" ~source:"iarray" ~length:"iarray_length" ~primitive:"iarray_blit"
  ; ( "fill"
    , "let fill (a : elem array) start count value = if start < 0 || count < 0 || start \
       > array_length a - count then invalid_arg \"Array.fill\"; for index = start to \
       start + count - 1 do array_set a index value done" )
  ; ( "iteri"
    , "let iteri f (a : elem array) = for index = 0 to array_length a - 1 do f index \
       (array_get a index) done" )
  ; ( "fold_left"
    , "let fold_left (f : _ -> elem -> _) init a = let acc = ref init in for index = 0 \
       to array_length a - 1 do acc := f !acc (array_get a index) done; !acc" )
  ; ( "fold_right"
    , "let fold_right (f : elem -> _ -> _) a init = let acc = ref init in for index = \
       array_length a - 1 downto 0 do acc := f (array_get a index) !acc done; !acc" )
  ]
;;

let on_primitives ctx elem_ty =
  let uninitialized = may_be_uninitialized ctx elem_ty && flip ctx in
  let module_name = fresh ctx "Prim" in
  { (plain elem_ty) with
    module_name = ox_syntax module_name "Array"
  ; primitives = primitives ~uninitialized
  }
;;

(* Defines [c]'s module around [body], with only the functions that [body] calls, to
   keep programs small. *)
let with_module c body =
  if c.primitives = [] || !erase
  then body
  else (
    let called (name, _) =
      let call = [%string "%{c.module_name}.%{name}"] in
      Text.mentions body call || Emi.replacement_mentions call
    in
    let definitions = List.map snd (List.filter called c.primitives) in
    [%string
      "let module %{c.module_name} = struct type elem = %{c.elem_ty#Ty} %{String.concat \
       \" \" definitions} end in %{body}"])
;;

(* The type annotation is for elements such as [raise Exit]: without it, the compiler
   does not know their layout. *)
let literal_elems env gen c count =
  let elem _ = [%string "(%{gen.expr env c.elem_ty} : %{c.elem_ty#Ty})"] in
  String.concat "; " (List.init count elem)
;;

(* Mostly a literal, which keeps programs small. *)
let position_value ctx env gen =
  if flip ~p:0.3 ctx then gen.expr env Int else string_of_int (int_in ctx 0 15)
;;

(* A value that differs from one index to the next for most types, so that a copy from
   a wrong place shows. *)
let rec indexed ctx ty index =
  let part part_ty = indexed ctx part_ty index in
  match ty with
  | Int -> index
  | Bool -> [%string "(%{index} land 1 = 0)"]
  | Char -> [%string "(Char.chr (%{index} land 255))"]
  | String -> [%string "(string_of_int %{index})"]
  | Int64 -> [%string "(Int64.of_int %{index})"]
  | Float -> [%string "(Float.of_int %{index})"]
  | Num _ | Unboxed _ -> convert Int ty index
  | Unboxed_bool ->
    [%string "(if %{part Bool} then %{unboxed_bool true} else %{unboxed_bool false})"]
  | Unboxed_unit -> unboxed_unit ()
  | Option inner -> [%string "(Some %{part inner})"]
  | List inner -> [%string "[ %{part inner} ]"]
  | Pair (first, second) -> [%string "(%{part first}, %{part second})"]
  | Array inner -> [%string "(array_make 1 %{part inner})"]
  | Unboxed_tuple component_tys -> unboxed_tuple (List.map part component_tys)
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record_unboxed_product fields -> Literal.unboxed_record (field_values part fields)
     | Record _ | Variant _ -> Literal.literal ctx ty)
  | Arrow _ | Or_null _ -> Literal.literal ctx ty
;;

(* A fresh array, so that the steps after it may write to it. *)
let source ctx env gen c =
  let expr = gen.expr in
  let m = c.module_name in
  let array = fresh ctx "a" in
  (* An array of more than 256 words is allocated in the major heap, where blit and
     fill take other paths in the runtime. Elements such as [int8#] are packed, so
     their arrays stay smaller than that. *)
  let length () =
    let value = position_value ctx env gen in
    let short =
      if without_dead_code ()
      then [%string "(1 + (%{value} land 7))"]
      else [%string "(%{value} land 7)"]
    in
    let usual = [%string "(4 + (%{value} land 7))"] in
    let long = [%string "(257 + (%{value} land 255))"] in
    pick
      ctx
      (List.init 20 (fun i -> if i < 5 then short else if i < 19 then usual else long))
  in
  let init () =
    let length = length () in
    let index = fresh ctx "i" in
    let elem =
      if flip ~p:0.75 ctx
      then indexed ctx c.elem_ty index
      else
        expr (bind_varying (closure env) index Int) c.elem_ty
        |> Used_params.all ctx c.elem_ty [ index, Int ]
    in
    [%string "(%{m}.init %{length} (fun (%{index} : int) -> %{elem}))"]
  in
  let value =
    choose
      ctx
      ([ (fun () ->
           let length = length () in
           let elem = expr env c.elem_ty in
           [%string "(%{m}.make %{length} %{elem})"])
       ; init
       ; init
       ; init
       ; (fun () ->
           let elems = literal_elems env gen c (int_in ctx 1 4) in
           if c.primitives = []
           then [%string "(%{m}.of_list [ %{elems} ])"]
           else [%string "[| %{elems} |]"])
       ]
       @
       if c.module_name <> "Float.Array"
       then [ (fun () -> [%string "(%{m}.copy %{expr env (Array c.elem_ty)})"]) ]
       else
         [ (fun () ->
             [%string
               "(Float.Array.map_from_array (fun (x : float) -> x) %{expr env (Array \
                Float)})"])
         ])
  in
  { lets = [%string "let %{array} : %{c.array_ty} = %{value} in "]
  ; array
  ; container = c
  ; stage_env = env
  ; failures = []
  }
;;

type blit_source =
  { setup : string
  ; src : string
  ; src_length : string
  ; blit : string
  ; original_element : string -> string
    (* The element of [src] at an index, as it was before the blit. *)
  }

(* [next] is the array the blit writes to, a copy of [array]. *)
let blit_source ctx gen { array; container = c; stage_env = env; _ } next =
  let m = c.module_name in
  let mutable_source ?(setup = "") ~unchanged src =
    { setup
    ; src
    ; src_length = [%string "%{m}.length %{src}"]
    ; blit = m ^ ".blit"
    ; original_element = (fun index -> [%string "%{m}.get %{unchanged} %{index}"])
    }
  in
  choose
    ctx
    ([ (fun () -> mutable_source ~unchanged:array next)
     ; (fun () -> mutable_source ~unchanged:array next)
     ; (fun () -> mutable_source ~unchanged:array next)
     ; (fun () -> mutable_source ~unchanged:array next)
     ; (fun () -> mutable_source ~unchanged:array array)
     ; (fun () ->
         let other = source ctx env gen c in
         mutable_source ~setup:other.lets ~unchanged:other.array other.array)
     ]
     @
     if c.primitives = []
     then []
     else
       [ (fun () ->
           let src = fresh ctx "ia" in
           let count = int_in ctx 1 4 in
           let elems = literal_elems env gen c count in
           let literal =
             ox_syntax [%string "[: %{elems} :]"] [%string "[| %{elems} |]"]
           in
           let kind = ox_syntax "iarray" "array" in
           { setup = [%string "let %{src} : %{c.elem_ty#Ty} %{kind} = %{literal} in "]
           ; src
           ; src_length = string_of_int count
           ; blit = ox_syntax (m ^ ".iblit") "Array.blit"
           ; original_element =
               (fun index ->
                 [%string "%{ox_syntax \"iarray_get\" \"Array.get\"} %{src} %{index}"])
           })
       ])
;;

(* Two ranges inside a short array rarely overlap, so this adds at least four elements.
   They come from [indexed], so that a wrong copy shows. *)
let lengthened ctx gen stage =
  let { array; container = c; stage_env = env; _ } = stage in
  let m = c.module_name in
  let longer = fresh ctx "a" in
  let index = fresh ctx "i" in
  let count = position_value ctx env gen in
  let elem = indexed ctx c.elem_ty index in
  { stage with
    lets =
      [%string
        "%{stage.lets}let %{longer} : %{c.array_ty} = %{m}.append %{array} (%{m}.init (4 \
         + (%{count} land 7)) (fun (%{index} : int) -> %{elem})) in "]
  ; array = longer
  }
;;

(* Each step writes only to an array it has just made. *)
let step ctx gen stage =
  let expr = gen.expr in
  let { array; container = c; stage_env = env; _ } = stage in
  let m = c.module_name in
  let next = fresh ctx "a" in
  let length = [%string "%{m}.length %{array}"] in
  let elem_var = fresh ctx "x" in
  let made ?(before = "") value c' =
    { stage with
      lets = [%string "%{stage.lets}%{before}let %{next} : %{c'.array_ty} = %{value} in "]
    ; array = next
    ; container = c'
    }
  in
  let then_run code stage = { stage with lets = stage.lets ^ code } in
  let copied () = made [%string "%{m}.copy %{array}"] c in
  let mapped result_c =
    let body =
      expr (bind (closure env) elem_var c.elem_ty) result_c.elem_ty
      |> Used_params.all ctx result_c.elem_ty [ elem_var, c.elem_ty ]
    in
    [%string "(fun (%{elem_var} : %{c.elem_ty#Ty}) -> %{body})"]
  in
  (* A range is sometimes out of bounds, because the exception must be the same with
     every compiler and the array must not change. *)
  let ranged operation =
    let out_of_bounds = flip ~p:0.2 ctx in
    let position bound =
      (if out_of_bounds then around else clamped) (position_value ctx env gen) bound
    in
    let count longest =
      if out_of_bounds || flip ~p:0.3 ctx then position longest else longest
    in
    if out_of_bounds
    then (
      let failure = fresh ctx "e" in
      let stage = operation ~position ~count ~failure:(Some failure) in
      { stage with
        stage_env = bind env failure Int
      ; failures = failure :: stage.failures
      })
    else operation ~position ~count ~failure:None
  in
  (* Prints a failure if an element of [next] is not the one that [expected] gives for
     its index. Few of the reads generated later would show a wrong copy. The
     collection comes first, to find a pointer that the copy did not record. *)
  let checked ~count ~expected stage =
    if not (!checks_on && flip ~p:0.95 ctx)
    then stage
    else (
      let index = fresh ctx "i" in
      let show = fresh ctx "h" in
      let collect = Effects.collection ctx in
      then_run
        [%string
          "%{collect}let %{show} = %{Printer.short_printer c.elem_ty} in check_copy \
           %{count} (fun %{index} -> %{show} (%{m}.get %{next} %{index})) (fun %{index} \
           -> %{show} (%{expected index})); "]
        stage)
  in
  let written mutation =
    copied ()
    |> checked ~count:[%string "(%{length})"] ~expected:(fun index ->
      [%string "%{m}.get %{array} %{index}"])
    |> then_run [%string "%{mutation}; "]
  in
  let unless_failed failure count =
    match failure with
    | None -> count
    | Some failure -> [%string "(if %{failure} = 0 then %{count} else 0)"]
  in
  let written_range ~before ~failure mutation =
    copied ()
    |> then_run
         (match failure with
          | None -> [%string "%{before}%{mutation}; "]
          | Some failure ->
            [%string
              "%{before}let %{failure} = (try %{mutation}; 0 with Invalid_argument \
               message -> Hashtbl.hash message) in "])
  in
  let sub ~position ~count ~failure =
    let start = fresh ctx "o" in
    let sub_length = fresh ctx "o" in
    let start_value = position length in
    let length_value = count [%string "(%{length} - %{start})"] in
    let before =
      [%string "let %{start} = %{start_value} in let %{sub_length} = %{length_value} in "]
    in
    let value = [%string "%{m}.sub %{array} %{start} %{sub_length}"] in
    (match failure with
     | None -> made ~before value c
     | Some failure ->
       { stage with
         lets =
           [%string
             "%{stage.lets}%{before}let (%{next} : %{c.array_ty}), %{failure} = (try \
              %{value}, 0 with Invalid_argument message -> %{array}, Hashtbl.hash \
              message) in "]
       ; array = next
       })
    |> checked ~count:(unless_failed failure sub_length) ~expected:(fun index ->
      [%string "%{m}.get %{array} (%{start} + %{index})"])
  in
  let blit ~position ~count ~failure =
    let { setup; src; src_length; blit; original_element } =
      blit_source ctx gen stage next
    in
    let src_pos = fresh ctx "o" in
    let dst_pos = fresh ctx "o" in
    let blit_length = fresh ctx "o" in
    (* Two starts that are close together make ranges that overlap when [src] is
       [next]. Drawn on their own, both starts are often 0. *)
    let starts =
      if flip ~p:(if src = next then 0.9 else 0.5) ctx
      then (
        let src_first = flip ctx in
        let first, second = if src_first then src_pos, dst_pos else dst_pos, src_pos in
        let first_length, second_length =
          if src_first then src_length, length else length, src_length
        in
        let first_value = position [%string "(min 2 (%{first_length}))"] in
        let distance = position_value ctx env gen in
        [%string
          "let %{first} = %{first_value} in let %{second} = min (%{first} + 1 + \
           (%{distance} land 1)) (%{second_length}) in "])
      else (
        let src_value = position src_length in
        let dst_value = position length in
        [%string "let %{src_pos} = %{src_value} in let %{dst_pos} = %{dst_value} in "])
    in
    let length_value =
      count [%string "(min (%{src_length} - %{src_pos}) (%{length} - %{dst_pos}))"]
    in
    written_range
      ~before:[%string "%{setup}%{starts}let %{blit_length} = %{length_value} in "]
      ~failure
      [%string "%{blit} %{src} %{src_pos} %{next} %{dst_pos} %{blit_length}"]
    |> checked ~count:[%string "(%{length})"] ~expected:(fun index ->
      let copied = unless_failed failure blit_length in
      let src_index = [%string "(%{src_pos} + %{index} - %{dst_pos})"] in
      [%string
        "if %{index} >= %{dst_pos} && %{index} < %{dst_pos} + %{copied} then \
         %{original_element src_index} else %{m}.get %{array} %{index}"])
  in
  let fill ~position ~count ~failure =
    let start = fresh ctx "o" in
    let fill_length = fresh ctx "o" in
    let filler = fresh ctx "x" in
    let start_value = position length in
    let length_value = count [%string "(%{length} - %{start})"] in
    let filler_value = expr env c.elem_ty in
    written_range
      ~before:
        [%string
          "let %{start} = %{start_value} in let %{fill_length} = %{length_value} in let \
           %{filler} : %{c.elem_ty#Ty} = %{filler_value} in "]
      ~failure
      [%string "%{m}.fill %{next} %{start} %{fill_length} %{filler}"]
    |> checked ~count:[%string "(%{length})"] ~expected:(fun index ->
      let filled = unless_failed failure fill_length in
      [%string
        "if %{index} >= %{start} && %{index} < %{start} + %{filled} then %{filler} else \
         %{m}.get %{array} %{index}"])
  in
  let result =
    choose
      ctx
      (List.init 5 (fun _ () -> ranged blit)
       @ [ (fun () -> ranged sub)
         ; (fun () -> ranged fill)
         ; (fun () ->
             let before, other =
               if flip ctx
               then "", array
               else (
                 let other = source ctx env gen c in
                 other.lets, other.array)
             in
             made ~before [%string "%{m}.append %{array} %{other}"] c
             |> checked ~count:[%string "(%{m}.length %{next})"] ~expected:(fun index ->
               [%string
                 "if %{index} < %{length} then %{m}.get %{array} %{index} else %{m}.get \
                  %{other} (%{index} - %{length})"]))
         ; (fun () -> made [%string "%{m}.map %{mapped c} %{array}"] c)
         ; (fun () ->
             let index = fresh ctx "i" in
             let body =
               expr
                 (bind_varying (bind_varying (closure env) index Int) elem_var c.elem_ty)
                 c.elem_ty
               |> Used_params.all ctx c.elem_ty [ index, Int; elem_var, c.elem_ty ]
             in
             made
               [%string
                 "%{m}.mapi (fun (%{index} : int) (%{elem_var} : %{c.elem_ty#Ty}) -> \
                  %{body}) %{array}"]
               c)
         ; (fun () ->
             let index = fresh ctx "i" in
             written
               [%string
                 "for %{index} = 0 to %{length} - 1 do %{m}.set %{next} %{index} \
                  (%{m}.get %{array} (%{length} - 1 - %{index})) done"])
         ; (fun () ->
             let index = fresh ctx "i" in
             let current = [%string "(%{m}.get %{next} %{index})"] in
             let body =
               expr (bind (bind_varying env index Int) current c.elem_ty) c.elem_ty
             in
             written
               [%string
                 "for %{index} = 0 to %{length} - 1 do %{m}.set %{next} %{index} %{body} \
                  done"])
         ]
       @ (if c.primitives = []
          then
            [ (fun () ->
                let other = source ctx env gen c in
                made
                  ~before:other.lets
                  [%string "%{m}.concat [ %{array}; %{other.array}; %{array} ]"]
                  c)
            ]
          else [])
       @ (if first_order c.elem_ty && c.primitives = []
          then [ (fun () -> written [%string "%{m}.stable_sort compare %{next}"]) ]
          else [])
       @
       match c.module_name, c.elem_ty with
       | _ when c.primitives <> [] ->
         [ (fun () ->
             let index = fresh ctx "i" in
             let to_float = mapped (plain Float) in
             made
               [%string
                 "Array.init (%{length}) (fun %{index} -> %{to_float} (%{m}.get %{array} \
                  %{index}))"]
               (plain Float))
         ]
       | "Array", Float ->
         [ (fun () ->
             made [%string "Float.Array.map_from_array %{mapped floats} %{array}"] floats)
         ]
       | "Array", _ ->
         [ (fun () ->
             let floats_c = plain Float in
             made [%string "Array.map %{mapped floats_c} %{array}"] floats_c)
         ]
       | _ ->
         [ (fun () ->
             let floats_c = plain Float in
             made
               [%string "Float.Array.map_to_array %{mapped floats_c} %{array}"]
               floats_c)
         ])
  in
  then_run (Effects.collection ctx) result
;;

let reduce ctx ty gen { array; container = c; stage_env = env; _ } =
  let expr = gen.expr in
  let m = c.module_name in
  let length = [%string "%{m}.length %{array}"] in
  let elem_var = fresh ctx "x" in
  let acc = fresh ctx "acc" in
  let step_env = bind (bind (closure env) acc ty) elem_var c.elem_ty in
  let step () =
    expr step_env ty |> Used_params.all ctx ty [ acc, ty; elem_var, c.elem_ty ]
  in
  let general =
    [ (fun () ->
        let step = step () in
        let init = expr env ty in
        [%string
          "%{m}.fold_left (fun (%{acc} : %{ty#Ty}) (%{elem_var} : %{c.elem_ty#Ty}) -> \
           %{step}) %{init} %{array}"])
    ; (fun () ->
        let step = step () in
        let init = expr env ty in
        [%string
          "%{m}.fold_right (fun (%{elem_var} : %{c.elem_ty#Ty}) (%{acc} : %{ty#Ty}) -> \
           %{step}) %{array} %{init}"])
    ; (fun () ->
        let empty = (if without_dead_code () then gen.leaf else expr) env ty in
        let index = expr env Int in
        let body = expr (bind env elem_var c.elem_ty) ty in
        [%string
          "(if %{length} = 0 then %{empty} else let %{elem_var} = %{m}.get %{array} \
           ((%{index} land max_int) mod %{length}) in %{body})"])
    ; (fun () ->
        let result = fresh ctx "r" in
        let index = fresh ctx "i" in
        let init = expr env ty in
        let body =
          expr
            (bind
               (bind_varying (bind (closure env) [%string "!%{result}"] ty) index Int)
               elem_var
               c.elem_ty)
            ty
          |> Used_params.all ctx ty [ index, Int; elem_var, c.elem_ty ]
        in
        [%string
          "(let %{result} = ref (%{init} : %{ty#Ty}) in %{m}.iteri (fun (%{index} : int) \
           (%{elem_var} : %{c.elem_ty#Ty}) -> %{result} := %{body}) %{array}; \
           !%{result})"])
    ]
  in
  let predicate () =
    let body =
      expr (bind (closure env) elem_var c.elem_ty) Bool
      |> Used_params.all ctx Bool [ elem_var, c.elem_ty ]
    in
    [%string "(fun (%{elem_var} : %{c.elem_ty#Ty}) -> %{body})"]
  in
  let specific =
    match ty with
    | Int -> [ (fun () -> length) ]
    | Float when c.elem_ty = Float ->
      [ (fun () -> [%string "%{m}.fold_left ( +. ) 0. %{array}"]) ]
    | Bool when c.primitives = [] ->
      [ (fun () -> [%string "%{m}.exists %{predicate ()} %{array}"])
      ; (fun () -> [%string "%{m}.for_all %{predicate ()} %{array}"])
      ]
      @
      if first_order c.elem_ty
      then [ (fun () -> [%string "%{m}.mem %{expr env c.elem_ty} %{array}"]) ]
      else []
    | _ -> []
  in
  choose ctx (general @ specific)
;;

(* A hash of all elements and all exceptions. [reduce] often reads only one element,
   so it would miss most wrong copies. *)
let digest { array; container = c; failures; _ } =
  let elements =
    if c.module_name = "Float.Array"
    then [%string "(Float.Array.map_to_array (fun (x : float) -> x) %{array})"]
    else array
  in
  let elements_hash =
    [%string "Hashtbl.hash (%{Printer.short_printer (Array c.elem_ty)} %{elements})"]
  in
  "(" ^ String.concat " + " (elements_hash :: failures) ^ ")"
;;

(* An element type for an array, but [Int] instead of an unboxed record with a
   function in it, because the function would not show in the output. *)
let printable_elem ctx =
  let elem_ty = decode_elem ctx 1 in
  if List.for_all marshalable (leaves ctx elem_ty) then elem_ty else Int
;;

let result ctx ty gen stage =
  let both_results_run =
    (not (without_dead_code ())) || Branches.can_compare_unknown stage.stage_env
  in
  if not (!checks_on && flip ctx && both_results_run)
  then reduce ctx ty gen stage
  else if ty = Int
  then digest stage
  else (
    let { Branches.condition; if_true; if_false } =
      Branches.on_value ctx stage.stage_env [%string "(%{digest stage} land 1 = 0)"]
    in
    let reduced = reduce ctx ty gen { stage with stage_env = if_true } in
    let other = gen.expr if_false ty in
    [%string "(if %{condition} then %{reduced} else %{other})"])
;;

let pipeline ctx env ty gen =
  let c =
    if !ox_mode && flip ~p:0.75 ctx
    then on_primitives ctx (if flip ctx then printable_elem ctx else element ctx)
    else (
      let elem_ty = if flip ~p:0.6 ctx then Float else element ctx in
      if elem_ty = Float && flip ctx then floats else plain elem_ty)
  in
  let stage = ref (source ctx env gen c) in
  ignore
    (repeat ctx 0 2 (fun _ ->
       let longer = if flip ctx then lengthened ctx gen !stage else !stage in
       stage := step ctx gen longer));
  let result = result ctx ty gen !stage in
  let body = !stage.lets ^ result in
  "(" ^ with_module c body ^ ")"
;;

(* The body of a helper that makes an array from [a] and an int [k], and where each
   element of that array must come from. *)
type polymorphic_copy =
  { body : string
  ; copy_length : string (* with the length of [a] as [n] *)
  ; bound : string (* [k] is reduced to [0, bound) *)
  ; origin : string (* the index in [a] of element [i], given [n] and the reduced [k] *)
  }

let rotated body = { body; copy_length = "n"; bound = "n"; origin = "(i + k) mod n" }

let polymorphic_copies =
  [ rotated
      "let n = Array.length a in if n = 0 then a else (let k = (k land max_int) mod n in \
       Array.append (Array.sub a k (n - k)) (Array.sub a 0 k))"
  ; { body =
        "let b = Array.copy a in let n = Array.length b in (if n > 0 then (let k = (k \
         land max_int) mod n in Array.blit b 0 b k (n - k))); b"
    ; copy_length = "n"
    ; bound = "n"
    ; origin = "if i < k then i else i - k"
    }
  ; { body =
        "let b = Array.copy a in let n = Array.length b in (if n > 0 then (let k = (k \
         land max_int) mod n in array_blit b k b 0 (n - k))); b"
    ; copy_length = "n"
    ; bound = "n"
    ; origin = "if i + k < n then i + k else i"
    }
  ; { body =
        "let n = Array.length a in if n = 0 then a else (let b = array_make (2 * n) \
         a.(0) in array_blit a 0 b ((k land max_int) mod (n + 1)) n; b)"
    ; copy_length = "2 * n"
    ; bound = "n + 1"
    ; origin = "if i >= k && i < k + n then i - k else 0"
    }
  ; { body =
        "let b = Array.copy a in let n = Array.length b in (if n > 0 then (let i = (k \
         land max_int) mod n in let t = b.(i) in b.(i) <- b.(n - 1 - i); b.(n - 1 - i) \
         <- t)); b"
    ; copy_length = "n"
    ; bound = "n"
    ; origin = "if i = k || i = n - 1 - k then n - 1 - i else i"
    }
  ; { body =
        "let b = Array.append a a in let n = Array.length a in (if n > 0 then Array.fill \
         b ((k land max_int) mod n) n b.(n - 1)); b"
    ; copy_length = "2 * n"
    ; bound = "n"
    ; origin = "if i >= k && i < k + n then n - 1 else i mod n"
    }
  ; rotated
      "Array.init (Array.length a) (fun i -> a.((i + (k land max_int) mod (Array.length \
       a)) mod Array.length a))"
  ]
;;

(* A polymorphic helper must check at run time whether its array is flat, unless
   it is inlined or specialized where the element type is known. *)
let polymorphic ctx env ty gen =
  let helper = fresh ctx "h" in
  let check = fresh ctx "check" in
  let { body; copy_length; bound; origin } = pick ctx polymorphic_copies in
  let attr = pick ctx [ ""; "[@inline]"; "[@inline never]" ] in
  let checked = !checks_on && flip ~p:0.95 ctx in
  let check_definition =
    if checked
    then
      [%string
        "let %{check} show a k b = let n = Array.length a in let k = (k land max_int) \
         mod (max 1 (%{bound})) in check_copy (%{copy_length}) (fun i -> show b.(i)) \
         (fun i -> show a.(%{origin})) in "]
    else ""
  in
  let call () =
    pick
      ctx
      [ helper
      ; [%string "(%{helper} [@inlined never])"]
      ; [%string "(%{helper} [@inlined])"]
      ]
  in
  let apply stage =
    let result = fresh ctx "r" in
    let shift = fresh ctx "o" in
    let head = call () in
    let shift_value = position_value ctx stage.stage_env gen in
    let check_call =
      if checked
      then
        [%string
          "%{check} %{Printer.short_printer stage.container.elem_ty} %{stage.array} \
           %{shift} %{result}; "]
      else ""
    in
    { stage with
      lets =
        [%string
          "%{stage.lets}let %{shift} = %{shift_value} in let %{result} = %{head} \
           %{stage.array} %{shift} in %{check_call}"]
    ; array = result
    }
  in
  let others = apply (source ctx env gen (plain (element ctx))) in
  let other_result = fresh ctx "y" in
  let other_value = result ctx ty gen others in
  let float_env = bind others.stage_env other_result ty in
  let float_stage = apply (source ctx float_env gen (plain Float)) in
  [%string
    "(let%{attr} %{helper} : 'a. 'a array -> int -> 'a array = fun a k -> %{body} in \
     %{check_definition}%{others.lets}let %{other_result} : %{ty#Ty} = %{other_value} in \
     %{float_stage.lets}%{result ctx ty gen float_stage})"]
;;

(* Erased, the unboxed float array is a float array. *)
let unboxed_floats ctx env gen =
  let expr = gen.expr in
  let count = fresh ctx "n" in
  let array = fresh ctx "u" in
  let shift = fresh ctx "s" in
  let index = fresh ctx "i" in
  let length = expr env Int in
  let init = expr env Float in
  let shift_value = expr env Int in
  let body = expr (bind_varying env index Int) Float in
  let read = expr env Int in
  let array_ty = Array unboxed_float in
  [%string
    "(let %{count} = 1 + (%{length} land 7) in let %{array} : %{array_ty#Ty} = \
     array_make %{count} (unbox_float %{init}) in let %{shift} = (%{shift_value} land \
     max_int) mod %{count} in for %{index} = 0 to %{count} - 1 do array_set %{array} \
     %{index} (fu_add (array_get %{array} ((%{index} + %{shift}) mod %{count})) \
     (unbox_float %{body})) done; box_float (array_get %{array} ((%{read} land max_int) \
     mod %{count})))"]
;;

let forms ctx env ty gen =
  if on "arrayops" && not (restricted ty)
  then
    boost
      ([ form "array_operations" (fun () -> pipeline ctx env ty gen)
       ; form "polymorphic_array_operations" (fun () -> polymorphic ctx env ty gen)
       ]
       @
       if ty = Float && !ox_mode
       then [ form "unboxed_float_array" (fun () -> unboxed_floats ctx env gen) ]
       else [])
  else []
;;
