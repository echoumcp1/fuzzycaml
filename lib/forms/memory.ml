open Config
open Ty
open Ctx
open Env

let externals = ref []

let primitive value_ty name ty =
  let fn =
    String.map
      (fun c -> if c = '#' then '\'' else c)
      [%string "%{num_name value_ty}_%{name}"]
  in
  if not (List.mem_assoc fn !externals)
  then
    externals
    := (fn, Printf.sprintf "external %s : %s = \"%%%s\"\n" fn ty name) :: !externals;
  fn
;;

let declarations () = String.concat "" (List.rev_map snd !externals)

(* The erased version has no unboxed numbers. *)
let number ty = if !erase then boxed_of ty else ty

let byte_swap ty value =
  let ty = number ty in
  let name =
    match ty with
    | Int -> "bswap16"
    | Num Int32 -> "bswap_int32"
    | Int64 -> "bswap_int64"
    | Num Nativeint -> "bswap_native"
    | _ -> num_name ty ^ "_bswap"
  in
  let swap = primitive ty name [%string "%{ty#Ty} -> %{ty#Ty}"] in
  [%string "(%{swap} %{value})"]
;;

(* In props mode upstream OCaml compiles the erased version, and it has only the 16-bit
   access on [int]. *)
let widths ~store = function
  | Int when !props -> [ "16" ]
  | Int -> if store then [ "8"; "16" ] else [ "16"; "i8"; "i16" ]
  | Num Int8 | Unboxed Int8_u -> [ (if store then "8" else "i8") ]
  | Num Int16 | Unboxed Int16_u -> [ (if store then "16" else "i16") ]
  | Num Int32 | Unboxed Int32_u -> [ "32" ]
  | Num Float32 | Unboxed Float32_u -> [ "f32" ]
  | Int64 | Unboxed Int64_u -> [ "64" ]
  | _ -> []
;;

let is_accessed ty = widths ~store:false ty <> []

let accessed () =
  List.filter is_accessed ([ Int; Int64 ] @ if on "numbers" then newer_numbers else [])
;;

(* [create] must return at least [padding] bytes, so that unsafe accesses stay in bounds.
   *)
type container =
  { name : string
  ; container_ty : string
  ; writable : bool
  ; create : unit -> string
  ; length : string -> string
  ; contents : (string -> string) option
  }

let padding = 16

let accessor ctx container ty ~index_ty ~unsafe ~store =
  let width = pick ctx (widths ~store ty) in
  let ty = number ty in
  let unboxed_suffix =
    match ty with
    | Unboxed _ -> "#"
    | _ -> ""
  in
  let indexed = if index_ty = Int then "" else "_indexed_by_" ^ num_name index_ty in
  let unsafe = if unsafe then "u" else "" in
  let operation = if store then "set" else "get" in
  let result = if store then [%string "%{ty#Ty} -> unit"] else show_ty ty in
  primitive
    ty
    [%string
      "caml_%{container.name}_%{operation}%{width}%{unsafe}%{unboxed_suffix}%{indexed}"]
    [%string "%{container.container_ty} -> %{index_ty#Ty} -> %{result}"]
;;

let index_type ctx =
  let ty =
    pick
      ctx
      (Int
       ::
       (if on "numbers"
        then
          List.map
            (fun number -> Unboxed number)
            [ Int8_u; Int16_u; Int32_u; Int64_u; Nativeint_u ]
        else []))
  in
  if !erase then Int else ty
;;

let near ctx base =
  let index_ty = index_type ctx in
  let offset = pick ctx [ 0; 0; 1; 2; 4; 8 ] in
  index_ty, convert Int index_ty [%string "(%{base} + %{offset#Int})"]
;;

let anywhere ctx env gen =
  let index_ty = index_type ctx in
  let index = fresh ctx "j" in
  let value =
    (* The erased index is an [int], which cannot hold every value of the unboxed index
       types. *)
    if !props || flip ctx
    then convert Int index_ty [%string "((%{gen.expr env Int} land 31) - 4)"]
    else gen.expr env index_ty
  in
  index_ty, index, [%string "let %{index} : %{index_ty#Ty} = %{value} in "]
;;

let maybe_swapped ctx ty value =
  if is_float ty || not (flip ~p:0.25 ctx) then value else byte_swap ty value
;;

let load ctx env gen container memory base ty =
  if flip ~p:0.2 ctx
  then (
    let index_ty, index, bind_index = anywhere ctx env gen in
    let get = accessor ctx container ty ~index_ty ~unsafe:false ~store:false in
    let other = gen.expr env ty in
    [%string
      "(%{bind_index}try %{get} %{memory} %{index} with Invalid_argument _ -> %{other})"])
  else (
    let index_ty, index = near ctx base in
    let get = accessor ctx container ty ~index_ty ~unsafe:(flip ctx) ~store:false in
    maybe_swapped ctx ty [%string "(%{get} %{memory} %{index})"])
;;

let store ctx env gen container memory base =
  let ty = pick ctx (accessed ()) in
  let value = fresh ctx "w" in
  (* The bits of a NaN are unspecified, and a load can make them visible. So stored floats
     are converted from integers. *)
  let stored =
    if is_float ty
    then convert Int ty (gen.expr env Int)
    else maybe_swapped ctx ty (gen.expr env ty)
  in
  let bind_value = [%string "let %{value} : %{ty#Ty} = %{stored} in "] in
  if flip ~p:0.2 ctx
  then (
    let index_ty, index, bind_index = anywhere ctx env gen in
    let set = accessor ctx container ty ~index_ty ~unsafe:false ~store:true in
    [%string
      "%{bind_index}%{bind_value}(try %{set} %{memory} %{index} %{value} with \
       Invalid_argument _ -> ())"])
  else (
    let index_ty, index = near ctx base in
    let set = accessor ctx container ty ~index_ty ~unsafe:(flip ctx) ~store:true in
    [%string "%{bind_value}%{set} %{memory} %{index} %{value}"])
;;

let accesses ctx env ty gen container =
  let memory = fresh ctx "m" in
  let created = container.create () in
  let base value =
    let base = fresh ctx "i" in
    ( base
    , [%string
        "let %{base} = (%{value} land 63) mod (%{container.length memory} - %{padding - \
         1#Int}) in "] )
  in
  let first, bind_first = base (gen.expr env Int) in
  let reading env base =
    if flip ctx
    then (
      let ty = pick ctx (accessed ()) in
      let index_ty, index = near ctx base in
      let get = accessor ctx container ty ~index_ty ~unsafe:(flip ctx) ~store:false in
      bind env [%string "(%{get} %{memory} %{index})"] ty)
    else env
  in
  let env = reading env first in
  let step _ =
    if flip ~p:0.4 ctx
    then (
      let loop_var = fresh ctx "l" in
      let count = int_in ctx 0 20 in
      let stride = pick ctx [ 1; 2; 4; 8 ] in
      let inner, bind_inner =
        base [%string "(%{first} + (%{loop_var} * %{stride#Int}))"]
      in
      let loop_env = reading (bind_varying env loop_var Int) inner in
      [%string
        "for %{loop_var} = 0 to %{count#Int} do %{bind_inner}%{store ctx loop_env gen \
         container memory inner} done; "])
    else [%string "(%{store ctx env gen container memory first}); "]
  in
  let steps = if container.writable then List.init (int_in ctx 0 2) step else [] in
  let result =
    match container.contents with
    | Some contents when ty = String -> contents memory
    | _ -> load ctx env gen container memory first ty
  in
  [%string
    "(let %{memory} = %{created} in %{bind_first}%{String.concat \"\" steps}%{result})"]
;;

let bytes ctx env gen =
  let create () =
    choose
      ctx
      [ (fun () ->
          [%string "Bytes.of_string (%{gen.expr env String} ^ \"0123456789abcdef\")"])
      ; (fun () -> [%string "Bytes.make %{padding#Int} %{gen.expr env Char}"])
      ; (fun () ->
          let size = gen.expr env Int in
          [%string "Bytes.make (%{padding#Int} + (%{size} land 31)) %{gen.expr env Char}"])
      ]
  in
  { name = "bytes"
  ; container_ty = "bytes"
  ; writable = true
  ; create
  ; length = (fun memory -> [%string "Bytes.length %{memory}"])
  ; contents = Some (fun memory -> [%string "Bytes.to_string %{memory}"])
  }
;;

let string ctx env gen =
  let create () =
    choose
      ctx
      [ (fun () -> [%string "(%{gen.expr env String} ^ \"0123456789abcdef\")"])
      ; (fun () ->
          Printf.sprintf "%S" (String.init 24 (fun _ -> Char.chr (int_in ctx 0 255))))
      ]
  in
  { name = "string"
  ; container_ty = "string"
  ; writable = false
  ; create
  ; length = (fun memory -> [%string "String.length %{memory}"])
  ; contents = None
  }
;;

(* A view that starts inside another bigstring gives data that is not aligned. *)
let bigstring ctx env gen =
  let create () =
    let index = fresh ctx "i" in
    let size = gen.expr env Int in
    let init =
      gen.expr (bind_varying (closure env) index Int) Char
      |> Used_params.all ctx Char [ index, Int ]
    in
    let skipped = int_in ctx 0 7 in
    let whole =
      [%string
        "Bigarray.Array1.init Bigarray.char Bigarray.c_layout (%{padding + skipped#Int} \
         + (%{size} land 31)) (fun (%{index} : int) -> %{init})"]
    in
    if skipped = 0
    then whole
    else (
      let outer = fresh ctx "m" in
      [%string
        "(let %{outer} = %{whole} in Bigarray.Array1.sub %{outer} %{skipped#Int} \
         (Bigarray.Array1.dim %{outer} - %{skipped#Int}))"])
  in
  let length memory = [%string "Bigarray.Array1.dim %{memory}"] in
  { name = "bigstring"
  ; container_ty =
      "(char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t"
  ; writable = true
  ; create
  ; length
  ; contents =
      Some
        (fun memory ->
          [%string "String.init (%{length memory}) (fun i -> %{memory}.{i})"])
  }
;;

let swappable = function
  | Int | Int64 | Num (Int8 | Int16 | Int32 | Nativeint) -> true
  | Unboxed (Int_u | Int8_u | Int16_u | Int32_u | Int64_u | Nativeint_u) -> true
  | _ -> false
;;

let forms ctx env ty gen =
  let access name container =
    [ form name (fun () -> accesses ctx env ty gen (container ctx env gen)) ]
  in
  let loaded = is_accessed ty in
  if not !ox_mode
  then []
  else
    (if on "memory" && swappable ty
     then [ form "byte_swap" (fun () -> byte_swap ty (gen.expr env ty)) ]
     else [])
    @ boost
        ((if on "memory" && (loaded || ty = String)
          then access "bytes_access" bytes
          else [])
         @ (if on "memory" && loaded then access "string_access" string else [])
         @
         if on "bigstrings" && (loaded || ty = String)
         then access "bigstring_access" bigstring
         else [])
;;
