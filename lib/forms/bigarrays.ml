open Config
open Ty
open Ctx
open Env
open Literal

type element =
  { kind : string
  ; ocaml_type : string
  ; representation : string
  ; make : env -> shift:string option -> string
    (* [shift] is added to the value. With the cell's number as [shift], most cells
         hold different elements, and an access to the wrong cell shows. *)
  ; project : string -> string
  }

type layout =
  { layout_name : string
  ; first_index : int
  ; side : string (* the side that [sub] and [slice] work on *)
  }

let c_layout = { layout_name = "c_layout"; first_index = 0; side = "left" }
let fortran_layout = { layout_name = "fortran_layout"; first_index = 1; side = "right" }

(* [sizes] are variables, one for each dimension. *)
type bigarray =
  { name : string
  ; sizes : string list
  ; may_be_empty : bool
  }

let rank array = List.length array.sizes
let module_of_rank rank = [%string "Bigarray.Array%{rank#Int}"]
let array_module array = module_of_rank (rank array)
let commas = String.concat ", "
let spaces = String.concat " "

let add_shift ty value shift =
  match ty with
  | Int -> [%string "(%{value} + %{shift})"]
  | Int64 | Num (Int32 | Nativeint) ->
    let module_ = num_module ty in
    [%string "(%{module_}.add %{value} (%{module_}.of_int %{shift}))"]
  | Char -> [%string "(Char.unsafe_chr ((Char.code %{value} + %{shift}) land 255))"]
  | Float -> [%string "(float_at %{value} %{shift})"]
  | _ -> invalid_arg "add_shift"
;;

let of_digest ty digest =
  match ty with
  | Int -> digest
  | Char -> [%string "(Char.unsafe_chr (%{digest} land 255))"]
  | Float -> [%string "(float_of_int %{digest})"]
  (* A float32 can hold only 24 bits of an integer. *)
  | Num Float32 -> [%string "(F32.of_int (%{digest} land 0xffffff))"]
  | Int64 | Num (Int32 | Nativeint) -> [%string "(%{num_module ty}.of_int %{digest})"]
  | _ -> invalid_arg "of_digest"
;;

(* A different number for each cell, also after an 8-bit element wraps. This needs at
   most 8 cells in a dimension, or 4 if the array has 3 dimensions. *)
let cell_number index_vars =
  let add_index number index = [%string "(%{number} * 8 + %{index})"] in
  List.fold_left add_index (List.hd index_vars) (List.tl index_vars)
;;

let element_of ctx ty gen =
  let kind =
    pick
      ctx
      (match ty with
       | Int ->
         [ "int"; "int8_signed"; "int8_unsigned"; "int16_signed"; "int16_unsigned" ]
       | Float ->
         [ "float64"; "float32"; "complex64"; "complex32" ]
         @ if has "float16" then [ "float16" ] else []
       | Num Float32 -> [ "float32" ]
       | Int64 -> [ "int64" ]
       | Num Int32 -> [ "int32" ]
       | Num Nativeint -> [ "nativeint" ]
       | Char -> [ "char" ]
       | _ -> invalid_arg "bigarray")
  in
  let stored_ty = if ty = Num Float32 then Float else ty in
  let make env ~shift =
    let value = gen.expr env ty in
    let value = if ty = Num Float32 then [%string "(F32.to_float %{value})"] else value in
    Option.fold ~none:value ~some:(add_shift stored_ty value) shift
  in
  let element =
    { kind
    ; ocaml_type = show_ty stored_ty
    ; representation = [%string "Bigarray.%{kind}_elt"]
    ; make
    ; project = Fun.id
    }
  in
  match kind with
  | "char" -> { element with representation = "Bigarray.int8_unsigned_elt" }
  | "float16" ->
    (* Upstream OCaml rounds to float32 before it rounds to float16, and OxCaml does
       not. The results differ unless the value is already a float32. *)
    { element with
      make =
        (fun env ~shift ->
          [%string "(Int32.float_of_bits (Int32.bits_of_float %{make env ~shift}))"])
    }
  | "complex64" | "complex32" ->
    { element with
      ocaml_type = "Complex.t"
    ; make =
        (fun env ~shift ->
          let real = fresh ctx "re" in
          let real_part = make env ~shift in
          let imaginary = paren (literal ctx Float) in
          let imaginary_part =
            Option.fold ~none:imaginary ~some:(add_shift Float imaginary) shift
          in
          [%string
            "(let %{real} = %{real_part} in { Complex.re = %{real}; im = \
             %{imaginary_part} })"])
    ; project =
        (fun value ->
          let part = pick ctx [ "re"; "im" ] in
          [%string "(%{value}).Complex.%{part}"])
    }
  | _ -> element
;;

let bigarray ctx env ty gen =
  let element = element_of ctx ty gen in
  let layout = if flip ctx then fortran_layout else c_layout in
  let first = layout.first_index in
  let kind_and_layout =
    [%string "Bigarray.%{element.kind} Bigarray.%{layout.layout_name}"]
  in
  let rank_drawn = pick ctx [ 1; 2; 3 ] in
  let integer () =
    if flip ~p:(if rank_drawn = 1 then 0.5 else 0.25) ctx
    then gen.expr env Int
    else string_of_int (int_in ctx 0 7)
  in
  let let_in name value = [%string "let %{name} = %{value} in "] in
  let below bound = [%string "((%{integer ()} land max_int) mod %{bound})"] in
  let dimension array axis =
    let suffix = if rank array = 1 then "" else string_of_int (axis + 1) in
    [%string "(%{array_module array}.dim%{suffix} %{array.name})"]
  in
  let index_value array axis =
    let bound =
      if flip ~p:0.3 ctx then dimension array axis else List.nth array.sizes axis
    in
    [%string "%{first#Int} + %{below bound}"]
  in
  let bind_values prefix values =
    let named = List.map (fun value -> fresh ctx prefix, value) values in
    ( String.concat "" (List.map (fun (name, value) -> let_in name value) named)
    , List.map fst named )
  in
  let index_values array = List.init (rank array) (index_value array) in
  let bound_indices array = bind_values "k" (index_values array) in
  (* Only the last index stays inside the access. Without flambda, ocamlopt 5.2 and
     5.3 evaluate several indices in another order than the other compilers. *)
  let inline_indices array =
    let last = rank array - 1 in
    let lets, indices = bind_values "k" (List.init last (index_value array)) in
    lets, indices @ [ [%string "(%{index_value array last})"] ]
  in
  let possibly_out_of_bounds_indices array =
    bind_values
      "k"
      (List.map
         (fun size ->
            let past_end = below [%string "(%{size} + 2)"] in
            let near = [%string "%{first - 1#Int} + %{past_end}"] in
            pick ctx (List.init 18 (fun _ -> near) @ [ "min_int"; "max_int" ]))
         array.sizes)
  in
  let is_float32 = ty = Num Float32 in
  let accessor_module array = (if is_float32 then "F32." else "") ^ array_module array in
  let call operation array arguments =
    [%string "(%{accessor_module array}.%{operation} %{array.name} %{spaces arguments})"]
  in
  (* Only [.{}] loses its bounds check under -unsafe, so a checked access does not
     use it. *)
  let operations ~checked operation =
    if checked
    then [ operation ]
    else (if is_float32 then [] else [ ".{}" ]) @ [ operation; "unsafe_" ^ operation ]
  in
  let get_directly ~checked array indices =
    match pick ctx (operations ~checked "get") with
    | ".{}" -> [%string "%{array.name}.{%{commas indices}}"]
    | operation -> call operation array indices
  in
  let set_directly ~checked array indices value =
    match pick ctx (operations ~checked "set") with
    | ".{}" -> [%string "(%{array.name}.{%{commas indices}} <- %{value})"]
    | operation ->
      let value = if is_float32 then [%string "(F32.of_float %{value})"] else value in
      call operation array (indices @ [ value ])
  in
  (* The compiler emits code for an access only if it knows the array's kind and
     layout. A function that is polymorphic in either one calls the runtime. *)
  let polymorphic array access arguments =
    let kind_is_known, layout_is_known =
      pick
        ctx
        (if is_float32
         then [ true, false ]
         else [ false, false; true, false; false, true ])
    in
    let accessor = fresh ctx "access" in
    let parameter = { array with name = fresh ctx "ba" } in
    let index_parameters = List.map (fun _ -> fresh ctx "k") array.sizes in
    let kind_type =
      if kind_is_known
      then [%string "%{element.ocaml_type}, %{element.representation}"]
      else "element, representation"
    in
    let layout_type =
      if layout_is_known then [%string "Bigarray.%{layout.layout_name}"] else "layout"
    in
    let abstract_types =
      (if kind_is_known then [] else [ "element"; "representation" ])
      @ if layout_is_known then [] else [ "layout" ]
    in
    let body, value_parameters = access parameter index_parameters in
    [%string
      "(let %{accessor} (type %{spaces abstract_types}) (%{parameter.name} : \
       (%{kind_type}, %{layout_type}) %{array_module array}.t) %{spaces \
       (index_parameters @ value_parameters)} = %{body} in %{accessor} %{array.name} \
       %{spaces arguments})"]
  in
  let get_element ?(checked = false) array indices =
    if flip ~p:0.3 ctx
    then
      polymorphic
        array
        (fun array indices -> get_directly ~checked array indices, [])
        indices
    else get_directly ~checked array indices
  in
  let get ?checked array indices = element.project (get_element ?checked array indices) in
  let set ?(checked = false) array indices value =
    if flip ~p:0.3 ctx
    then (
      let stored = fresh ctx "w" in
      polymorphic
        array
        (fun array indices -> set_directly ~checked array indices stored, [ stored ])
        (indices @ [ value ]))
    else set_directly ~checked array indices value
  in
  let load_or_catch array =
    let index_lets, indices = possibly_out_of_bounds_indices array in
    let load = get ~checked:true array indices in
    let otherwise = literal ctx ty in
    [%string
      "%{index_lets}(try %{load} with Invalid_argument \"index out of bounds\" -> \
       %{otherwise})"]
  in
  let read array =
    if array.may_be_empty
    then load_or_catch array
    else (
      let lets, indices =
        if flip ctx then inline_indices array else bound_indices array
      in
      lets ^ get array indices)
  in
  let for_each_cell array loop_vars statement =
    List.fold_right2
      (fun loop_var size inner ->
         [%string
           "for %{loop_var} = %{first#Int} to %{size} - 1 + %{first#Int} do %{inner} done"])
      loop_vars
      array.sizes
      statement
  in
  let sub array =
    let axis = if first = 0 then 0 else rank array - 1 in
    let size = List.nth array.sizes axis in
    let may_be_empty = array.may_be_empty || flip ~p:0.15 ctx in
    let offset = fresh ctx "o" in
    let bind_offset =
      let_in
        offset
        (below (if array.may_be_empty then [%string "(%{size} + 1)"] else size))
    in
    let length = fresh ctx "n" in
    let bind_length =
      let_in
        length
        (if may_be_empty
         then below [%string "(%{size} - %{offset} + 1)"]
         else (
           let rest = below [%string "(%{size} - %{offset})"] in
           [%string "1 + %{rest}"]))
    in
    let name = fresh ctx "ba" in
    let side = if rank array = 1 then "" else "_" ^ layout.side in
    ( [%string
        "%{bind_offset}%{bind_length}let %{name} = %{array_module array}.sub%{side} \
         %{array.name} (%{first#Int} + %{offset}) %{length} in "]
    , { name
      ; sizes = List.mapi (fun i size -> if i = axis then length else size) array.sizes
      ; may_be_empty
      } )
  in
  let slice array =
    let result_rank = int_in ctx 1 (rank array - 1) in
    let dropped = rank array - result_rank in
    let is_dropped axis = if first = 0 then axis < dropped else axis >= result_rank in
    let axes = List.init (rank array) Fun.id in
    let dropped_axes, kept_axes = List.partition is_dropped axes in
    let lets, indices = bind_values "k" (List.map (index_value array) dropped_axes) in
    let name = fresh ctx "ba" in
    let suffix = if rank array = 3 then [%string "_%{result_rank#Int}"] else "" in
    ( [%string
        "%{lets}let %{name} = %{array_module array}.slice_%{layout.side}%{suffix} \
         %{array.name} %{spaces indices} in "]
    , { array with name; sizes = List.map (List.nth array.sizes) kept_axes } )
  in
  let largest_size_mask = if rank_drawn = 3 then 3 else 7 in
  let may_be_empty = flip ~p:0.1 ctx in
  let size_lets, sizes =
    bind_values
      "n"
      (List.init rank_drawn (fun _ ->
         let size = [%string "(%{integer ()} land %{largest_size_mask#Int})"] in
         if may_be_empty then size else "1 + " ^ size))
  in
  let whole = { name = fresh ctx "ba"; sizes; may_be_empty } in
  let elements env index_vars =
    let env = List.fold_left (fun env var -> bind_varying env var Int) env index_vars in
    let shift = if flip ~p:0.8 ctx then Some (cell_number index_vars) else None in
    element.make env ~shift
  in
  let init_params = List.map (fun _ -> fresh ctx "i") sizes in
  let init = elements (closure env) init_params in
  let init_param_decls =
    spaces (List.map (fun param -> [%string "(%{param} : int)"]) init_params)
  in
  let view_let, view =
    if flip ~p:0.3 ctx
    then
      if rank_drawn > 1 && (not may_be_empty) && flip ctx then slice whole else sub whole
    else "", whole
  in
  let whole_or_view () = if view != whole && flip ctx then whole else view in
  let new_element ?(env = env) () =
    let shift =
      if flip ~p:0.8 ctx then Some (string_of_int (int_in ctx 0 127)) else None
    in
    element.make env ~shift
  in
  let body =
    choose
      ctx
      (((fun () -> read view)
        ::
        (if view.may_be_empty
         then []
         else
           [ (fun () ->
               let same_cell = flip ctx in
               let index_lets, indices =
                 if same_cell || flip ctx then bound_indices view else inline_indices view
               in
               let store = set view indices (new_element ()) in
               let result =
                 if same_cell then get view indices else read (whole_or_view ())
               in
               [%string "%{index_lets}%{store}; %{result}"])
           ]))
       @ [ (fun () ->
             let index_lets, indices = possibly_out_of_bounds_indices view in
             let value = new_element ~env:(raising_operand_env env) () in
             let store = set ~checked:true view indices value in
             [%string
               "%{index_lets}(try %{store} with Invalid_argument \"index out of bounds\" \
                -> ()); %{read (whole_or_view ())}"])
         ; (fun () -> load_or_catch view)
         ; (fun () ->
             let loop_vars = List.map (fun _ -> fresh ctx "l") view.sizes in
             let cell = element.project (get_directly ~checked:false view loop_vars) in
             let cell = [%string "(%{cell})"] in
             let value = elements (bind env cell ty) loop_vars in
             let loops = for_each_cell view loop_vars (set view loop_vars value) in
             [%string "%{loops}; %{read (whole_or_view ())}"])
         ; (fun () ->
             let copy = { view with name = fresh ctx "ba" } in
             let module_ = array_module view in
             [%string
               "let %{copy.name} = %{module_}.create %{kind_and_layout} %{spaces \
                view.sizes} in %{module_}.blit %{view.name} %{copy.name}; %{read copy}"])
         ; (fun () ->
             let value = new_element () in
             [%string
               "%{array_module view}.fill %{view.name} %{value}; %{read (whole_or_view \
                ())}"])
         ]
       @ (if rank view > 1
          then
            [ (fun () ->
                let total_size = fresh ctx "n" in
                let bind_total_size =
                  let_in total_size (String.concat " * " view.sizes)
                in
                let flat = { view with name = fresh ctx "ba"; sizes = [ total_size ] } in
                [%string
                  "%{bind_total_size}let %{flat.name} = Bigarray.reshape_1 \
                   (Bigarray.genarray_of_array%{rank view#Int} %{view.name}) \
                   %{total_size} in %{read flat}"])
            ]
          else [])
       @
       if ty = Int
       then [ (fun () -> dimension view (int_in ctx 0 (rank view - 1))) ]
       else [])
  in
  (* The digest makes a wrong element show even if nothing else reads it. *)
  let with_digest body =
    let result = fresh ctx "e" in
    let digest = fresh ctx "d" in
    let hash value =
      if is_float32
      then [%string "Hashtbl.hash (F32.to_float %{value})"]
      else [%string "Hashtbl.hash %{value}"]
    in
    let digest_value = "!" ^ digest in
    let array = whole_or_view () in
    let loop_vars = List.map (fun _ -> fresh ctx "l") array.sizes in
    let cell = [%string "(%{get_element array loop_vars})"] in
    let add_cells =
      for_each_cell
        array
        loop_vars
        [%string "%{digest} := !%{digest} * 31 + %{hash cell}"]
    in
    [%string
      "let %{result} = %{body} in let %{digest} = ref (%{hash result}) in %{add_cells}; \
       %{of_digest ty digest_value}"]
  in
  let result = if flip ~p:0.6 ctx then with_digest body else body in
  [%string
    "(%{size_lets}let %{whole.name} = %{array_module whole}.init %{kind_and_layout} \
     %{spaces sizes} (fun %{init_param_decls} -> %{init}) in %{view_let}%{result})"]
;;

let forms ctx env ty gen =
  let has_elements =
    match ty with
    | Int | Float | Int64 | Char | Num (Int32 | Nativeint | Float32) -> true
    | _ -> false
  in
  boost
    (if on "bigarrays" && has_elements
     then [ form "bigarray" (fun () -> bigarray ctx env ty gen) ]
     else [])
;;
