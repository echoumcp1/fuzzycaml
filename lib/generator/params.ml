open Config
open Ty
open Ctx
open Gen_ty
open Env

(* The only parameter of a function. [argument] is what the generated code passes: a value
   for the parameter, or a whole collection if a library function applies the function to the
   elements. *)
type param =
  { name : string
  ; param_ty : ty
  ; argument : string
  }

(* [body] generates code that can use the parameter. Usually the first use decides the type
   of the parameter. Otherwise the type is drawn before the body, which often has no use for
   such a value. [draw] returns the type and an argument. *)
let with_param ctx env ~prefix ~varies ~types ~draw body =
  let name = fresh ctx prefix in
  if on "requested_params" && flip ~p:0.8 ctx
  then (
    let drawn = ref None in
    let add_param param_ty =
      drawn := Some (draw (Is param_ty));
      let varying_param =
        if varies then Some { known_value = None; add_call = None } else None
      in
      { param = name; param_ty; varying_param }
    in
    let accepts ty = types.unboxed || not (restricted ty) in
    let requests =
      { requested = ref []; limit = 1; accepts; varied_calls = false; add_param }
    in
    let code = body { env with param_requests = Some requests } in
    let param_ty, argument =
      match !drawn with
      | Some typed_argument -> typed_argument
      | None -> draw (Any types)
    in
    { name; param_ty; argument }, code)
  else (
    let param_ty, argument = draw (Any types) in
    let bind = if varies then bind_varying ?known_value:None ?add_call:None else bind in
    { name; param_ty; argument }, body (bind env name param_ty))
;;

(* The parameter of a function that a library function applies to the elements of a
   collection. *)
let with_element ctx env gen ~collection_of ~candidates ~element_ty body =
  let draw shape =
    let candidates =
      match shape with
      | Is _ -> []
      | _ -> candidates
    in
    let ty, collection = gen.of_shape ~candidates env (collection_of shape) in
    element_ty ty, collection
  in
  with_param ctx (closure env) ~prefix:"x" ~varies:true ~types:value_types ~draw body
;;

let with_list_element ctx env gen body =
  with_element
    ctx
    env
    gen
    ~collection_of:(fun shape -> List_of shape)
    ~candidates:(candidates ctx env lists)
    ~element_ty:elem_of
    body
;;
