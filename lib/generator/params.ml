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

(* An argument, and the values that the parameter takes one after another. *)
type element_source =
  { collection : string
  ; elements : concrete_value list
  }

(* A list for a function that is applied to its elements, or to its elements up to the first
   that satisfies a condition. In a program without dead code, the list is never empty. *)
let nonempty_list ctx ~stops_early elem_ty list =
  if without_dead_code ()
  then (
    let elements =
      List.init
        (if stops_early then 1 else 2)
        (fun _ -> Branches.draw_concrete ctx elem_ty)
    in
    let codes =
      List.map (fun (element : concrete_value) -> element.code ^ " :: ") elements
    in
    { collection = [%string "(%{String.concat \"\" codes}%{list})"]; elements })
  else { collection = list; elements = [] }
;;

(* [body] generates code that can use the parameter. Usually the first use decides the type
   of the parameter. Otherwise the type is drawn before the body, which often has no use for
   such a value. [draw] returns the type and an argument. *)
let with_param
      ?(source = fun _ argument -> { collection = argument; elements = [] })
      ctx
      env
      ~prefix
      ~varies
      ~types
      ~draw
      body
  =
  let draw shape =
    let param_ty, argument = draw shape in
    param_ty, source param_ty argument
  in
  let name = fresh ctx prefix in
  if on "requested_params" && flip ~p:0.8 ctx
  then (
    let drawn = ref None in
    let add_param param_ty =
      let argument = draw (Is param_ty) in
      drawn := Some argument;
      let varying_param =
        if varies
        then Some { known_value = None; seen = (snd argument).elements; add_call = None }
        else None
      in
      { param = name; param_ty; varying_param }
    in
    let accepts ty = types.unboxed || not (restricted ty) in
    let requests =
      { requested = ref []
      ; limit = 1
      ; accepts
      ; varied_calls = false
      ; add_param
      ; add_param_for = None
      }
    in
    let code = body { env with param_requests = Some requests } in
    let param_ty, { collection; _ } =
      match !drawn with
      | Some typed_argument when is_requested requests name -> typed_argument
      | _ -> draw (Any types)
    in
    { name; param_ty; argument = collection }, code)
  else (
    let param_ty, { collection; elements } = draw (Any types) in
    let body_env =
      if varies
      then bind_varying ~seen:elements env name param_ty
      else bind env name param_ty
    in
    { name; param_ty; argument = collection }, body body_env)
;;

(* The parameter of a function that a library function applies to the elements of a
   collection. *)
let with_element ?source ctx env gen ~collection_of ~candidates ~element_ty body =
  let draw shape =
    let candidates =
      match shape with
      | Is _ -> []
      | _ -> candidates
    in
    let ty, collection = gen.of_shape ~candidates env (collection_of shape) in
    element_ty ty, collection
  in
  with_param
    ?source
    ctx
    (closure env)
    ~prefix:"x"
    ~varies:true
    ~types:value_types
    ~draw
    body
;;

let with_list_element ?(stops_early = false) ctx env gen body =
  with_element
    ~source:(nonempty_list ctx ~stops_early)
    ctx
    env
    gen
    ~collection_of:(fun shape -> List_of shape)
    ~candidates:(candidates ctx env lists)
    ~element_ty:elem_of
    body
;;
