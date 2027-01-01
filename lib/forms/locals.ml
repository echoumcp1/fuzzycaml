open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env

let boxed_types = { value_types with boxed = true }

(* A block of type [bound_ty] built from [expr]'s values, for types whose
   values are allocated. The result takes the code to write before the block, such as
   [stack_]. *)
let stack_allocation ctx expr bound_ty env =
  match bound_ty with
  | Pair (a, b) -> Some (fun stack -> [%string "%{stack}(%{expr env a}, %{expr env b})"])
  | List elem_ty ->
    Some (fun stack -> [%string "%{stack}(%{expr env elem_ty} :: %{expr env bound_ty})"])
  | Option elem_ty -> Some (fun stack -> [%string "%{stack}(Some %{expr env elem_ty})"])
  | Named i ->
    (match ctx.decls.(i) with
     | Record fields -> Some (fun stack -> record_expr ~stack ctx expr env fields)
     | Variant constrs ->
       (match List.filter (fun (_, args) -> args <> []) constrs with
        | [] -> None
        | constrs ->
          Some
            (fun stack ->
              let constructor, args = pick ctx constrs in
              stack ^ construct constructor (List.map (expr env) args)))
     | Record_unboxed_product _ -> None)
  | _ -> None
;;

(* A call that passes a local in scope to a new function. The local's region
   ends before a call in tail position runs, so the type checker rejects one
   there, directly or through a primitive. The call is marked [@nontail], or
   bound and returned, which keeps it out of tail position unless the compiler
   wrongly makes it a tail call. *)
let local_call ?local ctx env ty gen =
  let local, local_ty =
    match local with
    | Some local -> local
    | None -> pick ctx env.locals
  in
  let fn = fresh ctx "f" in
  let param = fresh ctx "p" in
  let extra = fresh ctx "x" in
  let body = gen.expr (bind (bind_local (closure env) param local_ty) extra Int) ty in
  let mode = ox_syntax " @ local" "" in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let call =
    Calls.call ctx ~values:(not (restricted ty)) fn [ local; gen.expr env Int ]
  in
  let call =
    if flip ~p:0.4 ctx
    then (
      let result = fresh ctx "r" in
      [%string "(let %{result} = %{call} in %{result})"])
    else [%string "(%{call} [@nontail])"]
  in
  [%string
    "(let%{attr} %{fn} (%{param} : %{local_ty#Ty}%{mode}) (%{extra} : int) : %{ty#Ty} = \
     %{body} in %{call})"]
;;

(* The body's type is immediate, so no local escapes. *)
let local_binding ctx env ty gen =
  let expr = gen.expr in
  let bound = fresh ctx "l" in
  let allocation = stack_allocation ctx expr in
  let make = fresh ctx "mk" in
  let param = fresh ctx "z" in
  let bound_ty, source =
    choose
      ctx
      [ (fun () -> gen.of_shape env (Any boxed_types))
      ; (fun () ->
          let bound_ty = decode ctx boxed_types in
          ( bound_ty
          , match allocation bound_ty env with
            | Some build -> build (ox_syntax "stack_ " "")
            | None -> expr env bound_ty ))
      ; (fun () ->
          let bound_ty = decode ctx boxed_types in
          ( bound_ty
          , match allocation bound_ty (bind (closure env) param Int) with
            | Some build ->
              let exclave = ox_syntax "exclave_ " "" in
              let stack = ox_syntax "stack_ " "" in
              [%string
                "(let[@inline never] %{make} (%{param} : int) = %{exclave}(%{build \
                 stack}) in %{make} %{expr env Int})"]
            | None -> expr env bound_ty ))
      ]
  in
  let body_env = bind_local env bound bound_ty in
  let body =
    if !ox_mode && flip ~p:0.3 ctx
    then local_call ~local:(bound, bound_ty) ctx body_env ty gen
    else expr body_env ty
  in
  let local = ox_syntax " @ local" "" in
  [%string "(let %{bound} : %{bound_ty#Ty}%{local} = %{source} in %{body})"]
;;

let forms ctx env ty gen =
  if !ox_mode && on "locals"
  then
    (if immediate ty
     then [ form "local_binding" (fun () -> local_binding ctx env ty gen) ]
     else [])
    @
    if env.locals <> []
    then [ form "local_call" (fun () -> local_call ctx env ty gen) ]
    else []
  else []
;;
