open Config
open Ty
open Ctx
open Gen_ty
open Env

let value_param ctx env gen body =
  Params.with_param
    ctx
    (closure env)
    ~prefix:"p"
    ~varies:false
    ~types:value_types
    ~draw:(fun shape -> gen.of_shape env shape)
    body
;;

(* A local functor applied to two arguments. *)
let functor_application ctx env ty gen =
  let expr = gen.expr in
  (* Fresh names from "F" would include F32, a module the prelude defines. *)
  let functor_ = fresh ctx "Fn" in
  let first = fresh ctx "M" in
  let second = fresh ctx "M" in
  (* Fresh, so that a nested functor's parameter does not hide this one. *)
  let arg_module = fresh ctx "X" in
  let { Params.name = param; param_ty; argument }, body =
    value_param ctx env gen (fun body_env ->
      expr (bind body_env (arg_module ^ ".k") ty) ty)
  in
  let body = Used_params.all ctx ty [ param, param_ty ] body in
  let env = closure env in
  let attr = pick ctx [ ""; "[@inline never]"; "[@inline]"; "[@specialise]" ] in
  let first_k = expr env ty in
  let second_k = expr env ty in
  let { Branches.condition = which; _ } = Branches.draw ctx env gen in
  let ty_name = show_ty ty in
  let bind_head, head =
    Calls.sequenced_head ctx [%string "(if %{which} then %{first}.g else %{second}.g)"]
  in
  [%string
    "(let module %{functor_} (%{arg_module} : sig val k : %{ty_name} end) = struct \
     let%{attr} g (%{param} : %{param_ty#Ty}) : %{ty_name} = %{body} end in let module \
     %{first} = %{functor_} (struct let k = %{first_k} end) in let module %{second} = \
     %{functor_} (struct let k = %{second_k} end) in %{bind_head}%{head} %{argument})"]
;;

(* A first-class module chosen at run time and unpacked. *)
let first_class_module ctx env ty gen =
  let expr = gen.expr in
  let signature = fresh ctx "S" in
  let unpacked = fresh ctx "Y" in
  let { Branches.condition = which; if_true; if_false } = Branches.draw ctx env gen in
  (* Both functions have the type that the first use of the parameter decides. *)
  let { Params.name = param; param_ty; argument }, (second_body, first_body) =
    value_param ctx env gen (fun body_env ->
      let second_body = expr (Branches.only_in if_false body_env) ty in
      second_body, expr (Branches.only_in if_true body_env) ty)
  in
  let instance branch body =
    let k_expr = expr (closure branch) ty in
    let body = Used_params.all ctx ty [ param, param_ty ] body in
    [%string
      "(module struct let k = %{k_expr} let f (%{param} : %{param_ty#Ty}) : %{ty#Ty} = \
       %{body} end : %{signature}.S)"]
  in
  let second = instance if_false second_body in
  let first = instance if_true first_body in
  let selected = [%string "%{unpacked}.f %{argument}"] in
  let selected =
    if without_dead_code ()
    then selected
    else (
      let dead = unreachable ctx (fun () -> unpacked ^ ".k") in
      [%string "if Sys.opaque_identity false then %{dead} else %{selected}"])
  in
  [%string
    "(let module %{signature} = struct module type S = sig val k : %{ty#Ty} val f : \
     %{param_ty#Ty} -> %{ty#Ty} end end in let module %{unpacked} = (val (if %{which} \
     then %{first} else %{second}) : %{signature}.S) in %{selected})"]
;;

let forms ctx env ty gen =
  boost
    (if (not (restricted ty)) && on "functors"
     then
       [ form "functor_application" (fun () -> functor_application ctx env ty gen)
       ; form "first_class_module" (fun () -> first_class_module ctx env ty gen)
       ]
     else [])
;;
