open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env

(* Additions to [ticks] commute, so the total only changes if a compiler drops or repeats
   one. They are only used outside functions that may run more than once or later, and
   where nothing else can raise or perform, so evaluation order cannot change the
   result. *)
let effectful ctx env ty gen =
  let expr = gen.expr in
  let ticked_in env t () =
    [%string "(ticks := !ticks + %{int_in ctx 1 99#Int}; %{expr env t})"]
  in
  let ticked = ticked_in env in
  let raising_ticked = ticked_in (raising_operand_env env) in
  let value = not (restricted ty) in
  let handler handler_ty ~raises =
    if raises || not (without_dead_code ())
    then expr env handler_ty
    else literal ctx handler_ty
  in
  [ ticked ty ]
  @ (if value
     then
       [ (fun () ->
           (* The tick belongs to the partial application, so it happens once. *)
           let fn = fresh ctx "g" in
           let param = fresh ctx "x" in
           let int_param = fresh ctx "y" in
           let param_ty, arg =
             gen.of_shape ~candidates:(candidates ctx env some_ty) env (Any value_types)
           in
           let body =
             expr (bind (bind (closure env) param param_ty) int_param Int) ty
             |> Used_params.all ctx ty [ param, param_ty; int_param, Int ]
           in
           [%string
             "(let %{fn} = (ticks := !ticks + %{int_in ctx 1 99#Int}; fun (%{param} : \
              %{param_ty#Ty}) (%{int_param} : int) -> %{body}) %{paren arg} in let _ = \
              %{fn} %{paren (expr env Int)} in %{fn} %{paren (expr env Int)})"])
       ; (fun () ->
           let param = fresh ctx "x" in
           (* The function gets only one argument, so its body never runs. *)
           let body =
             if without_dead_code ()
             then param
             else expr (bind (closure env) param Int) Int
           in
           [%string
             "(ignore ((ticks := !ticks + %{int_in ctx 1 99#Int}; fun (%{param} : int) \
              (_ : int) -> %{body}) 0); %{expr env ty})"])
       ]
     else [])
  @
  match ty with
  | Int ->
    [ (fun () -> [%string "(%{ticked Int ()} * 0)"])
    ; (fun () -> [%string "(0 * %{ticked Int ()})"])
    ; (fun () -> [%string "(%{ticked Int ()} land 0)"])
    ; (fun () -> [%string "(%{ticked Int ()} lor (-1))"])
    ; (fun () ->
        let op = pick ctx [ "/"; "mod" ] in
        (* -unsafe drops the zero check unless the divisor is a literal. *)
        let denominator =
          choose
            ctx
            [ (fun () -> "0")
            ; (fun () ->
                let divisor_literal = show_integer Int (nonzero_value ctx Int) in
                [%string "(ticks := !ticks + %{int_in ctx 1 99#Int}; %{divisor_literal})"])
            ]
        in
        let numerator = choose ctx [ (fun () -> "0"); raising_ticked Int ] in
        let handler = handler Int ~raises:(denominator = "0") in
        [%string
          "(try %{numerator} %{op} %{denominator} with Division_by_zero -> %{handler})"])
    ]
  | Int64 ->
    [ (fun () -> [%string "(Int64.mul %{ticked Int64 ()} 0L)"])
    ; (fun () ->
        let fn = pick ctx [ "Int64.div"; "Int64.rem" ] in
        let denominator =
          choose
            ctx
            [ (fun () -> "0L")
            ; (fun () ->
                let divisor_literal = show_integer Int64 (nonzero_value ctx Int64) in
                [%string "(ticks := !ticks + %{int_in ctx 1 99#Int}; %{divisor_literal})"])
            ]
        in
        let handler = handler Int64 ~raises:(denominator = "0L") in
        [%string
          "(try %{fn} %{raising_ticked Int64 ()} %{denominator} with Division_by_zero -> \
           %{handler})"])
    ]
  | _ -> []
;;

let forms ctx env ty gen =
  boost
    (if on "side_effects"
     then
       gate
         ((not (handles_exit env)) && (not env.in_fun) && env.handled_effects = [])
         (List.map (form "side_effect") (effectful ctx env ty gen))
     else [])
;;
