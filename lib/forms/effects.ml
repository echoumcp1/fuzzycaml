open Config
open Ty
open Ctx
open Env
open Gen_ty

let handler_setup ctx env =
  let handled = subset ctx 3 ctx.effects in
  let handled = if handled = [] then [ List.hd ctx.effects ] else handled in
  let catches_exit = flip ~p:0.3 ctx in
  ( handled
  , catches_exit
  , { env with
      handled_effects = handled @ env.handled_effects
    ; in_try = env.in_try || catches_exit
    } )
;;

let computation ctx env handled gen =
  let results = List.map (fun effect_ -> effect_.result) handled in
  gen.of_shape
    ~candidates:(results @ candidates ctx env first_order_ty)
    ~p:0.95
    env
    (Any first_order_types)
;;

(* A collection while a fiber is suspended, or inside one after it resumed, scans
   its stack and may promote the continuation. *)
let collection ?(p = 0.3) ctx =
  if on "gc" && flip ~p ctx
  then
    pick
      ctx
      [ "Gc.minor (); "
      ; "Gc.minor (); "
      ; "ignore (Gc.major_slice 0); "
      ; "Gc.full_major (); "
      ; "Gc.compact (); "
      ]
  else ""
;;

(* The computation starts with a perform, so every handler runs at least one
   effect; generated code performs too rarely on its own. *)
let performing ?ty ctx body_env handled gen =
  let expr = gen.expr in
  let effect_ = pick ctx handled in
  let inner_env, perform = perform ctx body_env effect_ ~argument:(expr body_env) in
  let collect = collection ctx in
  let live_across = flip ~p:(0.8 *. ctx.live_across_chance) ctx in
  let body_ty, inner =
    match ty with
    | Some ty when live_across && Live_across.can_show inner_env ty ->
      ty, Live_across.across ctx inner_env ty gen
    | Some ty -> ty, expr inner_env ty
    | None when live_across ->
      let ty = pick ctx [ Int; Str; Float ] in
      ty, Live_across.across ctx inner_env ty gen
    | None -> computation ctx inner_env handled gen
  in
  body_ty, [%string "(%{perform}%{collect}%{inner})"]
;;

type arm =
  { payload : string
  ; continuation : string
  ; body : string
  }

let arm_body ctx env ty expr ~restore ~resume ~discontinue { arg; result; _ } =
  let payload = fresh ctx "v" in
  let continuation = fresh ctx "k" in
  let arm_env = bind env payload arg in
  let resumed_result = fresh ctx "r" in
  let resumed () =
    let collect = collection ctx in
    [%string "(%{collect}%{resume continuation (expr arm_env result) result})"]
  in
  (* The continuation is reachable only from an older block when it resumes. *)
  let stored () =
    let mutable_var = fresh ctx "kc" in
    let collect = collection ~p:1. ctx in
    [%string
      "(let %{mutable_var} = ref %{continuation} in %{collect}%{resume (\"!\" ^ \
       mutable_var) (expr arm_env result) result})"]
  in
  { payload
  ; continuation
  ; body =
      choose
        ctx
        ([ resumed
         ; (fun () ->
             [%string
               "(let %{resumed_result} : %{ty#Ty} = %{resumed ()} in %{expr (bind \
                arm_env resumed_result ty) ty})"])
         ; (fun () ->
             let collect = collection ctx in
             [%string "(ignore %{continuation}; %{restore}%{collect}%{expr arm_env ty})"])
         ]
         @ (if on "gc" then [ stored ] else [])
         (* Values are live across an effect only if the handler resumes it. *)
         @ (if ctx.live_across_chance > 0. then [ resumed; resumed; resumed ] else [])
         @
         if discontinue && env.in_try
         then [ (fun () -> [%string "Effect.Deep.discontinue %{continuation} Exit"]) ]
         else [])
  }
;;

let deep_resume continuation value result =
  [%string "Effect.Deep.continue %{continuation} (%{value} : %{result#Ty})"]
;;

let exception_handler env ty expr ~restore catches_exit =
  if catches_exit
  then [%string "(function Exit -> %{restore}%{expr env ty} | ex -> raise ex)"]
  else "raise"
;;

let perform_let ctx env expr effect_ ty =
  let argument = expr (raising_operand_env env) in
  let body_env, perform = perform ctx env effect_ ~argument in
  let collect = collection ctx in
  [%string "(%{perform}%{collect}%{expr body_env ty})"]
;;

(* The computation, arms and [retc] are closures. *)
let without_captures env = { env with locals = []; mutable_vars = [] }

let handler ctx env ty gen ~restore =
  let env = without_captures env in
  let expr = gen.expr in
  let handled, catches_exit, body_env = handler_setup ctx env in
  let returned = fresh ctx "x" in
  let exnc = exception_handler env ty expr ~restore catches_exit in
  let arm ({ constructor; _ } as effect_) =
    let { payload; continuation; body } =
      arm_body ctx env ty expr ~restore ~resume:deep_resume ~discontinue:true effect_
    in
    [%string
      "| %{constructor} %{payload} -> Some (fun (%{continuation} : (a, %{ty#Ty}) \
       Effect.Deep.continuation) -> %{body})"]
  in
  let arms = String.concat " " (List.map arm handled) in
  let body_ty, body = performing ctx body_env handled gen in
  let ret = expr (bind env returned body_ty) ty in
  [%string
    "(Effect.Deep.match_with (fun () -> %{body}) () { Effect.Deep.retc = (fun \
     (%{returned} : %{body_ty#Ty}) -> %{ret}); exnc = %{exnc}; effc = (fun (type a) (eff \
     : a Effect.t) -> match eff with %{arms} | _ -> None) })"]
;;

let shallow ctx env ty gen ~restore =
  let env = without_captures env in
  let expr = gen.expr in
  let handled, catches_exit, body_env = handler_setup ctx env in
  let continue_ = fresh ctx "go" in
  let type_var = fresh ctx "c" in
  let returned = fresh ctx "x" in
  let exnc = exception_handler env ty expr ~restore catches_exit in
  let body_ty, body = performing ctx body_env handled gen in
  let arm ({ constructor; _ } as effect_) =
    let resume continuation value _ = [%string "%{continue_} %{continuation} %{value}"] in
    let { payload; continuation; body } =
      arm_body ctx env ty expr ~restore ~resume ~discontinue:false effect_
    in
    [%string
      "| %{constructor} %{payload} -> Some (fun (%{continuation} : (a, %{body_ty#Ty}) \
       Effect.Shallow.continuation) -> %{body})"]
  in
  let arms = String.concat " " (List.map arm handled) in
  let ret = expr (bind env returned body_ty) ty in
  [%string
    "(let rec %{continue_} : type %{type_var}. (%{type_var}, %{body_ty#Ty}) \
     Effect.Shallow.continuation -> %{type_var} -> %{ty#Ty} = fun k v -> \
     Effect.Shallow.continue_with k v { Effect.Shallow.retc = (fun (%{returned} : \
     %{body_ty#Ty}) -> %{ret}); exnc = %{exnc}; effc = (fun (type a) (eff : a Effect.t) \
     -> match eff with %{arms} | _ -> None) } in %{continue_} (Effect.Shallow.fiber (fun \
     () -> %{body})) ())"]
;;

let effect_match ctx env ty gen ~restore =
  let env = without_captures env in
  let expr = gen.expr in
  let handled, catches_exit, body_env = handler_setup ctx env in
  let as_try = flip ctx in
  let returned = fresh ctx "x" in
  let body_ty, body =
    if as_try
    then performing ~ty ctx body_env handled gen
    else performing ctx body_env handled gen
  in
  let arm ({ constructor; arg; _ } as effect_) =
    let refutable =
      if flip ~p:0.4 ctx
      then (
        let { Pattern.text = pattern; bound; _ } =
          Pattern.pattern ~at_root:true ctx arg 2 ~binds:true
        in
        let arm_env = bind_all env bound in
        let guard =
          if flip ~p:0.3 ctx then [%string " when %{expr arm_env Bool}"] else ""
        in
        let { payload; continuation; body } =
          arm_body
            ctx
            arm_env
            ty
            expr
            ~restore
            ~resume:deep_resume
            ~discontinue:true
            effect_
        in
        [%string
          "| effect %{constructor} (%{pattern} as %{payload}), %{continuation}%{guard} \
           -> %{body} "])
      else ""
    in
    let { payload; continuation; body } =
      arm_body ctx env ty expr ~restore ~resume:deep_resume ~discontinue:true effect_
    in
    [%string "%{refutable}| effect %{constructor} %{payload}, %{continuation} -> %{body}"]
  in
  let exit_arm =
    if not catches_exit
    then ""
    else if as_try
    then [%string " | Exit -> %{restore}%{expr env ty}"]
    else [%string " | exception Exit -> %{restore}%{expr env ty}"]
  in
  let arms = String.concat " " (List.map arm handled) in
  if as_try
  then [%string "(try %{body} with %{arms}%{exit_arm})"]
  else (
    let ret = expr (bind env returned body_ty) ty in
    [%string "(match %{body} with | %{returned} -> %{ret} %{arms}%{exit_arm})"])
;;

let forms ctx env ty gen =
  let available = first_order ty && ctx.effects <> [] in
  boost
    (if available && on "deep"
     then
       [ (fun () ->
           with_rollback ctx env (fun restore -> handler ctx env ty gen ~restore))
       ]
     else [])
  @ boost
      (if available && on "shallow"
       then
         [ (fun () ->
             with_rollback ctx env (fun restore -> shallow ctx env ty gen ~restore))
         ]
       else [])
  @ boost
      (if available && !effect_syntax_on && on "effect_syntax"
       then
         [ (fun () ->
             with_rollback ctx env (fun restore -> effect_match ctx env ty gen ~restore))
         ]
       else [])
;;
