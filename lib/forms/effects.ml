open Config
open Ty
open Ctx
open Env
open Gen_ty

type setup =
  { handled : effect_decl list
  ; exit_env : env option (* for code that handles [Exit] *)
  ; body_env : env
  ; raise_first : ty -> string -> string
    (* adds a raise, so that the handler for [Exit] runs *)
  }

let handler_setup ctx env =
  let handled = subset ctx 3 ctx.effects in
  let handled = if handled = [] then [ List.hd ctx.effects ] else handled in
  let catches_exit = flip ~p:0.3 ctx in
  let raising =
    if catches_exit && without_dead_code ()
    then Branches.in_separate_call ctx env
    else None
  in
  let with_effects env =
    { env with
      handled_effects = handled @ env.handled_effects
    ; in_try = env.in_try || catches_exit
    }
  in
  match raising with
  | Some { condition; if_true; if_false } ->
    { handled
    ; exit_env = Some if_true
    ; body_env = with_effects if_false
    ; raise_first =
        (fun ty body ->
          [%string "(if %{condition} then %{Literal.raise_at ctx ty} else %{body})"])
    }
  | None ->
    { handled
    ; exit_env = (if catches_exit then Some env else None)
    ; body_env = with_effects env
    ; raise_first = (fun _ body -> body)
    }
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
      ; full_collection "Gc.full_major" ^ "; "
      ; full_collection "Gc.compact" ^ "; "
      ]
  else ""
;;

(* The computation starts with a perform, so every handler runs at least one
   effect; generated code performs too rarely on its own. Without dead code, it performs
   every effect that the handler handles. *)
let performing ?ty ctx { handled; body_env; raise_first; _ } gen =
  let expr = gen.expr in
  let performed = if without_dead_code () then handled else [ pick ctx handled ] in
  let inner_env, performs =
    List.fold_left_map
      (fun env effect_ -> perform ctx env effect_ ~argument:(expr env))
      body_env
      performed
  in
  let perform = String.concat "" performs in
  let collect = collection ctx in
  let live_across = flip ~p:(0.8 *. ctx.live_across_chance) ctx in
  let body_ty, inner =
    match ty with
    | Some ty when live_across && Live_across.can_show inner_env ty ->
      ty, Live_across.across ctx inner_env ty gen
    | Some ty -> ty, expr inner_env ty
    | None when live_across ->
      let ty = pick ctx [ Int; String; Float ] in
      ty, Live_across.across ctx inner_env ty gen
    | None -> computation ctx inner_env handled gen
  in
  body_ty, raise_first body_ty [%string "(%{perform}%{collect}%{inner})"]
;;

type arm =
  { payload : string
  ; continuation : string
  ; body : string
  }

let arm_body ctx env ty expr ~restore ~resume ~discontinue { arg; result; _ } =
  let payload = fresh ctx "v" in
  let continuation = fresh ctx "k" in
  let arm_env = bind_varying env payload arg in
  let resumed_result = fresh ctx "r" in
  let resumed ?(arm_env = arm_env) () =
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
  (* If the handler does not resume the computation, the rest of it does not run. In a
     program without dead code, only one call does this. *)
  let abandoned abandon () =
    match
      if without_dead_code () then Branches.in_separate_call ctx arm_env else None
    with
    | Some { condition; if_true; if_false } ->
      let resumed = resumed ~arm_env:if_false () in
      [%string "(if %{condition} then %{abandon if_true} else %{resumed})"]
    | None -> if without_dead_code () then resumed () else abandon arm_env
  in
  let resumed () = resumed () in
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
         ; abandoned (fun arm_env ->
             let collect = collection ctx in
             [%string "(ignore %{continuation}; %{restore}%{collect}%{expr arm_env ty})"])
         ]
         @ (if on "gc" then [ stored ] else [])
         (* Values are live across an effect only if the handler resumes it. *)
         @ (if ctx.live_across_chance > 0. then [ resumed; resumed; resumed ] else [])
         @
         if discontinue && env.in_try
         then
           [ abandoned (fun _ -> [%string "Effect.Deep.discontinue %{continuation} Exit"])
           ]
         else [])
  }
;;

let deep_resume continuation value result =
  [%string "Effect.Deep.continue %{continuation} (%{value} : %{result#Ty})"]
;;

let exception_handler ty expr ~restore = function
  | Some env -> [%string "(function Exit -> %{restore}%{expr env ty} | ex -> raise ex)"]
  | None -> "raise"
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
  let ({ handled; exit_env; _ } as setup) = handler_setup ctx env in
  let returned = fresh ctx "x" in
  let exnc = exception_handler ty expr ~restore exit_env in
  let arm ({ constructor; _ } as effect_) =
    let { payload; continuation; body } =
      arm_body ctx env ty expr ~restore ~resume:deep_resume ~discontinue:true effect_
    in
    [%string
      "| %{constructor} %{payload} -> Some (fun (%{continuation} : (a, %{ty#Ty}) \
       Effect.Deep.continuation) -> %{body})"]
  in
  let arms = String.concat " " (List.map arm handled) in
  let body_ty, body = performing ctx setup gen in
  let ret =
    expr (bind env returned body_ty) ty |> Used_params.all ctx ty [ returned, body_ty ]
  in
  [%string
    "(Effect.Deep.match_with (fun () -> %{body}) () { Effect.Deep.retc = (fun \
     (%{returned} : %{body_ty#Ty}) -> %{ret}); exnc = %{exnc}; effc = (fun (type a) (eff \
     : a Effect.t) -> match eff with %{arms} | _ -> None) })"]
;;

let shallow ctx env ty gen ~restore =
  let env = without_captures env in
  let expr = gen.expr in
  let ({ handled; exit_env; _ } as setup) = handler_setup ctx env in
  let continue_ = fresh ctx "go" in
  let type_var = fresh ctx "c" in
  let returned = fresh ctx "x" in
  let exnc = exception_handler ty expr ~restore exit_env in
  let body_ty, body = performing ctx setup gen in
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
  let ret =
    expr (bind env returned body_ty) ty |> Used_params.all ctx ty [ returned, body_ty ]
  in
  [%string
    "(let rec %{continue_} : type %{type_var}. (%{type_var}, %{body_ty#Ty}) \
     Effect.Shallow.continuation -> %{type_var} -> %{ty#Ty} = fun k v -> \
     Effect.Shallow.continue_with k v { Effect.Shallow.retc = (fun (%{returned} : \
     %{body_ty#Ty}) -> %{ret}); exnc = %{exnc}; effc = (fun (type a) (eff : a Effect.t) \
     -> match eff with %{arms} | _ -> None) } in %{continue_} (Effect.Shallow.fiber (fun \
     () -> %{body})) ())"]
;;

(* A guard can run once for each performed effect. *)
let guard_env = closure

let effect_match ctx env ty gen ~restore =
  let env = without_captures env in
  let expr = gen.expr in
  let ({ handled; exit_env; _ } as setup) = handler_setup ctx env in
  let as_try = flip ctx in
  let returned = fresh ctx "x" in
  let body_ty, body =
    if as_try then performing ~ty ctx setup gen else performing ctx setup gen
  in
  let arm ({ constructor; arg; _ } as effect_) =
    let body_of arm_env =
      arm_body ctx arm_env ty expr ~restore ~resume:deep_resume ~discontinue:true effect_
    in
    let guarded =
      if without_dead_code () && flip ~p:0.4 ctx
      then (
        let { Branches.condition; if_true; if_false } =
          Branches.draw ctx (guard_env env) gen
        in
        Some
          { Branches.condition
          ; if_true = Branches.only_in if_true env
          ; if_false = Branches.only_in if_false env
          })
      else None
    in
    let env =
      Option.fold guarded ~none:env ~some:(fun { Branches.if_false; _ } -> if_false)
    in
    let refutable =
      match guarded with
      | Some { condition; if_true; _ } ->
        let { payload; continuation; body } = body_of if_true in
        [%string
          "| effect %{constructor} %{payload}, %{continuation} when %{condition} -> \
           %{body} "]
      | None when flip ~p:(if without_dead_code () then 0. else 0.4) ctx ->
        let { Pattern.text = pattern; bound; _ } =
          Pattern.pattern ~at_root:true ctx arg 2 ~binds:true
        in
        let arm_env = bind_all env bound in
        let guard =
          if flip ~p:0.3 ctx
          then [%string " when %{expr (guard_env arm_env) Bool}"]
          else ""
        in
        let { payload; continuation; body } = body_of arm_env in
        [%string
          "| effect %{constructor} (%{pattern} as %{payload}), %{continuation}%{guard} \
           -> %{body} "]
      | None -> ""
    in
    let { payload; continuation; body } = body_of env in
    [%string "%{refutable}| effect %{constructor} %{payload}, %{continuation} -> %{body}"]
  in
  let exit_arm =
    match exit_env with
    | None -> ""
    | Some env when as_try -> [%string " | Exit -> %{restore}%{expr env ty}"]
    | Some env -> [%string " | exception Exit -> %{restore}%{expr env ty}"]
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
       [ form "deep_handler" (fun () ->
           with_rollback ctx env (fun restore -> handler ctx env ty gen ~restore))
       ]
     else [])
  @ boost
      (if available && on "shallow"
       then
         [ form "shallow_handler" (fun () ->
             with_rollback ctx env (fun restore -> shallow ctx env ty gen ~restore))
         ]
       else [])
  @ boost
      (if available && !effect_syntax_on && on "effect_syntax"
       then
         [ form "effect_pattern" (fun () ->
             with_rollback ctx env (fun restore -> effect_match ctx env ty gen ~restore))
         ]
       else [])
;;
