open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env
open Specific
open Generic

(* An expression of type [ty], at most [depth] levels deep. *)
let rec body ctx env ty depth =
  let gen = gen ctx (depth - 1) in
  let expr = gen.expr in
  let cell_reads = List.map (fun cell -> read_in_operand cell, cell.cell_ty) env.cells in
  let readable = env.vars @ cell_reads in
  let vars = List.filter (fun (_, var_ty) -> var_ty = ty) readable in
  let unused = unused ctx vars in
  let use (var, _) =
    Hashtbl.replace ctx.used var ();
    var
  in
  let hashable =
    if !checks_on
    then
      List.filter
        (fun (_, var_ty) ->
           first_order var_ty && (is_num var_ty || not (restricted var_ty)))
        readable
    else []
  in
  (* Either value about half the time, depending on [var]. *)
  let parity ((_, var_ty) as var) =
    [%string "Hashtbl.hash (%{Printer.printer var_ty} %{use var}) land 1 = 0"]
  in
  let leaf () =
    let choice = int_in ctx 0 (List.length vars) in
    let prefer_unused = flip ~p:(if unused = [] then 0. else 0.7) ctx in
    if choice > 0 || prefer_unused
    then (
      let index =
        if prefer_unused then int_in ctx 0 (List.length unused - 1) else int_in ctx 0 0
      in
      use (if prefer_unused then List.nth unused index else List.nth vars (choice - 1)))
    else if ty = Bool && hashable <> [] && flip ~p:0.7 ctx
    then [%string "(%{parity (pick ctx hashable)})"]
    else (
      let lit = literal ctx ty in
      if (not (restricted ty)) && on "opaque" && flip ~p:0.15 ctx
      then [%string "(Sys.opaque_identity %{lit})"]
      else lit)
  in
  let p_inner_node =
    if depth <= 0
    then 0.
    else if unused <> []
    then 0.375
    else if vars <> []
    then 0.75
    else 0.999
  in
  let is_leaf = not (flip ~p:p_inner_node ctx) in
  let other_vars =
    List.filter
      (fun (var, var_ty) ->
         var_ty <> ty && first_order var_ty && not (Hashtbl.mem ctx.used var))
      readable
  in
  let use_other = flip ~p:(if other_vars = [] then 0. else 0.3) ctx in
  let performs = List.filter (fun effect_ -> effect_.result = ty) env.handled_effects in
  let raises =
    flip ~p:(if env.in_try then 0.15 else if env.escapes then 0.04 else 0.) ctx
  in
  let performs_one = flip ~p:(if performs = [] then 0. else 0.2) ctx in
  let performs_let = flip ~p:(if env.handled_effects = [] then 0. else 0.35) ctx in
  if raises
  then Assigns.maybe_assign_before ctx env ty gen (raise_at ctx ty)
  else if is_leaf
  then leaf ()
  else if performs_one
  then (
    let { constructor; arg; _ } = pick ctx performs in
    [%string "(Effect.perform (%{constructor} %{expr (raising_operand_env env) arg}))"])
  else if performs_let
  then Effects.perform_let ctx env expr (pick ctx env.handled_effects) ty
  else (
    let p_specific =
      match ty with
      | Int
      | Bool
      | Float
      | Char
      | Int64
      | Str
      | List _
      | Num _
      | Unboxed _
      | UBool
      | UUnit
      | Arr _ -> 0.7
      | Option _ | Pair _ | Arrow _ | Named _ | UTuple _ | Or_null _ -> 0.4
    in
    match other_vars with
    | (var, var_ty) :: _ when use_other ->
      (* A comparison with a literal is almost always false. *)
      let condition =
        if !checks_on && (is_num var_ty || not (restricted var_ty)) && flip ~p:0.75 ctx
        then parity (var, var_ty)
        else [%string "%{use (var, var_ty)} = %{literal ctx var_ty}"]
      in
      [%string "(if %{condition} then %{expr env ty} else %{expr env ty})"]
    | _ ->
      if !ox_mode && immediate ty && on "locals" && flip ~p:0.15 ctx
      then Locals.local_binding ctx env ty gen
      else if flip ~p:p_specific ctx
      then choose ctx (specific ctx env ty gen)
      else choose ctx (leaf :: generic ctx env ty gen))

(* An expression of a type drawn from [shape]: a local of that type when [local]
   allows it, else [alt]'s expression when it has one, else a new one. The
   result says whether the expression is a local. *)
and at ctx env ?candidates ?p ?(local = false) ?alt shape depth =
  span ~label:expr_label ctx (fun () ->
    let ty = draw_ty ctx ?candidates ?p shape in
    let locals = if local then List.filter (fun (_, t) -> t = ty) env.locals else [] in
    if locals <> []
    then ty, fst (pick ctx locals), true
    else (
      match Option.bind alt (fun alt -> alt ty) with
      | Some build -> ty, build (), false
      | None ->
        (* [trace] depends on the order of its updates, so the operands of every form must
           run in the same order on all backends. Where they do not, the form
           binds the operand first: the function of a call
           ([Calls.sequenced_head]), the object of a method call, the bigarray of
           a store, and a tuple that is matched on. *)
        let ordered = on "order" && (not env.in_fun) && !checks_on in
        let code =
          if ordered && ty = Int && flip ~p:0.1 ctx
          then "!trace"
          else body ctx env ty depth
        in
        let code =
          if ordered && flip ~p:0.2 ctx
          then [%string "(trace := (!trace * 31) + %{int_in ctx 1 99#Int}; %{code})"]
          else code
        in
        let code = Assigns.in_operand ctx env ty (gen ctx (depth - 1)) code in
        (* A value the program would drop still reaches the output through [track].
           Like [ticks], additions commute and only happen where order cannot matter. *)
        let code =
          if
            on "observe"
            && first_order ty
            && (not (restricted ty))
            && (not (handles_exit env))
            && (not env.in_fun)
            && env.handled_effects = []
            && !checks_on
            && flip ~p:0.1 ctx
          then (
            let observed = fresh ctx "o" in
            [%string
              "(let %{observed} = %{code} in track (%{Printer.printer ty} %{observed}); \
               %{observed})"])
          else code
        in
        let code =
          if !props && !checks_on && flip ~p:0.1 ctx
          then (
            let key = fresh ctx "emi" in
            let replacement =
              if flip ctx
              then without_checks (fun () -> (gen ctx (depth - 1)).expr env ty)
              else literal ctx ty
            in
            let prunable = flip ctx in
            if not !erase
            then Emi.regions := { Emi.key; replacement; prunable } :: !Emi.regions;
            Markers.region key code)
          else code
        in
        if !props && !checks_on && flip ~p:0.1 ctx
        then ty, Wrappers.neutral ctx env ty (gen ctx (depth - 1)) code, false
        else ty, code, false))

and gen ctx depth =
  let at_depth depth env ty =
    let _, code, _ = at ctx env (Is ty) depth in
    code
  in
  { expr = at_depth depth
  ; leaf = at_depth 0
  ; of_shape =
      (fun ?candidates ?p env shape ->
        let ty, code, _ = at ctx env ?candidates ?p shape depth in
        ty, code)
  ; scrutinee =
      (fun ?candidates ?alt env shape ->
        let local = flip ~p:0.6 ctx in
        at ctx env ?candidates ~local ?alt shape depth)
  }
;;
