open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env
open Specific
open Generic

(* [computes] is false for a variable, a constant or a raise. The text of the code cannot
   show this, because the erased version writes some constants differently but must make the
   same draws. *)
type body =
  { code : string
  ; computes : bool
  }

(* An expression of type [ty], at most [depth] levels deep. *)
let rec body ctx env ty depth =
  let env = bind_earlier_requests env in
  let gen = gen ctx (depth - 1) in
  let expr = gen.expr in
  let mutable_var_reads =
    List.map
      (fun mutable_var -> read_in_operand mutable_var, mutable_var.mutable_var_ty)
      env.mutable_vars
  in
  let readable = env.vars @ mutable_var_reads in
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
  let decide ((name, _) as var) =
    Hashtbl.replace ctx.decides name ();
    use var
  in
  (* Usually adds a call in which a condition on the integer [name] has the other result. For
     the conditions here, one of these few values always gives it. *)
  let request_other_result name holds =
    let known_value =
      Option.bind (List.assoc_opt name env.varying) (fun varying_var ->
        Option.bind varying_var.known_value int_of_literal)
    in
    Option.iter
      (fun known_value ->
         let others =
           List.init 9 Fun.id @ [ known_value + 1 ]
           |> List.filter (fun value -> holds value <> holds known_value)
         in
         if others <> []
         then maybe_add_call ctx env name (fun () -> string_of_int (pick ctx others)))
      known_value
  in
  (* Either value about half the time, depending on [var]. *)
  let parity ((name, var_ty) as var) =
    if var_ty = Int
    then
      request_other_result name (fun value ->
        Hashtbl.hash (string_of_int value) land 1 = 0);
    [%string "%{Printer.hash var_ty (decide var)} land 1 = 0"]
  in
  (* Which values have another parity is known here only for integers. So where calls can
     be added, a condition on another type compares with the argument of the first call.
     Every other argument then takes the other branch. *)
  let condition_on ((name, var_ty) as var) =
    match List.assoc_opt name env.varying with
    | Some { known_value = Some known_value; add_call = Some _; _ } when var_ty <> Int ->
      equals var_ty (decide var) known_value
    | _ -> parity var
  in
  let varying =
    if ty = Bool && ctx.varied_args_chance > 0.
    then List.filter (fun (var, _) -> List.mem_assoc var env.varying) hashable
    else []
  in
  (* A condition that is likely to change between two runs of this code, so that both
     branches run. *)
  let varying_condition () =
    let ((name, var_ty) as var) = pick ctx varying in
    match (List.assoc name env.varying).known_value, var_ty with
    | known_value, Bool ->
      maybe_add_call ctx env name (fun () -> string_of_bool (known_value <> Some "true"));
      decide var
    | Some known_value, _ when (not (restricted var_ty)) && flip ctx ->
      if var_ty = Int
      then
        request_other_result name (fun value -> int_of_literal known_value = Some value);
      [%string "(%{equals var_ty (decide var) known_value})"]
    | _, Int ->
      let { Branches.test; holds } = Branches.int_test ctx (decide var) in
      request_other_result name (fun value -> holds (Branches.concrete_int value));
      test
    | _ -> [%string "(%{condition_on var})"]
  in
  let new_param = new_param env ty in
  let variable_or_constant () =
    let choice = int_in ctx 0 (List.length vars) in
    let prefer_unused = flip ~p:(if unused = [] then 0. else 0.7) ctx in
    if choice > 0 || prefer_unused
    then (
      let index =
        if prefer_unused then int_in ctx 0 (List.length unused - 1) else int_in ctx 0 0
      in
      use (if prefer_unused then List.nth unused index else List.nth vars (choice - 1)))
    else if ty = Bool && hashable <> [] && flip ~p:0.7 ctx
    then [%string "(%{condition_on (pick ctx hashable)})"]
    else (
      let lit = literal ctx ty in
      if (not (restricted ty)) && on "opaque" && flip ~p:0.15 ctx
      then [%string "(Sys.opaque_identity %{lit})"]
      else lit)
  in
  let leaf () =
    match new_param_for_constant env ty, new_param with
    | Some add_param, _ when flip ~p:0.7 ctx ->
      (* The shrinker can turn the second coin off, and the constant then takes the place of
         the parameter. *)
      let constant = Branches.draw_concrete ctx ty in
      let becomes_param = flip ~p:0.95 ctx in
      (match if becomes_param then add_param constant else None with
       | Some param -> use (param, ty)
       | None when becomes_param && vars <> [] ->
         (* Another draw here would move all later draws if the shrinker removes a
            parameter, and the program would change completely. *)
         let preferred = if unused = [] then vars else unused in
         use (List.nth preferred (Hashtbl.hash constant.draws mod List.length preferred))
       | None -> constant.code)
    | None, Some add_param when flip ~p:0.7 ctx -> use (add_param (), ty)
    | _ -> variable_or_constant ()
  in
  let p_inner_node =
    if depth <= 0
    then 0.
    else if unused <> []
    then 0.375
    else if vars <> []
    then 0.75
    else if Option.is_some new_param
    then 0.9
    else 0.999
  in
  let is_leaf = not (flip ~p:p_inner_node ctx) in
  let other_vars =
    List.filter
      (fun (var, var_ty) ->
         var_ty <> ty && first_order var_ty && not (Hashtbl.mem ctx.used var))
      readable
  in
  (* The branches of a condition on a varying value can both run. *)
  let other_vars =
    if ctx.varied_args_chance > 0.
    then (
      let varying, fixed =
        List.partition (fun (var, _) -> List.mem_assoc var env.varying) other_vars
      in
      varying @ fixed)
    else other_vars
  in
  let use_other = flip ~p:(if other_vars = [] then 0. else 0.3) ctx in
  let performs = List.filter (fun effect_ -> effect_.result = ty) env.handled_effects in
  let varies = flip ~p:(if varying = [] then 0. else 0.8 *. ctx.varied_args_chance) ctx in
  let raises =
    flip ~p:(if env.in_try then 0.15 else if env.toplevel_exits then 0.04 else 0.) ctx
  in
  let performs_one = flip ~p:(if performs = [] then 0. else 0.2) ctx in
  let performs_let = flip ~p:(if env.handled_effects = [] then 0. else 0.35) ctx in
  let computing code = { code; computes = true } in
  if varies
  then computing (varying_condition ())
  else if raises && without_dead_code ()
  then computing (Exits.body ctx env ty (fun env -> expr env ty)).body
  else if raises
  then
    { code = Assigns.maybe_assign_before ctx env ty gen (raise_at ctx ty)
    ; computes = false
    }
  else if is_leaf
  then { code = leaf (); computes = false }
  else if performs_one
  then (
    let { constructor; arg; _ } = pick ctx performs in
    computing
      [%string "(Effect.perform (%{constructor} %{expr (raising_operand_env env) arg}))"])
  else if performs_let
  then
    computing
      (form
         "perform"
         (fun () -> Effects.perform_let ctx env expr (pick ctx env.handled_effects) ty)
         ())
  else (
    let p_specific =
      match ty with
      | Int
      | Bool
      | Float
      | Char
      | Int64
      | String
      | List _
      | Num _
      | Unboxed _
      | Unboxed_bool
      | Unboxed_unit
      | Array _ -> 0.7
      | Option _ | Pair _ | Arrow _ | Named _ | Unboxed_tuple _ | Or_null _ -> 0.4
    in
    let other_form () =
      if !ox_mode && immediate ty && on "locals" && flip ~p:0.15 ctx
      then
        computing
          (form "local_binding" (fun () -> Locals.local_binding ctx env ty gen) ())
      else if flip ~p:p_specific ctx
      then computing (choose ctx (List.map (undo_requests env) (specific ctx env ty gen)))
      else (
        let leaf_form () = { code = leaf (); computes = false } in
        let forms =
          List.map
            (fun form -> undo_requests env (fun () -> computing (form ())))
            (generic ctx env ty gen)
        in
        choose ctx (leaf_form :: forms))
    in
    match other_vars with
    | _ :: _ when use_other && without_dead_code () && Branches.possible env ->
      (* This is not under [choose], so it needs another form if no calls take both
         branches. *)
      (match
         undo_requests env (form "ifthenelse" (fun () -> ifthenelse ctx env ty gen)) ()
       with
       | code -> computing code
       | exception Inapplicable -> other_form ())
    | (var, var_ty) :: _ when use_other && not (without_dead_code ()) ->
      (* A comparison with a literal is almost always false. *)
      let condition =
        if !checks_on && (is_num var_ty || not (restricted var_ty)) && flip ~p:0.75 ctx
        then condition_on (var, var_ty)
        else (
          let compared = literal ctx var_ty in
          maybe_add_call ctx env var (fun () -> compared);
          [%string "%{use (var, var_ty)} = %{compared}"])
      in
      computing [%string "(if %{condition} then %{expr env ty} else %{expr env ty})"]
    | _ -> other_form ())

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
        let { code; computes } =
          if ordered && ty = Int && flip ~p:0.1 ctx
          then { code = "!trace"; computes = false }
          else (
            let body = body ctx env ty depth in
            { body with code = Places.mark ctx ty body.code })
        in
        let code =
          if ordered && flip ~p:0.2 ctx
          then [%string "(trace := (!trace * 31) + %{int_in ctx 1 99#Int}; %{code})"]
          else code
        in
        let code = Assigns.in_operand ctx env ty (gen ctx (depth - 1)) code in
        (* A value the program would drop still reaches the output through [track]. The
           additions commute, so their order does not matter. *)
        let code =
          if
            on "observe"
            && computes
            && Printer.shows ty
            && env.observable
            && !checks_on
            && flip ~p:0.4 ctx
          then Printer.observed ty code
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
        if accepts_varied_param env
        then (
          let ty = draw_ty ctx ?candidates shape in
          match new_scrutinee ctx env ty with
          | Some param -> ty, param, false
          | None -> at ctx env ~local ?alt (Is ty) depth)
        else at ctx env ?candidates ~local ?alt shape depth)
  }
;;
