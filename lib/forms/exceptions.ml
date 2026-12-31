open Config
open Ty
open Ctx
open Gen_ty
open Env

let letexception ctx env ty gen =
  let expr = gen.expr in
  let exn = fresh ctx "X" in
  let thrower = fresh ctx "th" in
  let should_raise = fresh ctx "b" in
  let payload = fresh ctx "v" in
  let should_raise_arg = fresh ctx "c" in
  let payload_arg = fresh ctx "c" in
  let operand_env = operand_env env in
  let env = closure env in
  let payload_ty, payload_value =
    gen.of_shape
      ~candidates:(candidates ctx operand_env first_order_ty)
      operand_env
      (Any first_order_types)
  in
  let inline = on "inline_records" && flip ctx in
  let is_mutable = inline && flip ctx in
  let read = if inline then payload ^ ".r0" else payload in
  let handler_env = bind env read payload_ty in
  let declared, raised =
    if inline
    then (
      let field = Printer.field_decl { name = "r0"; ty = payload_ty; is_mutable } in
      [%string "{ %{field} }"], Literal.inline_record [ payload ])
    else show_ty payload_ty, payload
  in
  let { Branches.condition; if_true = raising_env; if_false } =
    Branches.draw ctx operand_env gen
  in
  let handler_env = { handler_env with path = raising_env.path } in
  let write =
    if is_mutable && flip ctx
    then [%string "%{read} <- %{expr handler_env payload_ty}; "]
    else ""
  in
  let handler = write ^ expr handler_env ty in
  let env = { env with path = if_false.path } in
  let no_raise = expr (bind (bind env should_raise Bool) payload payload_ty) ty in
  let raise = pick ctx [ "raise"; "raise_notrace" ] in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let lets, args =
    Bindings.operands
      ctx
      [ { var = should_raise_arg; var_ty = Bool; value = condition }
      ; { var = payload_arg; var_ty = payload_ty; value = payload_value }
      ]
  in
  [%string
    "(let exception %{exn} of %{declared} in let%{attr} %{thrower} (%{should_raise} : \
     bool) (%{payload} : %{payload_ty#Ty}) : %{ty#Ty} = if %{should_raise} then %{raise} \
     (%{exn} %{raised}) else %{no_raise} in %{lets}try %{thrower} %{String.concat \" \" \
     args} with %{exn} %{payload} -> %{handler})"]
;;

(* Older OxCaml compilers have no ref of an unboxed value. *)
let savable ctx =
  List.filter_map
    (fun (decl, fields) ->
       match
         List.filter (fun (field : record_field) -> not (restricted field.ty)) fields
       with
       | [] -> None
       | fields -> Some (decl, fields))
    (mutable_records ctx)
;;

(* A writer sets some mutable fields of a new record and may raise between the
   writes, after their old values are saved. The body and the handler read the
   fields and the saved values. The record is new and only this form touches it,
   and the reads, the call and the uses are sequenced, so the output is still
   determined. *)
type save =
  { declare : string
  ; assign : string
  ; add : env -> env
  }

let saved_read ctx env ty gen ~restore =
  let expr = gen.expr in
  let decl, fields = pick ctx (savable ctx) in
  let fields =
    match List.filter (fun _ -> flip ctx) fields with
    | [] -> [ pick ctx fields ]
    | chosen -> chosen
  in
  let record = fresh ctx "q" in
  let writer = fresh ctx "w" in
  let param = fresh ctx "p" in
  let inner = pure env in
  let save (field : record_field) =
    let read = [%string "%{record}.%{field.name}"] in
    let init = expr inner field.ty in
    let let_mutable = !ox_mode && flip ctx in
    let saved = new_mutable_var ctx field.ty ~let_mutable in
    let add env =
      let env =
        if let_mutable
        then { env with mutable_vars = saved :: env.mutable_vars }
        else bind env (read_mutable_var saved) field.ty
      in
      bind env read field.ty
    in
    { declare = declare_mutable_var saved init
    ; assign = assign_mutable_var saved read
    ; add
    }
  in
  let saves = List.map save fields in
  let declare = String.concat " " (List.map (fun save -> save.declare) saves) in
  let assign = String.concat "; " (List.map (fun save -> save.assign) saves) in
  let after = List.fold_left (fun env save -> save.add env) env saves in
  let attr =
    pick ctx [ ""; "[@inline never]"; "[@inline never] [@local never]"; "[@local never]" ]
  in
  let raising =
    match if without_dead_code () then Branches.in_separate_call ctx env else None with
    | Some raising -> raising
    | None when without_dead_code () -> raise Inapplicable
    | None -> { condition = expr inner Bool; if_true = env; if_false = env }
  in
  let maybe_raise condition = [%string "if %{condition} then raise Exit"] in
  let write (field : record_field) =
    let new_value =
      expr (bind inner [%string "%{param}.%{field.name}"] field.ty) field.ty
    in
    let write = [%string "%{param}.%{field.name} <- %{new_value}"] in
    if flip ~p:(if without_dead_code () then 0. else 0.3) ctx
    then [%string "%{write}; %{maybe_raise (expr inner Bool)}"]
    else write
  in
  let last =
    if flip ~p:(if without_dead_code () then 0. else 0.5) ctx
    then "raise Exit"
    else maybe_raise raising.condition
  in
  let writes = String.concat "; " (List.map write fields @ [ last ]) in
  let { Branches.if_true; if_false; _ } = raising in
  let body = expr { after with in_try = true; path = if_false.path } ty in
  let handler = expr { after with path = if_true.path } ty in
  [%string
    "(let %{record} = %{fresh_record ctx inner gen decl} in %{declare} let%{attr} \
     %{writer} (%{param} : t%{decl#Int}) = %{writes} in try %{assign}; %{writer} \
     %{record}; %{body} with Exit -> %{restore}%{handler})"]
;;

let exception_types ctx =
  List.filter
    (fun decl -> List.assoc_opt decl !Declared.extensions = Some Exception)
    (List.init (Array.length ctx.decls) Fun.id)
;;

(* The exception value is computed before the [try]. Otherwise the handler would also
   catch exceptions that are raised while computing it. An interrupt callback can still
   raise [Sys.Break] inside the [try], so the handler raises that again. *)
let raise_declared ctx env ty gen =
  let exn_ty = Named (pick ctx (exception_types ctx)) in
  let exn = fresh ctx "e" in
  let raise = pick ctx [ "raise"; "raise_notrace" ] in
  let arm () =
    let { Pattern.text = pattern; bound; _ } =
      Pattern.pattern ~at_root:true ctx exn_ty 3 ~binds:true
    in
    let arm_env = bind_all env bound in
    let guard =
      if flip ~p:0.3 ctx then [%string " when %{gen.expr arm_env Bool}"] else ""
    in
    [%string "| %{pattern}%{guard} -> %{gen.expr arm_env ty}"]
  in
  let value, arms =
    if without_dead_code ()
    then (
      let drawn = Reached_arms.draw ctx exn_ty ~max_arms:3 ~constants:(ref []) in
      let { Reached_arms.scrutinee; arms_code; _ } =
        Reached_arms.select
          ctx
          env
          exn_ty
          gen
          drawn
          ~otherwise:(fun () -> Literal.literal ctx ty)
          ~result:(fun env -> gen.expr env ty)
      in
      scrutinee, arms_code)
    else (
      let value = gen.expr env exn_ty in
      let arms = String.concat " " (List.init (int_in ctx 1 3) (fun _ -> arm ())) in
      let otherwise = gen.expr (bind env exn exn_ty) ty in
      value, [%string "%{arms} | %{exn} -> %{otherwise}"])
  in
  let break_arm = if on "interrupts" then "| Sys.Break -> raise Sys.Break " else "" in
  let body, thrower =
    if flip ctx
    then (
      let thrower = fresh ctx "th" in
      ( [%string "%{thrower} %{exn}"]
      , [%string
          "let[@inline never] %{thrower} (%{exn} : %{exn_ty#Ty}) : %{ty#Ty} = %{raise} \
           %{exn} in "] ))
    else [%string "%{raise} %{exn}"], ""
  in
  [%string
    "(let %{exn} : %{exn_ty#Ty} = %{value} in %{thrower}try %{body} with \
     %{break_arm}%{arms})"]
;;

(* An inner handler that catches some payloads and raises the exception again for the
   others, which the outer handler catches. [Sys.Break] from an interrupt callback matches
   only the arm that raises again. *)
let raise_again ctx env ty gen =
  let expr = gen.expr in
  let matched_ty = draw_ty ctx ~candidates:[ Int ] ~p:0.3 (Any first_order_types) in
  let reached =
    Reached_arms.draw ~nests:false ctx matched_ty ~max_arms:3 ~constants:(ref [])
  in
  if reached.others = Not_found then raise Inapplicable;
  let { Branches.selected; envs } =
    Branches.one_of ctx env gen matched_ty (Reached_arms.example_groups reached)
  in
  let exn = fresh ctx "X" in
  let carried_ty, carried =
    gen.of_shape
      ~candidates:(candidates ctx env first_order_ty)
      env
      (Any first_order_types)
  in
  let result arm_env vars =
    let body = expr (bind_all arm_env vars) ty in
    if flip ~p:(if !checks_on then 0.9 else 0.) ctx
    then Dependency.on_all ctx arm_env ty body vars
    else body
  in
  let caught_envs, raised_again_env =
    match List.rev envs with
    | last :: before -> List.rev before, last
    | [] -> invalid_arg "raise_again"
  in
  let caught_arm arm_env { Reached_arms.arm_pattern = { text; bound; _ }; _ } =
    let carried_var = fresh ctx "c" in
    let arm_result = result arm_env ((carried_var, carried_ty) :: bound) in
    [%string "%{exn} (%{carried_var}, %{text}) -> %{arm_result} | "]
  in
  let caught_arms = String.concat "" (List.map2 caught_arm caught_envs reached.arms) in
  let draw_raise () = pick ctx [ "raise"; "raise_notrace" ] in
  let payload =
    [ { Bindings.var = fresh ctx "c"; var_ty = carried_ty; value = carried }
    ; { var = fresh ctx "m"; var_ty = matched_ty; value = selected }
    ]
  in
  let payload_vars = List.map (fun { Bindings.var; _ } -> var) payload in
  let raised =
    [%string "%{draw_raise ()} (%{exn} (%{String.concat \", \" payload_vars}))"]
  in
  let thrower_def, body =
    if flip ctx
    then (
      let thrower = fresh ctx "th" in
      ( [%string
          "let[@inline never] %{thrower} %{Bindings.param_decls (Bindings.types \
           payload)} : %{ty#Ty} = %{raised} in "]
      , String.concat " " (thrower :: payload_vars) ))
    else "", raised
  in
  let other_exn = fresh ctx "e" in
  let raised_again = [%string "%{draw_raise ()} %{other_exn}"] in
  let carried_var = fresh ctx "c" in
  let matched_var = fresh ctx "m" in
  let outer =
    result raised_again_env [ carried_var, carried_ty; matched_var, matched_ty ]
  in
  [%string
    "(let exception %{exn} of %{carried_ty#Ty} * %{matched_ty#Ty} in \
     %{thrower_def}%{Bindings.lets payload}try (try %{body} with \
     %{caught_arms}%{other_exn} -> %{raised_again}) with %{exn} (%{carried_var}, \
     %{matched_var}) -> %{outer})"]
;;

let forms ctx env ty gen =
  let value = not (restricted ty) in
  boost
    (if value && on "exceptions"
     then [ form "letexception" (fun () -> letexception ctx env ty gen) ]
     else [])
  @ gate
      (value && on "exceptions" && savable ctx <> [])
      [ form "saved_exception" (fun () ->
          with_rollback ctx env (fun restore -> saved_read ctx env ty gen ~restore))
      ]
  @ boost
      (gate
         (value && on "exceptions" && exception_types ctx <> [])
         [ form "raise_declared" (fun () -> raise_declared ctx env ty gen) ])
  @ boost
      (gate
         (value && on "exceptions" && (Branches.possible env || not (without_dead_code ()))
         )
         [ form "raise_again" (fun () -> raise_again ctx env ty gen) ])
;;
