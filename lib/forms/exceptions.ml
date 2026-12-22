open Config
open Ty
open Ctx
open Gen_ty
open Env

let local_exn ctx env ty gen =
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
  let handler = expr (bind env payload payload_ty) ty in
  let condition = expr operand_env Bool in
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
    "(let exception %{exn} of %{payload_ty#Ty} in let%{attr} %{thrower} (%{should_raise} \
     : bool) (%{payload} : %{payload_ty#Ty}) : %{ty#Ty} = if %{should_raise} then \
     %{raise} (%{exn} %{payload}) else %{no_raise} in %{lets}try %{thrower} \
     %{String.concat \" \" args} with %{exn} %{payload} -> %{handler})"]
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

let saved_read ctx env ty gen =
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
    let saved = fresh ctx "sv" in
    let read = [%string "%{record}.%{field.name}"] in
    let init = expr inner field.ty in
    let ref_version = [%string "let %{saved} = ref (%{init} : %{field.ty#Ty}) in"] in
    let ref_assign = [%string "%{saved} := %{read}"] in
    let ref_use = "!" ^ saved in
    if !ox_mode && flip ctx
    then (
      (* Erased, the [let mutable] is a ref. No closure may capture it. *)
      let use = ox_syntax saved ref_use in
      { declare =
          ox_syntax
            [%string "let mutable %{saved} : %{field.ty#Ty} = %{init} in"]
            ref_version
      ; assign = ox_syntax [%string "%{saved} <- %{read}"] ref_assign
      ; add =
          (fun env ->
            bind { env with mutables = (use, field.ty) :: env.mutables } read field.ty)
      })
    else
      { declare = ref_version
      ; assign = ref_assign
      ; add = (fun env -> bind (bind env ref_use field.ty) read field.ty)
      }
  in
  let saves = List.map save fields in
  let declare = String.concat " " (List.map (fun save -> save.declare) saves) in
  let assign = String.concat "; " (List.map (fun save -> save.assign) saves) in
  let after = List.fold_left (fun env save -> save.add env) env saves in
  let attr =
    pick ctx [ ""; "[@inline never]"; "[@inline never] [@local never]"; "[@local never]" ]
  in
  let maybe_raise () = [%string "if %{expr inner Bool} then raise Exit"] in
  let write (field : record_field) =
    let new_value =
      expr (bind inner [%string "%{param}.%{field.name}"] field.ty) field.ty
    in
    let write = [%string "%{param}.%{field.name} <- %{new_value}"] in
    if flip ~p:0.3 ctx then [%string "%{write}; %{maybe_raise ()}"] else write
  in
  let last = if flip ctx then "raise Exit" else maybe_raise () in
  let writes = String.concat "; " (List.map write fields @ [ last ]) in
  let body = expr { after with in_try = true } ty in
  let handler = expr after ty in
  [%string
    "(let %{record} = %{fresh_record ctx inner gen decl} in %{declare} let%{attr} \
     %{writer} (%{param} : t%{decl#Int}) = %{writes} in try %{assign}; %{writer} \
     %{record}; %{body} with Exit -> %{handler})"]
;;

let forms ctx env ty gen =
  let value = not (restricted ty) in
  boost (if value && on "exns" then [ (fun () -> local_exn ctx env ty gen) ] else [])
  @ gate
      (value && on "exns" && savable ctx <> [])
      [ (fun () -> saved_read ctx env ty gen) ]
;;
