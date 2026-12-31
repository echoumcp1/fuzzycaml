open Config
open Ty
open Ctx
open Env

type constructor =
  { decl : int
  ; name : string
  ; args : ty list
  ; fields : record_field list
  }

let inline_constructors ctx =
  List.concat_map
    (fun (decl, decl_def) ->
       match decl_def with
       | Variant constructors ->
         List.filter_map
           (fun (name, args) ->
              Option.map
                (fun fields -> { decl; name; args; fields })
                (inline_fields name args))
           constructors
       | Record _ | Record_unboxed_product _ -> [])
    (indexed_decls ctx)
;;

let mutable_fields constructor =
  List.filter (fun field -> field.is_mutable) constructor.fields
;;

let write ctx env ty gen constructors =
  let constructor = pick ctx constructors in
  let value =
    Literal.construct constructor.name (List.map (gen.expr env) constructor.args)
  in
  let value =
    if on "opaque" && flip ctx then [%string "(Sys.opaque_identity %{value})"] else value
  in
  let record = fresh ctx "r" in
  let whole = fresh ctx "v" in
  let old_values =
    List.map
      (fun field -> if flip ctx then Some (fresh ctx "q", field.ty) else None)
      constructor.fields
  in
  let patterns = List.map (Option.fold ~none:"_" ~some:fst) old_values in
  let env = bind_all env (List.filter_map Fun.id old_values) in
  let with_fields env = bind_all env (Pattern.field_reads record constructor.fields) in
  let field = pick ctx (mutable_fields constructor) in
  let assign env =
    [%string "%{record}.%{field.name} <- %{gen.expr (with_fields env) field.ty}"]
  in
  let write =
    if on "loops" && flip ctx
    then (
      let loop_var = fresh ctx "i" in
      let last = Counts.draw ~mask:7 ~from:0 in
      let number = gen.expr env Int in
      [%string
        "for %{loop_var} = 0 to %{last.count number} do %{assign (bind_varying \
         ~seen:last.seen env loop_var Int)} done"])
    else assign env
  in
  let body = gen.expr (bind (with_fields env) whole (Named constructor.decl)) ty in
  [%string
    "(match %{value} with %{constructor.name} (%{Literal.inline_record patterns} as \
     %{record}) as %{whole} -> %{write}; %{body})"]
;;

let copy ctx env gen constructor =
  let arm_env, source =
    if without_dead_code ()
    then (
      let { Branches.condition; if_true; if_false } = Branches.draw ctx env gen in
      let copied =
        Literal.construct constructor.name (List.map (gen.expr if_true) constructor.args)
      in
      let other = gen.expr if_false (Named constructor.decl) in
      if_true, [%string "(if %{condition} then %{copied} else %{other})"])
    else env, gen.expr env (Named constructor.decl)
  in
  let record = fresh ctx "r" in
  let other = fresh ctx "v" in
  let field = pick ctx constructor.fields in
  let arm_env = bind_all arm_env (Pattern.field_reads record constructor.fields) in
  [%string
    "(match %{source} with %{constructor.name} %{record} -> %{constructor.name} { \
     %{record} with %{field.name} = %{gen.expr arm_env field.ty} } | %{other} -> \
     %{other})"]
;;

let bound_copy ctx env ty gen constructors =
  let constructor = pick ctx constructors in
  let copied = copy ctx env gen constructor in
  let var = fresh ctx "v" in
  let copy_ty = Named constructor.decl in
  let body = gen.expr (bind env var copy_ty) ty in
  [%string "(let %{var} : %{copy_ty#Ty} = %{copied} in %{body})"]
;;

let forms ctx env ty gen =
  if on "inline_records"
  then (
    let constructors = inline_constructors ctx in
    let writable =
      List.filter (fun constructor -> mutable_fields constructor <> []) constructors
    in
    let copyable =
      List.filter
        (fun constructor -> List.compare_length_with constructor.fields 1 > 0)
        constructors
    in
    let copyable_here =
      List.filter (fun constructor -> Named constructor.decl = ty) copyable
    in
    boost
      (gate
         (writable <> [])
         [ form "inline_record_write" (fun () -> write ctx env ty gen writable) ]
       @ gate
           (copyable <> [])
           [ form "inline_record_copy" (fun () -> bound_copy ctx env ty gen copyable) ]
       @ List.map
           (fun constructor ->
              form "inline_record_copy" (fun () -> copy ctx env gen constructor))
           copyable_here))
  else []
;;
