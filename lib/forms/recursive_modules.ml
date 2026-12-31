(* Recursive modules. While a group is being defined, its functions, lazies and classes
   start as placeholders that raise [Undefined_recursive_module]. Values and exceptions
   have no placeholder, so the compiler defines the modules that contain them first, each
   one after the modules it depends on. Those modules must not depend on each other in a
   cycle. *)
open Config
open Ty
open Ctx
open Gen_ty
open Env

type member =
  { name : string
  ; kind : kind
  }

and kind =
  | Function of
      { second_param : ty option
      ; result : ty
      }
  | Closure of
      { param : ty
      ; result : ty
      }
  | Suspended of ty
  | Value of ty
  | Exception of ty
  | Class of
      { init : ty
      ; result : ty
      ; inherits : bool (* inherits from another class if there is one *)
      }
  | Nested of member

type rec_module =
  { position : int
  ; module_name : string
  ; members : member list
  }

let rec has_placeholder member =
  match member.kind with
  | Value _ | Exception _ -> false
  | Nested inner -> has_placeholder inner
  | Function _ | Closure _ | Suspended _ | Class _ -> true
;;

let starts_as_placeholders { members; _ } = List.for_all has_placeholder members

(* The compiler defines a module without placeholders after every module that it mentions,
   and this can move modules with placeholders forward. So the order of two modules with
   placeholders is known only if the whole group has placeholders. *)
let defined_before modules earlier later =
  match starts_as_placeholders earlier, starts_as_placeholders later with
  | false, true -> true
  | true, false -> false
  | false, false -> earlier.position < later.position
  | true, true ->
    List.for_all starts_as_placeholders modules && earlier.position < later.position
;;

let may_mention user used =
  starts_as_placeholders used
  || starts_as_placeholders user
  || used.position < user.position
;;

let function_ty second_param result =
  match second_param with
  | None -> Arrow (Int, result)
  | Some param_ty -> Arrow (Int, Arrow (param_ty, result))
;;

let rec signature_item { name; kind } =
  match kind with
  | Function { second_param; result } ->
    [%string "val %{name} : %{function_ty second_param result#Ty}"]
  | Closure { param; result } -> [%string "val %{name} : %{Arrow (param, result)#Ty}"]
  | Suspended content_ty -> [%string "val %{name} : %{content_ty#Ty} Lazy.t"]
  | Value value_ty -> [%string "val %{name} : %{value_ty#Ty}"]
  | Exception payload_ty -> [%string "exception %{name} of %{payload_ty#Ty}"]
  | Class { init; result; _ } ->
    [%string "class %{name} : %{init#Ty} -> object method get : int -> %{result#Ty} end"]
  | Nested inner -> [%string "module %{name} : sig %{signature_item inner} end"]
;;

(* If the signature lists the members in another order, the compiler copies them to a new
   block. *)
let signature ctx { members; _ } =
  let members = if flip ctx then List.rev members else members in
  [%string "sig %{String.concat \" \" (List.map signature_item members)} end"]
;;

let draw_function ctx result =
  let second_param = if flip ctx then Some (any_type ctx) else None in
  { name = fresh ctx "f"; kind = Function { second_param; result } }
;;

let rec draw_member ctx ty ~nested =
  let result () = draw_ty ctx ~candidates:[ ty ] (Any all_types) in
  let named prefix kind = { name = fresh ctx prefix; kind } in
  (* [inherits] is drawn here and not with the definition. Otherwise, when the shrinker
     removes an earlier member, the draws that are left over would change it. *)
  let class_ () =
    let inherits = flip ~p:0.8 ctx in
    named "k" (Class { init = value_type ctx; result = ty; inherits })
  in
  choose
    ctx
    ([ (fun () -> draw_function ctx (result ()))
     ; (fun () ->
         let param = value_type ctx in
         named "g" (Closure { param; result = result () }))
     ; (fun () -> named "lz" (Suspended (value_type ctx)))
     ; (fun () -> named "v" (Value (first_order_type ctx)))
     ; (fun () -> named "X" (Exception (first_order_type ctx)))
     ]
     @ gate
         (not (restricted ty))
         (* Inheritance needs a class in two modules, so classes are drawn more often. *)
         [ class_; class_; class_ ]
     @ gate
         (not nested)
         [ (fun () -> named "N" (Nested (draw_member ctx ty ~nested:true))) ])
;;

(* Calls [draw] twice, and keeps each result if a coin says so. The coin comes after the
   result, so the shrinker can turn the coin off first and then delete the draws of the
   unused definition. *)
let up_to_two ctx draw =
  List.filter_map
    (fun () ->
       span ctx (fun () ->
         let drawn = draw () in
         if flip ctx then Some drawn else None))
    [ (); () ]
;;

let draw_members ctx ty = up_to_two ctx (fun () -> draw_member ctx ty ~nested:false)

type target =
  { path : string
  ; target_kind : kind
  ; owner : rec_module
  }

let targets rec_module ~module_path =
  let rec of_member prefix { name; kind } =
    let path = [%string "%{prefix}.%{name}"] in
    match kind with
    | Nested inner -> of_member path inner
    | target_kind -> { path; target_kind; owner = rec_module }
  in
  List.map (of_member module_path) rec_module.members
;;

let bind_values env targets =
  List.fold_left
    (fun env { path; target_kind; _ } ->
       match target_kind with
       | Value value_ty -> bind env path value_ty
       | _ -> env)
    env
    targets
;;

let call ctx env gen { path; target_kind; _ } count =
  match target_kind with
  | Function { second_param; result } ->
    let second_arg = Option.map (gen.expr env) second_param in
    let values = not (List.exists restricted (result :: Option.to_list second_param)) in
    Some (result, Calls.call ctx ~values path (count :: Option.to_list second_arg))
  | Class { init; result; _ } ->
    let init_value = gen.expr env init in
    Some (result, [%string "((new %{path} %{paren init_value})#get %{count})"])
  | _ -> None
;;

let callable { target_kind; _ } =
  match target_kind with
  | Function _ | Class _ -> true
  | _ -> false
;;

(* A call to a placeholder raises, so the call is bound to a variable to fix when it runs.
   *)
let bound_call ctx env gen targets count =
  match List.filter callable targets with
  | [] -> None
  | callables ->
    let target = pick ctx callables in
    Option.map
      (fun (var_ty, value) -> { Bindings.var = fresh ctx "r"; var_ty; value })
      (call ctx env gen target count)
;;

let bound_reads ctx env gen targets =
  let read { path; target_kind; _ } =
    match target_kind with
    | Suspended var_ty -> Some (fun () -> var_ty, [%string "(Lazy.force %{path})"])
    | Exception var_ty ->
      Some
        (fun () ->
          let payload = gen.expr (raising_operand_env env) var_ty in
          let caught = fresh ctx "e" in
          ( var_ty
          , [%string
              "(try raise (%{path} %{payload}) with %{path} %{caught} -> %{caught})"] ))
    | Closure { param; result } ->
      Some (fun () -> result, [%string "(%{path} %{paren (gen.expr env param)})"])
    | Function _ | Value _ | Class _ | Nested _ -> None
  in
  let reads = List.filter_map read targets in
  (* The coins are drawn even if there is nothing to read. Otherwise, removing a member
     would shift all later draws. *)
  repeat ctx 0 2 (fun _ ->
    if reads = []
    then None
    else (
      let var_ty, value = pick ctx reads () in
      Some { Bindings.var = fresh ctx "r"; var_ty; value }))
  |> List.filter_map Fun.id
;;

(* Every call to another member lowers [count], so the recursion ends. [count] stays small
   because other groups call these functions too, and the number of calls multiplies. *)
let function_body ctx env gen targets ~count result =
  let env = bind env count Int in
  let reads = bound_reads ctx env gen targets in
  let env = bind_all env (Bindings.types reads) in
  let base = gen.expr env result in
  let calls = flip ~p:0.8 ctx in
  let continue =
    match
      if calls
      then bound_call ctx env gen targets [%string "((%{count} land 3) - 1)"]
      else None
    with
    | None -> gen.expr env result
    | Some { value; var_ty; _ } when var_ty = result && flip ctx -> value
    | Some call ->
      let step = gen.expr (bind env call.var call.var_ty) result in
      Bindings.lets [ call ] ^ step
  in
  [%string "%{Bindings.lets reads}if %{count} <= 0 then %{base} else %{continue}"]
;;

let class_definition ctx env gen modules targets ~user ~name ~init ~inherits result =
  (* An object cannot capture an unboxed value. *)
  let env = restrict_vars env (fun ty -> not (restricted ty)) in
  let init_var = fresh ctx "i" in
  let count = fresh ctx "n" in
  let env = bind env init_var init in
  (* A class reads its parent while its module is being defined, so the module of the
     parent must be defined first. *)
  let parents =
    List.filter_map
      (fun { path; target_kind; owner } ->
         match target_kind with
         | Class parent when parent.result = result && defined_before modules owner user
           -> Some (path, parent.init)
         | _ -> None)
      targets
  in
  let inherit_, get, body =
    if inherits && parents <> []
    then (
      let parent, parent_init = pick ctx parents in
      let init_value = gen.expr env parent_init in
      let inherited = fresh ctx "s" in
      let step = gen.expr (bind (bind_varying env count Int) inherited result) result in
      ( [%string "inherit %{parent} %{paren init_value} as super "]
      , "method! get"
      , [%string "let %{inherited} = super#get %{count} in %{step}"] ))
    else "", "method get", function_body ctx env gen targets ~count result
  in
  [%string
    "class %{name} (%{init_var} : %{init#Ty}) = object %{inherit_}%{get} (%{count} : \
     int) : %{result#Ty} = %{body} end"]
;;

let rec definition ctx env gen modules targets ~user { name; kind } =
  match kind with
  | Function { second_param; result } ->
    let attr = pick ctx [ ""; "[@inline never]"; "[@inline]" ] in
    let count = fresh ctx "n" in
    let second_params =
      List.map (fun param_ty -> fresh ctx "p", param_ty) (Option.to_list second_param)
    in
    let body =
      function_body ctx (bind_all env second_params) gen targets ~count result
      |> Used_params.all ctx result second_params
    in
    let params = Bindings.param_decls ((count, Int) :: second_params) in
    [%string "let%{attr} %{name} %{params} : %{result#Ty} = %{body}"]
  | Closure { param; result } ->
    let closure_ty = Arrow (param, result) in
    [%string "let %{name} : %{closure_ty#Ty} = %{gen.expr env closure_ty}"]
  | Suspended content_ty ->
    (* A lazy reads only the lazies of earlier modules, so that it cannot force itself. *)
    let earlier =
      List.filter (fun { owner; _ } -> owner.position < user.position) targets
    in
    let reads = bound_reads ctx env gen earlier in
    let content_env = bind_all (unobserved env) (Bindings.types reads) in
    let content = gen.expr content_env content_ty in
    [%string
      "let %{name} : %{content_ty#Ty} Lazy.t = lazy (%{Bindings.lets reads}%{content})"]
  | Value value_ty -> [%string "let %{name} : %{value_ty#Ty} = %{gen.expr env value_ty}"]
  | Exception payload_ty -> [%string "exception %{name} of %{payload_ty#Ty}"]
  | Class { init; result; inherits } ->
    class_definition ctx env gen modules targets ~user ~name ~init ~inherits result
  | Nested inner ->
    [%string
      "module %{name} = struct %{definition ctx env gen modules targets ~user inner} end"]
;;

let is_lazy { target_kind; _ } =
  match target_kind with
  | Suspended _ -> true
  | _ -> false
;;

(* This runs while the modules are being defined, so a call can reach a placeholder. The
   definition order is fixed, so every backend reaches the same one. *)
let value_during_definition ctx env gen targets ty =
  let count = [%string "%{int_in ctx 0 3#Int}"] in
  match bound_call ctx env gen targets count with
  | None -> gen.expr env ty
  | Some call ->
    let returned = gen.expr (bind env call.var call.var_ty) ty in
    let undefined = gen.expr env ty in
    with_rollback ctx env (fun restore ->
      [%string
        "(try %{Bindings.lets [ call ]}%{returned} with Undefined_recursive_module _ -> \
         %{restore}%{undefined})"])
;;

type functor_param =
  { arg : rec_module
  ; attr : string
  ; param : string
  ; param_signature : string
  }

let module_definition ctx env gen modules ~calls_early user =
  let user_signature = signature ctx user in
  let mentioned = List.filter (may_mention user) modules in
  let functor_param =
    if mentioned <> [] && flip ~p:0.3 ctx
    then (
      let arg = pick ctx mentioned in
      let attr = pick ctx [ ""; " [@inline never]"; " [@inline]" ] in
      let param_signature = signature ctx arg in
      Some { arg; attr; param = fresh ctx "Y"; param_signature })
    else None
  in
  let targets =
    List.concat_map
      (fun used ->
         let module_path =
           match functor_param with
           | Some { arg; param; _ } when arg == used -> param
           | _ -> used.module_name
         in
         targets used ~module_path)
      mentioned
  in
  let env = bind_values env targets in
  let early, env =
    if flip ~p:0.3 ctx && calls_early && List.exists callable targets
    then (
      let early_ty = value_type ctx in
      let early_value = value_during_definition ctx env gen targets early_ty in
      let var = fresh ctx "w" in
      [%string "let %{var} : %{early_ty#Ty} = %{early_value} "], bind env var early_ty)
    else "", env
  in
  let members =
    String.concat
      " "
      (List.map
         (fun member ->
            span ctx (fun () -> definition ctx env gen modules targets ~user member))
         user.members)
  in
  let structure = [%string "struct %{early}%{members} end"] in
  let body =
    match functor_param with
    | None -> structure
    | Some { arg; attr; param; param_signature } ->
      [%string
        "(functor%{attr} (%{param} : %{param_signature}) -> %{structure}) \
         (%{arg.module_name})"]
  in
  [%string "%{user.module_name} : %{user_signature} = %{body}"]
;;

type group =
  { items : string
  ; names : string list
  ; entry_call : string (* has the type that the caller asked for *)
  ; other_calls : (ty * string) list
    (* reach the members that nothing else may use, in a program without dead code *)
  ; exports : (string * ty) list
  }

(* Code after the group must not force a lazy earlier than the program would, because that
   can change the output. So lazies are not exported, and neither are functions that may
   force one. *)
let exported ~has_lazy { path; target_kind; _ } =
  match target_kind with
  | Function { second_param; result } when not has_lazy ->
    Some (path, function_ty second_param result)
  | Closure { param; result } -> Some (path, Arrow (param, result))
  | Value value_ty -> Some (path, value_ty)
  | Function _ | Suspended _ | Exception _ | Class _ | Nested _ -> None
;;

let group ctx env ty gen =
  (* A group contains many expressions, so most of them are only a variable or a literal.
     *)
  let gen =
    { gen with
      expr = (fun env ty -> (if flip ~p:0.3 ctx then gen.expr else gen.leaf) env ty)
    }
  in
  let entry = draw_function ctx ty in
  let beside_entry = draw_members ctx ty in
  let other_modules =
    up_to_two ctx (fun () ->
      match draw_members ctx ty with
      | [] -> [ draw_function ctx ty ]
      | members -> members)
  in
  let modules =
    List.mapi
      (fun position members -> { position; module_name = fresh ctx "R"; members })
      ((entry :: beside_entry) :: other_modules)
  in
  let all_targets =
    List.concat_map
      (fun rec_module -> targets rec_module ~module_path:rec_module.module_name)
      modules
  in
  (* Two kinds of groups make no calls while they are being defined. If a lazy reaches a
     placeholder, it raises the same exception every time it is forced later. In a
     reversed group, one more mention of a value, even in dead code, can change the
     definition order and so what a call reaches. *)
  let has_lazy = List.exists is_lazy all_targets in
  let reversed = flip ctx && not (List.for_all starts_as_placeholders modules) in
  let calls_early = not (has_lazy || reversed) in
  let inner = escape { env with vars = without_lazies env.vars } in
  let definitions =
    List.map
      (fun user ->
         span ctx (fun () -> module_definition ctx inner gen modules ~calls_early user))
      modules
  in
  let exports = List.filter_map (exported ~has_lazy) all_targets in
  let mutable_var, unnamed, exports =
    if flip ~p:0.3 ctx
    then (
      let mutable_var = fresh ctx "c" in
      let mutable_var_ty = first_order_type ctx in
      let initial = Literal.literal ctx mutable_var_ty in
      let inner = bind_values inner all_targets in
      let stored =
        if flip ctx && calls_early
        then value_during_definition ctx inner gen all_targets mutable_var_ty
        else gen.expr inner mutable_var_ty
      in
      ( [%string "let %{mutable_var} : %{mutable_var_ty#Ty} ref = ref %{initial}\n"]
      , [ [%string "_ : sig end = struct let () = %{mutable_var} := %{stored} end"] ]
      , ("!" ^ mutable_var, mutable_var_ty) :: exports ))
    else "", [], exports
  in
  let entry_target = List.hd all_targets in
  let count = [%string "(%{gen.expr env Int} land 3)"] in
  let _, entry_call = Option.get (call ctx env gen entry_target count) in
  let other_calls =
    if without_dead_code ()
    then
      List.concat_map
        (fun ({ path; target_kind; _ } as target) ->
           match target_kind with
           | Suspended content_ty -> [ content_ty, [%string "(Lazy.force %{path})"] ]
           | Closure { param; result } ->
             [ result, [%string "(%{path} %{paren (gen.expr env param)})"] ]
           | _ -> List.filter_map (call ctx env gen target) [ "0"; "3" ])
        all_targets
    else []
  in
  let definitions = definitions @ unnamed in
  let definitions = if reversed then List.rev definitions else definitions in
  let definitions = String.concat "\nand " definitions in
  { items = [%string "%{mutable_var}module rec %{definitions}\n"]
  ; names = List.map (fun rec_module -> rec_module.module_name) modules
  ; entry_call
  ; other_calls
  ; exports
  }
;;

let in_expression ctx env ty gen =
  let { items; entry_call; other_calls; exports; _ } = group ctx env ty gen in
  let other_calls =
    List.map
      (fun (var_ty, value) -> { Bindings.var = fresh ctx "r"; var_ty; value })
      other_calls
  in
  let result =
    if flip ctx
    then (
      let var = fresh ctx "r" in
      let body = gen.expr (bind (bind_all env exports) var ty) ty in
      [%string "let %{var} : %{ty#Ty} = %{entry_call} in %{body}"])
    else entry_call
  in
  let result =
    List.fold_left (Dependency.on_variable ctx ty) result (Bindings.types other_calls)
  in
  [%string "(let open struct %{items}end in %{Bindings.lets other_calls}%{result})"]
;;

let recursive_set ctx env ty gen =
  let elem_module = fresh ctx "R" in
  let set_module = fresh ctx "R" in
  let content_ty = first_order_type ctx in
  let first = fresh ctx "a" in
  let second = fresh ctx "b" in
  let first_value = gen.expr env content_ty in
  let second_value = gen.expr env content_ty in
  let acc = fresh ctx "acc" in
  let content = fresh ctx "x" in
  let initial = gen.expr env ty in
  let fold_env = bind (closure env) acc ty in
  let leaf = gen.expr (bind fold_env content content_ty) ty in
  (* This code does not run if both elements are equal, so without dead code it is
     short. *)
  let node = (if without_dead_code () then gen.leaf else gen.expr) fold_env ty in
  let content_name = show_ty content_ty in
  [%string
    "(let open struct module rec %{elem_module} : sig type t = Leaf of %{content_name} | \
     Node of %{set_module}.t val compare : t -> t -> int end = struct type t = Leaf of \
     %{content_name} | Node of %{set_module}.t let compare left right = match left, \
     right with Leaf x, Leaf y -> Stdlib.compare x y | Node x, Node y -> \
     %{set_module}.compare x y | Leaf _, Node _ -> -1 | Node _, Leaf _ -> 1 end and \
     %{set_module} : Set.S with type elt = %{elem_module}.t = Set.Make (%{elem_module}) \
     end in let %{first} : %{content_name} = %{first_value} in let %{second} : \
     %{content_name} = %{second_value} in %{set_module}.fold (fun elem (%{acc} : \
     %{ty#Ty}) : %{ty#Ty} -> match elem with %{elem_module}.Leaf %{content} -> %{leaf} | \
     %{elem_module}.Node inner -> if %{set_module}.mem (%{elem_module}.Leaf %{second}) \
     inner then %{acc} else %{node}) (%{set_module}.of_list [ %{elem_module}.Leaf \
     %{first}; %{elem_module}.Leaf %{second}; %{elem_module}.Node \
     (%{set_module}.singleton (%{elem_module}.Leaf %{first})) ]) %{paren initial})"]
;;

let forms ctx env ty gen =
  if on "recursive_modules"
  then
    [ form "recursive_module" (fun () -> in_expression ctx env ty gen) ]
    @ gate
        (not (restricted ty))
        [ form "recursive_set_functor" (fun () -> recursive_set ctx env ty gen) ]
  else []
;;
