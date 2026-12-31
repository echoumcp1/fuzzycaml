open Config
open Ty
open Ctx
open Gen_ty
open Env
open Bindings

(* Many ints and floats live across an opaque call, so some must be spilled. *)
let register_pressure ctx env ty gen =
  let expr = gen.expr in
  let count = int_in ctx 8 20 in
  let vars =
    bindings
      ctx
      gen
      env
      count
      { value_types with only = Some [ Int; Float ] }
      (fun var_ty -> if var_ty = Int then "i" else "f")
  in
  let typed_vars = types vars in
  let parity = fresh ctx "k" in
  let body_env = bind_all (bind env parity Int) typed_vars in
  let sum var_ty plus zero =
    match List.filter (fun (_, t') -> t' = var_ty) typed_vars with
    | [] -> zero
    | matching -> String.concat plus (List.map fst matching)
  in
  let ints = sum Int " + " "0" in
  let floats = sum Float " +. " "0." in
  (* Each int flips the branch, where an equality would almost never hold. *)
  let { Branches.condition; if_true; if_false } =
    Branches.on_value
      ctx
      body_env
      [%string
        "(((%{ints} + %{parity}) land 1 = 0) <> (%{floats} > float_of_int %{parity}))"]
  in
  let else_ = expr if_false ty in
  let then_ = expr if_true ty in
  [%string
    "(%{lets vars} let %{parity} = (Sys.opaque_identity succ) %{expr env Int} in if \
     %{condition} then %{then_} else %{else_})"]
;;

(* More int and float parameters than arm64 passes in registers, in a
   function that calls itself in tail position. Sometimes there are more than
   the registers and the domain state area hold together, so the rest go on
   the stack and the call in tail position cannot be a tail call. Arguments
   are let-bound because their evaluation order is unspecified. *)
let many_args ctx env ty gen =
  let expr = gen.expr in
  let fn = fresh ctx "go" in
  let remaining = fresh ctx "n" in
  let first_count = fresh ctx "m" in
  let narrow = int_in ctx 9 14 in
  let wide = if flip ~p:0.25 ctx then int_in ctx 1 200 else 0 in
  let first_args =
    List.init narrow (fun _ ->
      let var_ty, value =
        gen.of_shape
          ~candidates:[ Int; Float ]
          ~p:0.67
          (operand_env env)
          (Any first_order_types)
      in
      { var = fresh ctx "b"; var_ty; value })
    @ List.init wide (fun _ ->
      let var_ty = pick ctx [ Int; Float ] in
      { var = fresh ctx "b"; var_ty; value = Literal.literal ctx var_ty })
  in
  let params = List.map (fun arg -> fresh ctx "a", arg.var_ty) first_args in
  let body_env = bind_all (bind (closure env) remaining Int) params in
  (* Recursive calls mostly pass parameters through, to keep programs small. *)
  let arg index arg_ty =
    let same_type = List.filter (fun (_, t') -> t' = arg_ty) params in
    if index < narrow && flip ~p:0.3 ctx
    then expr body_env arg_ty
    else fst (pick ctx same_type)
  in
  let inner_args =
    List.mapi
      (fun index (_, var_ty) ->
         let value = arg index var_ty in
         { var = fresh ctx "b"; var_ty; value })
      params
  in
  let outer_lets, first_operands = Bindings.operands ctx first_args in
  let outer_args = String.concat " " (first_count :: first_operands) in
  let inner_lets, inner_operands = Bindings.operands ctx inner_args in
  let recursive_args =
    String.concat " " ([%string "(%{remaining} - 1)"] :: inner_operands)
  in
  let head =
    choose ctx [ (fun () -> fn); (fun () -> [%string "(%{fn} [@inlined never])"]) ]
  in
  let count_expr = expr (operand_env env) Int in
  let steps = Counts.draw ~mask:7 ~from:1 in
  let base = expr body_env ty |> Used_params.all ctx ty params in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let decls = param_decls params in
  [%string
    "(let%{attr} rec %{fn} (%{remaining} : int) %{decls} : %{ty#Ty} = if %{remaining} <= \
     0 then %{base} else (%{inner_lets}%{fn} %{recursive_args}) in let %{first_count} = \
     %{steps.count count_expr} in %{outer_lets}%{head} %{outer_args})"]
;;

(* A million calls in tail position, which overflow the stack programs run with
   unless each is a tail call. The loop only passes values through, so that it
   stays fast. *)
let loop ctx env ty gen =
  let fn = fresh ctx "go" in
  let other = fresh ctx "go" in
  let n = fresh ctx "n" in
  let acc = fresh ctx "acc" in
  let mutual = flip ctx in
  let callee = if mutual then other else fn in
  let call () =
    pick
      ctx
      [ [%string "%{callee} (%{n} - 1) %{acc}"]
      ; [%string "(Sys.opaque_identity %{callee}) (%{n} - 1) %{acc}"]
      ]
  in
  (* Steps run a million times, so their values are the loop's variables and
     opaque literals bound before the loop, which steps would otherwise
     allocate on every iteration. Opaque, so that blocks built from them are
     allocated at run time instead of statically. *)
  let constants = ref [] in
  let value env bound_ty =
    match List.filter (fun (_, var_ty) -> var_ty = bound_ty) env.vars with
    | [] ->
      let c = fresh ctx "c" in
      let literal = Literal.literal ctx bound_ty in
      constants
      := [%string "let %{c} : %{bound_ty#Ty} = Sys.opaque_identity %{literal} in "]
         :: !constants;
      c
    | vars -> fst (pick ctx vars)
  in
  let opaque_n = [%string "Sys.opaque_identity %{n}"] in
  let rec step depth env =
    let inner env = if depth = 0 then call () else step (depth - 1) env in
    choose
      ctx
      ([ (fun () -> [%string "(if %{n} land 1 = 0 then %{inner env} else %{inner env})"])
       ; (fun () ->
           [%string
             "(match %{n} land 3 with 0 -> %{inner env} | 1 -> %{inner env} | _ -> \
              %{inner env})"])
       ; (fun () ->
           let x = fresh ctx "x" in
           let x_ty = decode ctx value_types in
           [%string
             "(let %{x} : %{x_ty#Ty} = %{value env x_ty} in %{inner (bind env x x_ty)})"])
       ; (fun () ->
           let x_ty = decode ctx value_types in
           [%string "(ignore %{value env x_ty}; %{inner env})"])
       ; (fun () ->
           [%string "((try ignore (%{opaque_n}) with Exit -> ()); %{inner env})"])
       ; (fun () ->
           [%string
             "(match %{opaque_n} with _ -> %{inner env} | exception Exit -> %{acc})"])
       ; (fun () -> [%string "(%{inner env} : %{ty#Ty})"])
       ]
       @
       if !ox_mode && on "locals"
       then
         [ (fun () ->
             let x = fresh ctx "x" in
             let x_ty = decode ctx Locals.boxed_types in
             let bound =
               match Locals.stack_allocation ctx value x_ty env with
               | Some build ->
                 let stack = ox_syntax "stack_ " "" in
                 [%string "Sys.opaque_identity (%{stack}%{build ()})"]
               | None -> value env x_ty
             in
             let local = ox_syntax " @ local" "" in
             [%string
               "(let %{x} : %{x_ty#Ty}%{local} = %{bound} in %{inner (bind_local env x \
                x_ty)})"])
         ]
       else [])
  in
  let signature = [%string "(%{n} : int) (%{acc} : %{ty#Ty}) : %{ty#Ty}"] in
  let other_def =
    if mutual then [%string " and %{other} %{signature} = %{fn} %{n} %{acc}"] else ""
  in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  let loop_env =
    bind
      (bind { (closure env) with vars = []; param_requests = None; path = None } n Int)
      acc
      ty
  in
  let body = step (int_in ctx 0 3) loop_env in
  let constants = String.concat "" (List.rev !constants) in
  [%string
    "(%{constants}let%{attr} rec %{fn} %{signature} = if %{n} <= 0 then %{acc} else \
     %{body}%{other_def} in %{fn} 1_000_000 %{gen.expr env ty})"]
;;

(* Sometimes the loop passes a function through, and its result is applied. *)
let tail_loop ctx env ty gen =
  if without_dead_code () && env.path <> None
  then (
    (* A program without dead code calls the function around the loop many times. The
       loop is slow, so it runs in only one of these calls. *)
    match Branches.in_separate_call ctx env with
    | Some { condition; if_false; _ } ->
      let looped = loop ctx env ty { gen with expr = gen.leaf } in
      [%string "(if %{condition} then %{looped} else %{gen.expr if_false ty})"]
    | None -> raise Inapplicable)
  else if flip ctx
  then loop ctx env ty gen
  else (
    let arg_ty, arg = gen.of_shape env (Any all_types) in
    let fn_ty = Arrow (arg_ty, ty) in
    Calls.call ctx ~values:(not (restricted arg_ty)) (loop ctx env fn_ty gen) [ arg ])
;;

(* Fresh allocations live across a collection and are used afterward, so the GC
   must find them wherever the backend keeps them, and skip the unboxed values
   among them. *)
let gc ctx env ty gen =
  let allocations = bindings ctx gen env (int_in ctx 2 6) all_types (fun _ -> "g") in
  let gc =
    pick
      ctx
      [ "Gc.minor ()"
      ; "Gc.minor ()"
      ; full_collection "Gc.full_major"
      ; full_collection "Gc.compact"
      ]
  in
  [%string
    "(%{lets allocations}%{gc}; %{gen.expr (bind_all env (types allocations)) ty})"]
;;

(* A collection promotes a block, which then holds a younger value, so the store
   must record it for the next collection to find. *)
let write_barrier ctx env ty gen =
  let expr = gen.expr in
  let stored () = [%string "(%{expr env ty} : %{ty#Ty})"] in
  let array () =
    let container = fresh ctx "c" in
    let index = fresh ctx "i" in
    (* An array of more than 256 words, which even 8-bit elements reach at 2049,
       is allocated in the major heap directly. *)
    let base = pick ctx [ 1; 2049 ] in
    [%string
      "(let %{container} = array_make (%{base#Int} + (%{expr env Int} land 7)) %{stored \
       ()} in Gc.minor (); let %{index} = (%{expr env Int} land max_int) mod \
       array_length %{container} in array_set %{container} %{index} %{stored ()}; \
       Gc.minor (); array_get %{container} %{index})"]
  in
  let field decl (field : record_field) () =
    let container = fresh ctx "c" in
    [%string
      "(let %{container} = %{fresh_record ctx env gen decl} in Gc.minor (); \
       %{container}.%{field.name} <- %{stored ()}; Gc.minor (); \
       %{container}.%{field.name})"]
  in
  (if array_elem ctx ty then [ array ] else [])
  @ List.concat_map
      (fun (decl, decl_def) ->
         match decl_def with
         | Record fields ->
           List.filter_map
             (fun (f : record_field) ->
                if f.is_mutable && f.ty = ty then Some (field decl f) else None)
             fields
         | Record_unboxed_product _ | Variant _ -> [])
      (indexed_decls ctx)
;;

(* The runtime copies, measures, weakly holds or finalises [x], walking it by its
   layout. The address of a constant extension constructor is its identity, so
   those are not copied. *)
let walk ctx x ty =
  let copyable = not (is_extension ty) in
  choose
    ctx
    (gate
       copyable
       [ (fun () ->
           [%string
             "(if Obj.is_block (Obj.repr %{x}) then (Obj.obj (Obj.dup (Obj.repr %{x})) : \
              %{ty#Ty}) else %{x})"])
       ]
     @ [ (fun () -> [%string "(ignore (Obj.reachable_words (Obj.repr %{x})); %{x})"])
       ; (fun () ->
           let get =
             pick ctx ("Weak.get" :: (if copyable then [ "Weak.get_copy" ] else []))
           in
           [%string
             "(let w = Weak.create 1 in Weak.set w 0 (Some %{x}); %{full_collection \
              \"Gc.full_major\"}; match %{get} w 0 with Some y -> y | None -> %{x})"])
       ; (fun () ->
           [%string
             "(let k = ref 0 in let e = Ephemeron.K1.make k %{x} in %{full_collection \
              \"Gc.full_major\"}; match Ephemeron.K1.query e k with Some y -> y | None \
              -> %{x})"])
         (* Some values cannot be finalised, and when the finaliser runs depends on
         the backend, so it does nothing visible. *)
       ; (fun () ->
           [%string
             "((try Gc.finalise (fun v -> ignore (Sys.opaque_identity v)) %{x} with \
              Invalid_argument _ -> ()); %{x})"])
       ])
;;

let walked ctx env ty gen =
  let x = fresh ctx "x" in
  [%string "(let %{x} : %{ty#Ty} = %{gen.expr env ty} in %{walk ctx x ty})"]
;;

(* Marshal walks [x] by its layout to copy it, and refuses mixed blocks, which
   the erased version does not have, so a refusal is not seen. *)
let marshal ctx x ty =
  let flags =
    pick
      ctx
      ([ "[]"; "[ Marshal.Closures ]" ]
       (* A recursive value is cyclic. *)
       @ if on "recursive_values" then [] else [ "[ Marshal.No_sharing ]" ])
  in
  let copy =
    if flip ctx
    then [%string "Marshal.from_string (Marshal.to_string %{x} %{flags}) 0"]
    else (
      let offset = int_in ctx 1 9 in
      [%string
        "Marshal.from_bytes (Bytes.cat (Bytes.make %{offset#Int} 'm') \
         (Marshal.to_bytes          %{x} %{flags})) %{offset#Int}"])
  in
  [%string
    "(match (%{copy} : %{ty#Ty}) with y -> y | exception Invalid_argument _ -> %{x})"]
;;

let marshaled ctx env ty gen =
  let x = fresh ctx "x" in
  [%string "(let %{x} : %{ty#Ty} = %{gen.expr env ty} in %{marshal ctx x ty})"]
;;

(* Records with an unboxed field, which the runtime scans differently from other
   records. Few expressions have their type, so a fresh one is walked beside the
   expression, which can then read it. *)
let mixed_records ctx =
  List.filter_map
    (fun (decl, decl_def) ->
       match decl_def with
       | Record fields when List.exists (fun (f : record_field) -> restricted f.ty) fields
         -> Some decl
       | Record _ | Record_unboxed_product _ | Variant _ -> None)
    (indexed_decls ctx)
;;

let walked_mixed ctx env ty gen decls ~walk =
  let decl = pick ctx decls in
  let x = fresh ctx "x" in
  let record_ty = Named decl in
  let walked = walk ctx x record_ty in
  [%string
    "(let %{x} : %{record_ty#Ty} = %{fresh_record ctx env gen decl} in let %{x} : \
     %{record_ty#Ty} = %{walked} in %{gen.expr (bind env x record_ty) ty})"]
;;

(* An interrupt callback may raise in the middle of it, and then it runs again.
   [pure] leaves out lazies from outside, which, interrupted while forced, would
   raise [Sys.Break] again when the retry forces them. *)
let interrupted env ty gen = [%string "(attempt (fun () -> %{gen.expr (pure env) ty}))"]

let forms ctx env ty gen =
  let value = not (restricted ty) in
  (if first_order ty
   then [ form "register_pressure" (fun () -> register_pressure ctx env ty gen) ]
   else [])
  @ (if value && on "many_args"
     then [ form "many_args" (fun () -> many_args ctx env ty gen) ]
     else [])
  (* Inside a function, the loop could run once per call. *)
  @ (if value && on "tail_calls" && not env.in_fun
     then [ form "tail_call_loop" (fun () -> tail_loop ctx env ty gen) ]
     else [])
  @ boost
      (if value && on "gc"
       then
         [ form "collection" (fun () -> gc ctx env ty gen)
         ; (* Lets a shrunk program keep a collection inside a call without
              the construct that first caused it. *)
           form "collection" (fun () -> [%string "(collect %{gen.expr env ty})"])
         ]
       else [])
  @ (if on "gc"
     then List.map (form "write_barrier") (write_barrier ctx env ty gen)
     else [])
  @ (let decls = mixed_records ctx in
     (if on "gc" && decls <> []
      then
        [ form "mixed_record_walk" (fun () -> walked_mixed ctx env ty gen decls ~walk) ]
      else [])
     @
     let decls = List.filter (fun decl -> marshalable (Named decl)) decls in
     if on "marshal" && decls <> []
     then
       [ form "mixed_record_walk" (fun () ->
           walked_mixed ctx env ty gen decls ~walk:marshal)
       ]
     else [])
  @ (if value && on "marshal" && marshalable ty
     then [ form "marshal" (fun () -> marshaled ctx env ty gen) ]
     else [])
  @ boost
      (if value && on "interrupts"
       then [ form "interrupt" (fun () -> interrupted env ty gen) ]
       else [])
  @
  match ty with
  | Arrow _ -> []
  | _ ->
    if value && on "gc"
    then [ form "heap_walk" (fun () -> walked ctx env ty gen) ]
    else []
;;
