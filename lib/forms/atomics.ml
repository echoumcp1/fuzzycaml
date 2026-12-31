open Config
open Ty
open Ctx
open Env

(* What the operations of [module_] update. [location] can be more than one argument, such
   as an array and an index. *)
type target =
  { module_ : string
  ; location : string
  ; content_ty : ty
  }

let atomic location content_ty = { module_ = "Atomic"; location; content_ty }

type operation =
  { result_ty : ty
  ; build : unit -> string
  }

let call target operation args =
  String.concat " " ([%string "%{target.module_}.%{operation}"] :: target.location :: args)
;;

let get target = call target "get" []

(* Atomic.Array has no [incr], no [decr] and none of the operations that only OxCaml has.
   *)
let is_array target = target.module_ = "Atomic.Array"

(* A function stored in an atomic can read that atomic and call itself forever. *)
let rec holds_function = function
  | Arrow _ -> true
  | List inner | Option inner | Or_null inner | Array inner -> holds_function inner
  | Pair (first, second) -> holds_function first || holds_function second
  | Unboxed_tuple component_tys -> List.exists holds_function component_tys
  | Int
  | Bool
  | Float
  | Char
  | Int64
  | String
  | Num _
  | Unboxed _
  | Unboxed_bool
  | Unboxed_unit
  | Named _ -> false
;;

(* In a loop, an update such as [s ^ s] doubles a string or a list each time. A declared
   type can contain one, so it is excluded too. *)
let rec fixed_size = function
  | Int | Bool | Float | Char | Int64 | Num _ | Unboxed _ | Unboxed_bool | Unboxed_unit ->
    true
  | Option inner | Or_null inner -> fixed_size inner
  | Pair (first, second) -> fixed_size first && fixed_size second
  | Unboxed_tuple component_tys -> List.for_all fixed_size component_tys
  | String | List _ | Array _ | Arrow _ | Named _ -> false
;;

(* Compare-and-set uses physical equality, and backends can disagree on whether two equal
   blocks are the same block. So the expected value is an immediate or the content itself.
   *)
let expected_content ctx env target expr =
  let constants =
    match target.content_ty with
    | Option _ -> [ "None" ]
    | List _ -> [ "[]" ]
    | Or_null _ -> [ null_constructor () ]
    | Named decl ->
      (match ctx.decls.(decl) with
       | Variant constructors ->
         List.filter_map
           (fun (constructor, args) -> if args = [] then Some constructor else None)
           constructors
       | Record _ | Record_unboxed_product _ -> [])
    | _ -> []
  in
  choose
    ctx
    ([ (fun () -> get target) ]
     @ (match target.content_ty with
        | Int | Bool | Char -> [ (fun () -> expr env target.content_ty) ]
        | _ -> [])
     @ if constants = [] then [] else [ (fun () -> pick ctx constants) ])
;;

(* The evaluation order of arguments is unspecified, so each operand is bound first. *)
let compare_with ctx env target expr build =
  let expected = fresh ctx "c" in
  let desired = fresh ctx "c" in
  let expected_expr = expected_content ctx env target expr in
  let desired_expr = expr env target.content_ty in
  [%string
    "(let %{expected} = %{expected_expr} in let %{desired} = %{desired_expr} in %{build \
     expected desired})"]
;;

let compare_and_set ctx env target expr =
  compare_with ctx env target expr (fun expected desired ->
    call target "compare_and_set" [ expected; desired ])
;;

let compare_exchange ctx env target expr =
  let seen = fresh ctx "c" in
  compare_with ctx env target expr (fun expected desired ->
    let set = call target "set" [ desired ] in
    ox_syntax
      (call target "compare_exchange" [ expected; desired ])
      [%string
        "let %{seen} = %{get target} in if %{seen} == %{expected} then %{set}; %{seen}"])
;;

let operations_with_result ctx env target expr =
  let content_ty = target.content_ty in
  [ { result_ty = content_ty
    ; build = (fun () -> call target "exchange" [ expr env content_ty ])
    }
  ; { result_ty = Bool; build = (fun () -> compare_and_set ctx env target expr) }
  ]
  @ (if !ox_mode && not (is_array target)
     then
       [ { result_ty = content_ty
         ; build = (fun () -> compare_exchange ctx env target expr)
         }
       ]
     else [])
  @
  if content_ty = Int
  then
    [ { result_ty = Int
      ; build = (fun () -> call target "fetch_and_add" [ expr env Int ])
      }
    ]
  else []
;;

(* The erased version must also compile with upstream OCaml, which does not have these
   operations. *)
let ox_arithmetic ctx env target expr =
  let operation, operator =
    pick
      ctx
      [ "add", "+"; "sub", "-"; "logand", "land"; "logor", "lor"; "logxor", "lxor" ]
  in
  let operand = fresh ctx "c" in
  let operand_expr = expr env Int in
  let updated = [%string "(%{get target} %{operator} %{operand})"] in
  ox_syntax
    (call target operation [ operand_expr ])
    [%string "(let %{operand} = %{operand_expr} in %{call target \"set\" [ updated ]})"]
;;

let update ctx env target expr =
  let content_ty = target.content_ty in
  let set env = call target "set" [ expr env content_ty ] in
  choose
    ctx
    ([ (fun () -> set env)
     ; (fun () ->
         let operation = pick ctx (operations_with_result ctx env target expr) in
         [%string "ignore (%{operation.build ()})"])
     ; (fun () ->
         let operation = pick ctx (operations_with_result ctx env target expr) in
         let result_expr = operation.build () in
         let result = fresh ctx "r" in
         let set_from_result = set (bind env result operation.result_ty) in
         [%string "(let %{result} = %{result_expr} in %{set_from_result})"])
     ; (fun () ->
         let { Branches.condition; if_true; _ } =
           Branches.on_value ctx env (compare_and_set ctx env target expr)
         in
         let set_after = set if_true in
         [%string "(if %{condition} then %{set_after})"])
     ]
     @ (if content_ty = Int && not (is_array target)
        then [ (fun () -> call target "incr" []); (fun () -> call target "decr" []) ]
        else [])
     @
     if content_ty = Int && !ox_mode && not (is_array target)
     then boost [ (fun () -> ox_arithmetic ctx env target expr) ]
     else [])
;;

let final_result ctx env target expr =
  let returning_content =
    List.filter
      (fun operation -> operation.result_ty = target.content_ty)
      (operations_with_result ctx env target expr)
  in
  choose
    ctx
    ((fun () -> get target)
     :: List.map (fun operation -> operation.build) returning_content)
;;

(* A closure cannot capture a local value, so the contents of a local atomic are read into
   variables before the updates. *)
let updates ctx env expr ~is_local ~can_loop ~reads operation =
  let loops = can_loop && flip ~p:0.7 ctx in
  let loop_var = fresh ctx "i" in
  let count = if loops then expr env Int else "" in
  let snapshots =
    if is_local then List.map (fun (read, ty) -> fresh ctx "now", read, ty) reads else []
  in
  let body_env =
    if is_local
    then bind_all env (List.map (fun (var, _, ty) -> var, ty) snapshots)
    else bind_all env reads
  in
  let last = Counts.draw ~mask:7 ~from:0 in
  let body_env =
    if loops then bind_varying ~seen:last.seen body_env loop_var Int else body_env
  in
  let operations = String.concat "; " (repeat ctx 0 3 (fun _ -> operation body_env)) in
  let used_snapshots =
    List.filter
      (fun (var, _, _) -> Text.mentions operations var || Emi.replacement_mentions var)
      snapshots
  in
  let bindings =
    List.map (fun (var, read, _) -> [%string "let %{var} = %{read} in "]) used_snapshots
  in
  let body = String.concat "" bindings ^ operations in
  if operations = ""
  then ""
  else if loops
  then [%string "for %{loop_var} = 0 to %{last.count count} do %{body} done; "]
  else body ^ "; "
;;

let draw_local ctx = !ox_mode && on "locals" && flip ~p:0.3 ctx
let local_mode is_local = if is_local then ox_syntax " @ local" "" else ""

let atomic_reference ctx env ty expr =
  let reference = fresh ctx "at" in
  let is_local = draw_local ctx in
  let target = atomic reference ty in
  let init = expr env ty in
  let updates =
    updates
      ctx
      env
      expr
      ~is_local
      ~can_loop:(fixed_size ty)
      ~reads:[ [%string "(%{get target})"], ty ]
      (fun env -> update ctx env target expr)
  in
  let result = final_result ctx env target expr in
  [%string
    "(let %{reference} : %{ty#Ty} Atomic.t%{local_mode is_local} = Atomic.make %{init} \
     in %{updates}%{result})"]
;;

(* [%atomic.loc] does not accept a mixed record, so its atomic field is updated only
   through block indices and plain writes. *)
let atomic_field ctx env ty expr =
  let record = fresh ctx "ar" in
  let is_local = draw_local ctx in
  let has_indices = !ox_mode && on "block_indices" in
  let is_mixed = has_indices && flip ctx in
  let field, neighbour, neighbour_ty =
    if is_mixed then "mx", "mf", unboxed_float else "ax", "ap", Int
  in
  let read = [%string "%{record}.%{field}"] in
  let through_location location = { module_ = "Atomic.Loc"; location; content_ty = ty } in
  let direct = through_location [%string "[%atomic.loc %{read}]"] in
  let through_index =
    ox_syntax
      { module_ = "Stdlib_stable.Idx_atomic"
      ; location = [%string "%{record} (.%{field})"]
      ; content_ty = ty
      }
      direct
  in
  let operation env =
    choose
      ctx
      ((if is_mixed
        then []
        else
          [ (fun () -> update ctx env direct expr)
          ; (fun () ->
              let location = fresh ctx "loc" in
              let update = update ctx env (through_location location) expr in
              [%string "(let %{location} = [%atomic.loc %{read}] in %{update})"])
          ])
       @ (if has_indices then [ (fun () -> update ctx env through_index expr) ] else [])
       @ [ (fun () -> [%string "%{read} <- %{expr env ty}"])
         ; (fun () -> [%string "%{record}.%{neighbour} <- %{expr env neighbour_ty}"])
         ])
  in
  let neighbour_init = expr env neighbour_ty in
  let init = expr env ty in
  let updates =
    updates
      ctx
      env
      expr
      ~is_local
      ~can_loop:(fixed_size ty)
      ~reads:[ read, ty; [%string "%{record}.%{neighbour}"], neighbour_ty ]
      operation
  in
  let final_target = if is_mixed then through_index else direct in
  let result = final_result ctx env final_target expr in
  [%string
    "(let %{record}%{local_mode is_local} = { %{neighbour} = %{neighbour_init}; %{field} \
     = %{init} } in %{updates}%{result})"]
;;

let atomic_array ctx env expr =
  let array = fresh ctx "aa" in
  let element index =
    { module_ = "Atomic.Array"
    ; location = [%string "%{array} %{index}"]
    ; content_ty = Int
    }
  in
  let drawn_element env = element [%string "((%{expr env Int}) land 3)"] in
  let init = expr env Int in
  let updates =
    updates
      ctx
      env
      expr
      ~is_local:false
      ~can_loop:true
      ~reads:[ [%string "(%{get (element \"0\")})"], Int ]
      (fun env -> update ctx env (drawn_element env) expr)
  in
  let result = get (drawn_element env) in
  [%string "(let %{array} = Atomic.Array.make 4 %{init} in %{updates}%{result})"]
;;

let forms ctx env ty gen =
  let expr = gen.expr in
  let storable =
    (not (holds_function ty))
    &&
    match ty with
    | Or_null _ -> true
    | _ -> not (restricted ty)
  in
  let forms =
    if not (on "atomics" && storable)
    then []
    else
      [ form "atomic_reference" (fun () -> atomic_reference ctx env ty expr) ]
      @ (if has "atomic_loc"
         then [ form "atomic_field" (fun () -> atomic_field ctx env ty expr) ]
         else [])
      @
      if has "atomic_array" && ty = Int
      then [ form "atomic_array" (fun () -> atomic_array ctx env expr) ]
      else []
  in
  if immediate ty then boost forms else forms
;;
