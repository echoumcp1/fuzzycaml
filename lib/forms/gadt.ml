open Config
open Ty
open Ctx
open Gen_ty
open Env

let rec gadt ctx env shape gen depth =
  let expr = gen.expr in
  let smaller sh = gadt ctx env sh gen (depth - 1) in
  let of_type node_ty = snd (smaller (Is node_ty)) in
  let literal_node () =
    let node_ty, first_code = gen.of_shape env shape in
    node_ty, [%string "(GLit %{first_code})"]
  in
  if depth <= 0
  then literal_node ()
  else
    choose
      ctx
      ([ literal_node
       ; (fun () ->
           let condition = of_type Bool in
           let node_ty, first = smaller shape in
           let second = of_type node_ty in
           node_ty, [%string "(GIf (%{condition}, %{first}, %{second}))"])
       ; (fun () ->
           match smaller (Pair_of (shape, Any first_order_types)) with
           | Pair (first, _), pair -> first, [%string "(GFst %{pair})"]
           | _ -> assert false)
       ; (fun () ->
           match smaller (Pair_of (Any first_order_types, shape)) with
           | Pair (_, second), pair -> second, [%string "(GSnd %{pair})"]
           | _ -> assert false)
       ]
       @
       match shape with
       | Is Int ->
         [ (fun () -> Int, [%string "(GInt %{expr env Int})"])
         ; (fun () ->
             let first = of_type Int in
             let second = of_type Int in
             Int, [%string "(GAdd (%{first}, %{second}))"])
         ]
       | Is Bool ->
         [ (fun () -> Bool, [%string "(GBool %{expr env Bool})"])
         ; (fun () ->
             let first = of_type Int in
             let second = of_type Int in
             Bool, [%string "(GLe (%{first}, %{second}))"])
         ]
       | Is (Pair (first, second)) ->
         [ (fun () ->
             let first_code = of_type first in
             let second_code = of_type second in
             Pair (first, second), [%string "(GPair (%{first_code}, %{second_code}))"])
         ]
       | Pair_of (first_shape, second_shape) ->
         [ (fun () ->
             let first, first_code = smaller first_shape in
             let second, second_code = smaller second_shape in
             Pair (first, second), [%string "(GPair (%{first_code}, %{second_code}))"])
         ]
       | _ -> [])
;;

(* A call to a function on a GADT witness, defined in a local module, whose
   branches are generated at the types the witness constructors refine to. The
   result is [a], [a array] or [a option] for the witness's type [a], so a
   function returning arrays has branches that store elements differently. *)
let witness_match ctx env ty gen =
  let wrap, elem_ty =
    match ty with
    | Array elem_ty -> (fun t -> Array t), elem_ty
    | Option elem_ty -> (fun t -> Option t), elem_ty
    | _ -> Fun.id, ty
  in
  let generic x n =
    match ty with
    | Array _ -> [%string "Array.make ((%{n} land 15) + 1) %{x}"]
    | Option _ -> [%string "Some %{x}"]
    | _ -> x
  in
  (* The function has one caller, so the branches of other types are dead code. *)
  let others =
    List.init
      (if without_dead_code () then 0 else int_in ctx 1 3)
      (fun _ -> decode ctx value_types)
  in
  let index = int_in ctx 0 (List.length others) in
  let witness_tys =
    List.filteri (fun i _ -> i < index) others
    @ (elem_ty :: List.filteri (fun i _ -> i >= index) others)
  in
  let polymorphic = flip ctx in
  let x = fresh ctx "x" in
  let n = fresh ctx "n" in
  let constructor i = [%string "W%{i#Int}"] in
  let constructors =
    List.mapi (fun i t -> [%string "| %{constructor i} : %{t#Ty} w"]) witness_tys
    @ if polymorphic then [ "| Wany : 'a w" ] else []
  in
  (* In a program without dead code, some calls use [Wany] and others the known
     witness. *)
  let use_any =
    if polymorphic && without_dead_code () then Some (Branches.draw ctx env gen) else None
  in
  let known_env =
    Option.fold use_any ~none:env ~some:(fun { Branches.if_false; _ } -> if_false)
  in
  let branches =
    List.mapi
      (fun i t ->
         let body = gen.expr (bind (bind (closure known_env) x t) n Int) (wrap t) in
         [%string "| %{constructor i} -> %{body}"])
      witness_tys
    @ if polymorphic then [ [%string "| Wany -> %{generic x n}"] ] else []
  in
  let result =
    match ty with
    | Array _ -> "a array"
    | Option _ -> "a option"
    | _ -> "a"
  in
  let m = fresh ctx "W" in
  let witness =
    let known = [%string "%{m}.%{constructor index}"] in
    let any = [%string "%{m}.Wany"] in
    match use_any with
    | Some { condition; _ } -> [%string "(if %{condition} then %{any} else %{known})"]
    | None -> if polymorphic && flip ctx then any else known
  in
  let constructors = String.concat " " constructors in
  let branches = String.concat " " branches in
  [%string
    "(let module %{m} = struct type _ w = %{constructors} let f : type a. a w -> int -> \
     a -> %{result} = fun w %{n} %{x} -> match w with %{branches} end in %{m}.f \
     %{witness} %{gen.expr env Int} %{gen.expr env elem_ty})"]
;;

let forms ctx env ty gen =
  boost
    (if first_order ty && on "gadt"
     then
       [ form "gadt" (fun () -> [%string "(geval %{snd (gadt ctx env (Is ty) gen 3)})"]) ]
     else [])
  @
  if on "gadt" && not (restricted ty)
  then (
    match ty with
    | (Array elem_ty | Option elem_ty) when restricted elem_ty -> []
    | _ -> [ form "witness_match" (fun () -> witness_match ctx env ty gen) ])
  else []
;;
