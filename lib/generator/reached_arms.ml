(* Matches for programs without dead code, where some call reaches each arm. *)
open Ctx
open Ty
open Pattern
open Env

let rec holds_array ctx = function
  | Arr _ -> true
  | List ty | Option ty | Or_null ty -> holds_array ctx ty
  | Pair (first, second) -> holds_array ctx first || holds_array ctx second
  | UTuple tys -> List.exists (holds_array ctx) tys
  | Named decl ->
    (match ctx.decls.(decl) with
     | URecord fields -> List.exists (fun (_, ty) -> holds_array ctx ty) fields
     | Record _ | Variant _ -> false)
  | _ -> false
;;

type reached_arm =
  { arm_pattern : pattern
  ; arm_example : concrete_value
  }

(* Each pattern has an example that no earlier pattern matches. *)
type reached_arms =
  { arms : reached_arm list
  ; other_example : concrete_value option (* matches no pattern *)
  ; exhaustive : bool
  }

let draw ?p ctx scrutinee_ty ~max_arms ~constants =
  let draw ~binds =
    let arm_pattern = pattern ~at_root:true ~constants ctx scrutinee_ty 3 ~binds in
    let { value; value_shape }, draws = Draw.with_draws arm_pattern.example in
    let number =
      match value_shape with
      | Block (literal, []) -> Branches.number_of_literal scrutinee_ty literal
      | _ -> Branches.number_of_literal scrutinee_ty value
    in
    arm_pattern, value_shape, { code = value; number; draws }
  in
  let unmatched arms shape =
    List.for_all (fun arm -> matches arm.arm_pattern.shape shape = Some false) arms
  in
  let drawn = repeat ?p ctx 1 max_arms (fun _ -> draw ~binds:true) in
  let arms =
    List.fold_left
      (fun arms (arm_pattern, shape, arm_example) ->
         if unmatched arms shape then arms @ [ { arm_pattern; arm_example } ] else arms)
      []
      drawn
  in
  let exhaustive = List.exists (fun arm -> irrefutable ctx arm.arm_pattern.shape) arms in
  let rec draw_other attempts =
    if attempts = 0
    then None
    else (
      let _, shape, example = draw ~binds:false in
      if unmatched arms shape then Some example else draw_other (attempts - 1))
  in
  let other_example = if exhaustive then None else draw_other 4 in
  match other_example, List.rev arms with
  | None, last :: (_ :: _ as before) when not exhaustive ->
    (* The patterns may match every value, so a last arm for all other values might never
       run. It takes the place of the last pattern. *)
    { arms = List.rev before; other_example = Some last.arm_example; exhaustive }
  | _ -> { arms; other_example; exhaustive }
;;

type code =
  { scrutinee : string
  ; arms_code : string
  ; on_failure : string option
    (* what a handler for [Match_failure] returns, if some value matches no arm *)
  }

let select
      ?(can_fail = false)
      ctx
      env
      scrutinee_ty
      gen
      { arms; other_example; exhaustive }
      ~result
  =
  let examples =
    List.map (fun arm -> arm.arm_example) arms @ Option.to_list other_example
  in
  (* Generated reads expect an array with at least one element, but an example can be
     empty. *)
  let usable (_, var_ty) = not (holds_array ctx var_ty) in
  let { Branches.selected; envs } = Branches.one_of ctx env gen scrutinee_ty examples in
  let arm { arm_pattern = { text; bound; _ }; _ } arm_env =
    let arm_env = bind_all arm_env (List.filter usable bound) in
    if other_example <> None && flip ~p:0.3 ctx
    then (
      let { Branches.condition; if_true; _ } = Branches.draw ctx arm_env gen in
      [%string "| %{text} when %{condition} -> %{result if_true}"])
    else [%string "| %{text} -> %{result arm_env}"]
  in
  let fails = can_fail && other_example <> None && flip ~p:0.4 ctx in
  let on_failure = ref None in
  let rec all_arms arms envs =
    match arms, envs with
    | first :: arms, env :: envs ->
      let first = arm first env in
      first :: all_arms arms envs
    | [], env :: _ when fails ->
      on_failure := Some (result env);
      []
    | [], env :: _ ->
      let var = fresh ctx "m" in
      let env = bind_all env (List.filter usable [ var, scrutinee_ty ]) in
      [ [%string "| %{var} -> %{result env}"] ]
    | [], [] -> if exhaustive then [] else [ "| _ -> assert false" ]
    | _ :: _, [] -> assert false
  in
  let arms_code = String.concat " " (all_arms arms envs) in
  { scrutinee = selected; arms_code; on_failure = !on_failure }
;;

let with_failure_handler { on_failure; _ } matched =
  match on_failure with
  | None -> matched
  | Some result -> [%string "(try %{matched} with Match_failure _ -> %{result})"]
;;
