(* Matches for programs without dead code, where some call reaches each arm. *)
open Ctx
open Ty
open Pattern
open Env

let rec holds_array ctx = function
  | Array _ -> true
  | List ty | Option ty | Or_null ty -> holds_array ctx ty
  | Pair (first, second) -> holds_array ctx first || holds_array ctx second
  | Unboxed_tuple tys -> List.exists (holds_array ctx) tys
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record_unboxed_product fields ->
       List.exists (fun (_, ty) -> holds_array ctx ty) fields
     | Record _ | Variant _ -> false)
  | _ -> false
;;

type reached_arm =
  { arm_pattern : pattern
  ; examples : concrete_value list (* one or more *)
  }

(* Each pattern has examples that no earlier pattern matches. *)
type reached_arms =
  { arms : reached_arm list
  ; others : others
  ; exhaustive : bool
  }

(* The values that no pattern matches. *)
and others =
  | Not_found
  | Example of concrete_value
  | Matched_again of reached_arms (* by a second match in the last arm *)

let rec names = function
  | Block (name, parts) -> name :: List.concat_map names parts
  | Anything | One_of _ | Characters _ -> []
;;

let rec draw
          ?p
          ?(accepts = Fun.const true)
          ?(nests = true)
          ctx
          scrutinee_ty
          ~max_arms
          ~constants
  =
  let draw_example pattern =
    let { value; value_shape }, draws = Draw.with_draws pattern.example in
    let number =
      match value_shape with
      | Block (literal, []) -> Branches.number_of_literal scrutinee_ty literal
      | _ -> Branches.number_of_literal scrutinee_ty value
    in
    value_shape, { code = value; number; draws; constants = names value_shape }
  in
  let draw_pattern ~binds = pattern ~at_root:true ~constants ctx scrutinee_ty 3 ~binds in
  let unmatched arms shape =
    accepts shape
    && List.for_all (fun arm -> matches arm.arm_pattern.shape shape = Some false) arms
  in
  let drawn =
    repeat ?p ctx 1 max_arms (fun _ ->
      let arm_pattern = draw_pattern ~binds:true in
      let example = draw_example arm_pattern in
      arm_pattern, example :: repeat ~p:0.3 ctx 0 2 (fun _ -> draw_example arm_pattern))
  in
  let arms =
    List.fold_left
      (fun arms (arm_pattern, examples) ->
         match List.filter (fun (shape, _) -> unmatched arms shape) examples with
         | [] -> arms
         | examples -> arms @ [ { arm_pattern; examples = List.map snd examples } ])
      []
      drawn
  in
  let exhaustive = List.exists (fun arm -> irrefutable ctx arm.arm_pattern.shape) arms in
  let rec draw_other attempts =
    if attempts = 0
    then Not_found
    else (
      let shape, example = draw_example (draw_pattern ~binds:false) in
      if unmatched arms shape then Example example else draw_other (attempts - 1))
  in
  let others =
    if exhaustive
    then Not_found
    else if nests && flip ~p:0.3 ctx
    then (
      let again =
        draw
          ?p
          ~accepts:(unmatched arms)
          ~nests:false
          ctx
          scrutinee_ty
          ~max_arms
          ~constants
      in
      if again.arms = [] then draw_other 4 else Matched_again again)
    else draw_other 4
  in
  match others, List.rev arms with
  | Not_found, last :: (_ :: _ as before) when not exhaustive ->
    (* The patterns may match every value, so a last arm for all other values might never
       run. It takes the place of the last pattern. *)
    { arms = List.rev before; others = Example (List.hd last.examples); exhaustive }
  | _ -> { arms; others; exhaustive }
;;

type code =
  { scrutinee : string
  ; arms_code : string
  ; on_failure : string option
    (* what a handler for [Match_failure] returns, if some value matches no arm *)
  }

let rec example_groups { arms; others; _ } =
  List.map (fun arm -> arm.examples) arms
  @
  match others with
  | Not_found -> []
  | Example example -> [ [ example ] ]
  | Matched_again again -> example_groups again
;;

let select ?(can_fail = false) ctx env scrutinee_ty gen reached ~result ~otherwise =
  (* Generated reads expect an array with at least one element, but an example can be
     empty. *)
  let bind_usable env vars =
    bind_all env (List.filter (fun (_, ty) -> not (holds_array ctx ty)) vars)
  in
  let { Branches.selected; envs } =
    Branches.one_of ctx env gen scrutinee_ty (example_groups reached)
  in
  let remaining_envs = ref envs in
  let next_env () =
    match !remaining_envs with
    | env :: envs ->
      remaining_envs := envs;
      env
    | [] -> invalid_arg "Reached_arms.select"
  in
  let on_failure = ref None in
  let rec code_of { arms; others; exhaustive } ~can_fail =
    let last = List.length arms - 1 in
    let arm index { arm_pattern = { text; bound; _ }; _ } =
      let arm_env = bind_usable (next_env ()) bound in
      (* If the guard is false, a later arm has to match. *)
      let can_have_guard = others <> Not_found || (exhaustive && index < last) in
      let guard =
        if flip ~p:(if can_have_guard then 0.35 else 0.) ctx
        then Branches.find ctx arm_env ~unknown:(fun () -> gen.expr arm_env Bool)
        else None
      in
      match guard with
      | Some { condition; if_true; _ } ->
        [%string "| %{text} when %{condition} -> %{result if_true}"]
      | None -> [%string "| %{text} -> %{result arm_env}"]
    in
    let known_arms = List.mapi arm arms in
    let last_arm =
      match others with
      | Not_found ->
        (* A call that is added for other code can pass a value that is no example. *)
        if exhaustive then "" else [%string "| _ -> %{otherwise ()}"]
      | Example _ when can_fail && flip ~p:0.4 ctx ->
        on_failure := Some (result (next_env ()));
        ""
      | Example _ ->
        let var = fresh ctx "m" in
        let env = bind_usable (next_env ()) [ var, scrutinee_ty ] in
        [%string "| %{var} -> %{result env}"]
      | Matched_again again ->
        let var = fresh ctx "m" in
        [%string "| %{var} -> (match %{var} with %{code_of again ~can_fail:false})"]
    in
    String.concat " " (known_arms @ [ last_arm ])
  in
  let arms_code = code_of reached ~can_fail in
  { scrutinee = selected; arms_code; on_failure = !on_failure }
;;

let with_failure_handler { on_failure; _ } matched =
  match on_failure with
  | None -> matched
  | Some result -> [%string "(try %{matched} with Match_failure _ -> %{result})"]
;;
