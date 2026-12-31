(* Conditions for programs without dead code. While the body of a function is generated, its
   calls are known, so a condition on a parameter comes with a call for each branch. *)
open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env

type t =
  { condition : string
  ; if_true : env
  ; if_false : env
  }

(* A condition on one variable, and whether a value of the variable satisfies it. *)
type test =
  { test : string
  ; holds : concrete_value -> bool
  }

let max_calls = 80

let same_value first second =
  match first.number, second.number with
  | Some first, Some second -> first = second
  | _ -> compare (first.draws, first.constants) (second.draws, second.constants) = 0
;;

let concrete_int value =
  { code = paren (string_of_int value); number = Some value; draws = []; constants = [] }
;;

let concrete_bool value =
  { code = string_of_bool value
  ; number = Some (Bool.to_int value)
  ; draws = []
  ; constants = []
  }
;;

let number_of_literal ty literal =
  match ty with
  | Int -> int_of_literal literal
  | Bool -> Some (Bool.to_int (bool_of_string literal))
  | _ -> None
;;

let draw_concrete ctx ty =
  let code, draws = Draw.with_draws (fun () -> literal ctx ty) in
  { code; number = number_of_literal ty code; draws; constants = [] }
;;

let int_test ctx read =
  let on_number condition holds =
    { test = condition
    ; holds = (fun value -> Option.fold value.number ~none:false ~some:holds)
    }
  in
  choose
    ctx
    [ (fun () ->
        on_number [%string "(%{read} land 1 = 0)"] (fun value -> value land 1 = 0))
    ; (fun () ->
        let low_bits = int_in ctx 0 3 in
        on_number [%string "(%{read} land 3 = %{low_bits#Int})"] (fun value ->
          value land 3 = low_bits))
    ; (fun () ->
        let limit = int_in ctx 0 7 in
        on_number [%string "(%{read} > %{limit#Int})"] (fun value -> value > limit))
    ]
;;

let equality ty read value =
  { test = [%string "(%{equals ty read value.code})"]; holds = same_value value }
;;

let draw_test ctx ty read value =
  match ty with
  | Bool -> { test = read; holds = same_value (concrete_bool true) }
  | Int when flip ctx -> int_test ctx read
  | _ -> equality ty read value
;;

let argument calls arguments param =
  match List.assoc_opt param arguments with
  | Some value -> value
  | None -> (List.find (fun { called_name; _ } -> called_name = param) calls.params).first
;;

let same_call calls first second =
  List.for_all
    (fun { called_name; _ } ->
       same_value (argument calls first called_name) (argument calls second called_name))
    calls.params
;;

(* The first call has no changed arguments. *)
let all_calls calls = [] :: List.rev calls.later

let add_call calls arguments =
  if not (List.exists (same_call calls arguments) (all_calls calls))
  then calls.later <- arguments :: calls.later
;;

let contains arguments (param, value) =
  match List.assoc_opt param arguments with
  | Some other -> same_value value other
  | None -> false
;;

let is_reserved calls param value =
  List.exists
    (fun (other, reserved) -> other = param && same_value reserved value)
    calls.reserved
;;

let satisfies_conditions path param value =
  List.for_all (fun (other, holds) -> other <> param || holds value) path.conditions
;;

let reaches path arguments =
  List.for_all
    (fun (param, holds) -> holds (argument path.calls arguments param))
    path.conditions
;;

let used_values calls param =
  List.map (fun arguments -> argument calls arguments param) (all_calls calls)
;;

(* The calls in [reaching] with another argument for one parameter, which are added. *)
let add_changed_calls { calls; reaching; _ } param value =
  let change arguments = (param, value) :: List.remove_assoc param arguments in
  let changed = List.map change reaching in
  List.iter (add_call calls) changed;
  changed
;;

let has_room { calls; reaching; _ } =
  List.length calls.later + List.length reaching <= max_calls
;;

(* New calls that differ from the ones that reach this point only in the argument for
   [param]. *)
let changed_calls ctx path { called_name = name; called_ty = ty; _ } ~accepts =
  let calls = path.calls in
  let accepts value =
    accepts value
    && satisfies_conditions path name value
    && not (is_reserved calls name value)
  in
  if not (has_room path)
  then None
  else (
    let candidates =
      match ty with
      | Int -> List.init 9 concrete_int
      | Bool -> [ concrete_bool false; concrete_bool true ]
      | _ -> []
    in
    let value =
      match List.filter accepts (candidates @ used_values calls name) with
      | _ :: _ as accepted -> Some (pick ctx accepted)
      | [] -> List.init 2 (fun _ -> draw_concrete ctx ty) |> List.find_opt accepts
    in
    Option.map (add_changed_calls path name) value)
;;

(* A call that is already there and reaches this point with an argument for [param] that
   [accepts] allows. *)
let existing_call path { called_name = name; _ } ~accepts =
  let { calls; reaching; fixed; _ } = path in
  match reaching, fixed with
  | [ arguments ], [] ->
    let leaves_early other =
      List.exists
        (fun reserved -> contains other reserved && not (contains arguments reserved))
        calls.reserved
    in
    List.find_opt
      (fun other ->
         accepts (argument calls other name)
         && reaches path other
         && not (leaves_early other))
      (all_calls calls)
  | _ -> None
;;

(* Whether code here can have two branches that both run. Code outside a function runs only
   once. *)
let possible env = Option.fold env.path ~none:false ~some:has_room

let with_path env path reaching condition =
  { env with
    path = Some { path with reaching; conditions = condition :: path.conditions }
  }
;;

(* [env] for code that only the calls of [branch] reach. *)
let only_in branch env =
  let varying (name, var) =
    name, Option.value (List.assoc_opt name branch.varying) ~default:var
  in
  { env with path = branch.path; varying = List.map varying env.varying }
;;

let mark_decides ctx name =
  Hashtbl.replace ctx.used name ();
  Hashtbl.replace ctx.decides name ()
;;

let on_param ctx env path param =
  let other_calls ~accepts =
    match existing_call path param ~accepts with
    | Some arguments -> Some [ arguments ]
    | None -> changed_calls ctx path param ~accepts
  in
  let value = argument path.calls (List.hd path.reaching) param.called_name in
  let { test = condition; holds } =
    draw_test ctx param.called_ty param.called_name value
  in
  let expected = holds value in
  Option.map
    (fun changed ->
       mark_decides ctx param.called_name;
       let same =
         with_path
           env
           path
           path.reaching
           (param.called_name, fun value -> holds value = expected)
       in
       let other =
         with_path
           env
           path
           changed
           (param.called_name, fun value -> holds value <> expected)
       in
       if expected
       then { condition; if_true = same; if_false = other }
       else { condition; if_true = other; if_false = same })
    (other_calls ~accepts:(fun value -> holds value <> expected))
;;

(* A variable that takes several known values while the code around it runs once, such as
   the counter of a loop. *)
let on_local ctx env (name, varying_var) =
  let ty = List.assoc name env.vars in
  let { test = condition; holds } = draw_test ctx ty name (List.hd varying_var.seen) in
  let with_seen seen =
    { env with
      varying = (name, { varying_var with seen }) :: List.remove_assoc name env.varying
    }
  in
  match List.partition holds varying_var.seen with
  | [], _ | _, [] -> None
  | satisfying, others ->
    mark_decides ctx name;
    Some { condition; if_true = with_seen satisfying; if_false = with_seen others }
;;

let new_param ?first path ty = path.calls.new_param ?first ty

let on_new_param ctx env path =
  let ty =
    (* The last parameters are integers, because many conditions can use the same
       integer. *)
    if List.length path.calls.params > 6
    then Int
    else draw_ty ctx ~candidates:[ Int; Int; Bool ] ~p:0.8 (Any first_order_types)
  in
  Option.bind (new_param path ty) (on_param ctx env path)
;;

let known ctx env =
  let locals =
    List.filter
      (fun (name, { seen; _ }) ->
         List.compare_length_with seen 1 > 0
         && Option.fold (List.assoc_opt name env.vars) ~none:false ~some:first_order)
      env.varying
  in
  let params, adds_param =
    match env.path with
    | None -> [], []
    | Some path ->
      ( List.filter
          (fun { called_name; _ } -> not (List.mem called_name path.fixed))
          path.calls.params
        |> List.map (fun param () -> on_param ctx env path param)
      , [ (fun () -> on_new_param ctx env path) ] )
  in
  let existing = List.map (fun local () -> on_local ctx env local) locals @ params in
  let start =
    if List.compare_length_with existing 1 > 0
    then int_in ctx 0 (List.length existing - 1)
    else 0
  in
  let before = List.filteri (fun index _ -> index < start) existing in
  let from_start = List.filteri (fun index _ -> index >= start) existing in
  let existing = from_start @ before in
  let adds_first = existing <> [] && adds_param <> [] && flip ~p:0.35 ctx in
  List.find_map
    (fun branch -> branch ())
    (if adds_first then adds_param @ existing else existing @ adds_param)
;;

let can_compare_unknown env =
  match env.path with
  | Some path ->
    List.length path.reaching <= 2 && has_room path && path.calls.can_add_param Bool
  | None -> false
;;

(* A condition whose value is not known. It is compared with a new boolean parameter, so one
   of two calls that differ only in this parameter takes each branch. *)
let on_unknown ctx env unknown =
  match env.path with
  | Some path when can_compare_unknown env ->
    let value = unknown () in
    Option.bind (new_param path Bool) (fun param ->
      let accepts value = not (same_value value param.first) in
      Option.map
        (fun changed ->
           mark_decides ctx param.called_name;
           let path =
             { path with
               reaching = path.reaching @ changed
             ; fixed = param.called_name :: path.fixed
             }
           in
           let env = { env with path = Some path } in
           { condition = [%string "(%{value} <> %{param.called_name})"]
           ; if_true = env
           ; if_false = env
           })
        (changed_calls ctx path param ~accepts))
  | _ -> None
;;

(* A condition where some calls take each branch, if the generator can find such calls. *)
let find ctx env ~unknown =
  let compared = if flip ~p:0.3 ctx then on_unknown ctx env unknown else None in
  match compared with
  | Some _ -> compared
  | None -> List.find_map (fun () -> known ctx env) [ (); (); () ]
;;

(* A condition for code with two branches. In a program without dead code, both branches
   run. If the generator cannot find calls for them, another form has to take the place of
   this one. *)
let draw_with ctx env ~unknown =
  if without_dead_code ()
  then (
    match find ctx env ~unknown with
    | Some branches -> branches
    | None -> raise Inapplicable)
  else { condition = unknown (); if_true = env; if_false = env }
;;

(* Like [draw_with], for a condition that is already generated. In a function without room for
   another parameter it stays as it is. *)
let on_value ctx env condition =
  if without_dead_code () && env.path = None then raise Inapplicable;
  let compared =
    if without_dead_code () then on_unknown ctx env (Fun.const condition) else None
  in
  Option.value compared ~default:{ condition; if_true = env; if_false = env }
;;

let draw ctx env gen = draw_with ctx env ~unknown:(fun () -> gen.expr env Bool)

(* A condition that is true in calls that nothing else needs, so that code under it can
   raise or skip the rest of the body. *)
let in_separate_call ctx env =
  Option.bind env.path (fun path ->
    let { calls; reaching; fixed; _ } = path in
    let unused_value param =
      let used = used_values calls param.called_name in
      List.init 40 concrete_int
      |> List.find_opt (fun value ->
        satisfies_conditions path param.called_name value
        && (not (is_reserved calls param.called_name value))
        && not (List.exists (same_value value) used))
      |> Option.map (fun value -> param, value)
    in
    let existing =
      if not (possible env)
      then None
      else
        List.filter
          (fun { called_name; called_ty; _ } ->
             called_ty = Int && not (List.mem called_name fixed))
          calls.params
        |> List.find_map unused_value
    in
    let chosen =
      match existing with
      | Some _ -> existing
      | None -> Option.bind (new_param path Int) unused_value
    in
    Option.map
      (fun (param, value) ->
         let name = param.called_name in
         mark_decides ctx name;
         calls.reserved <- (name, value) :: calls.reserved;
         let changed = add_changed_calls path name value in
         { condition = (equality Int name value).test
         ; if_true = with_path env path changed (name, same_value value)
         ; if_false =
             with_path env path reaching (name, fun other -> not (same_value value other))
         })
      chosen)
;;

type choice =
  { selected : string
  ; envs : env list
  }

(* Code that gives each of [values] in some call, and for each value the environment of code
   that runs only with this value. *)
let rec one_expression_of ctx env gen = function
  | [] -> invalid_arg "one_expression_of"
  | [ value ] -> { selected = value env; envs = [ env ] }
  | value :: others ->
    let { condition; if_true; if_false } = draw ctx env gen in
    let value = value if_true in
    let others = one_expression_of ctx if_false gen others in
    { selected = [%string "(if %{condition} then %{value} else %{others.selected})"]
    ; envs = if_true :: others.envs
    }
;;

(* The same for values that can also be the arguments for a new parameter. Each group of
   values has one environment. Without a new parameter, only the first of a group is used. *)
let one_of ctx env gen ty groups =
  let nested_conditions () =
    let first_of group _ = (List.hd group : concrete_value).code in
    one_expression_of ctx env gen (List.map first_of groups)
  in
  let as_param path first =
    if first_order ty && (not (restricted ty)) && flip ~p:0.8 ctx
    then
      Option.map
        (fun { called_name; _ } ->
           mark_decides ctx called_name;
           let reached_with group =
             let changed = List.map (add_changed_calls path called_name) group in
             let in_group value = List.exists (same_value value) group in
             with_path env path (List.hd changed) (called_name, in_group)
           in
           { selected = called_name; envs = List.map reached_with groups })
        (new_param ~first path ty)
    else None
  in
  match env.path, groups with
  | Some path, (first :: _) :: _ :: _ ->
    (match as_param path first with
     | Some choice -> choice
     | None -> nested_conditions ())
  | _ -> nested_conditions ()
;;
