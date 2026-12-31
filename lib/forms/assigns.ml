open Config
open Ty
open Ctx
open Gen_ty
open Env

(* A new value that depends on the old one, so that a lost or repeated assignment
   changes every later value. *)
let next_value ctx env mutable_var gen =
  let any_value () =
    gen.leaf
      { env with mutable_vars = List.filter (( <> ) mutable_var) env.mutable_vars }
      mutable_var.mutable_var_ty
  in
  if Mutate_val.possible ctx mutable_var.mutable_var_ty && not (flip ctx)
  then
    Mutate_val.value
      ctx
      ~step:(Mutate_val.constant_step ctx)
      ~fresh_value:(fun ty -> paren (Literal.literal ctx ty))
      mutable_var.mutable_var_ty
      (read_in_operand mutable_var)
  else any_value ()
;;

let assignable_mutable_vars env =
  List.filter (fun mutable_var -> mutable_var.assignable) env.mutable_vars
;;

let assigns_here ?(chance = 0.3) ctx env =
  on "assigns" && assignable_mutable_vars env <> [] && !checks_on && flip ~p:chance ctx
;;

let printable mutable_var = first_order mutable_var.mutable_var_ty
let can_add_dependency ty = is_num ty || ty = String || ty = Bool

let add_dependency ty value hash =
  match ty with
  | Int -> [%string "%{value} + %{hash}"]
  | ty when is_num ty ->
    [%string
      "%{num_module ty}.add %{value} %{Mutate_val.of_int ty (\"(\" ^ hash ^ \")\")}"]
  | String -> [%string "%{value} ^ string_of_int (%{hash})"]
  | Bool -> [%string "%{value} <> (%{hash} land 1 = 0)"]
  | _ -> raise Inapplicable
;;

(* [value], in code that also shows [printed]. Either [track] sends it to the output, or it
   changes [value], which not every type allows. *)
let show ~tracked ty printed value =
  if tracked
  then [%string "track (String.concat \"\" [%{String.concat \"; \" printed}]); %{value}"]
  else add_dependency ty value [%string "Hashtbl.hash (%{String.concat \", \" printed})"]
;;

(* A function can run a different number of times in each version of a program, so inside
   one the values of mutable variables are not tracked. *)
let show_mutable_vars env ty mutable_vars value =
  let printed =
    List.map
      (fun mutable_var ->
         [%string
           "%{Printer.printer mutable_var.mutable_var_ty} %{read_mutable_var mutable_var}"])
      mutable_vars
  in
  show ~tracked:(not env.in_fun) ty printed value
;;

let can_show_mutable_vars env ty = (not env.in_fun) || can_add_dependency ty

let show_a_mutable_var ctx env ty value =
  match List.filter printable env.mutable_vars with
  | _ :: _ as mutable_vars when can_show_mutable_vars env ty ->
    show_mutable_vars env ty [ pick ctx mutable_vars ] value
  | _ -> value
;;

(* An assignment, then [value]. A read of the mutable variable between them shows whether
   the assignment has run at that point. *)
let assign_then ctx env ty gen value =
  let mutable_var = pick ctx (assignable_mutable_vars env) in
  let new_value = next_value ctx env mutable_var gen in
  let value =
    if printable mutable_var && can_show_mutable_vars env ty && flip ctx
    then show_mutable_vars env ty [ mutable_var ] value
    else value
  in
  [%string "%{assign_mutable_var mutable_var new_value}; %{value}"]
;;

let maybe_assign_before ?(chance = 0.5) ctx env ty gen code =
  if assigns_here ~chance ctx env
  then [%string "(%{assign_then ctx env ty gen code})"]
  else code
;;

(* An operand, sometimes with an assignment before or after it, or a read that shows
   whether earlier assignments have run. *)
let in_operand ctx env ty gen code =
  if not (assigns_here ctx env)
  then code
  else
    choose
      ctx
      [ (fun () -> [%string "(%{assign_then ctx env ty gen code})"])
      ; (fun () ->
          let value = fresh ctx "a" in
          [%string
            "(let %{value} : %{ty#Ty} = %{code} in %{assign_then ctx env ty gen value})"])
      ; (fun () ->
          if can_show_mutable_vars env ty
          then [%string "(%{show_a_mutable_var ctx env ty code})"]
          else raise Inapplicable)
      ]
;;

(* A condition, guard, loop bound or index that is likely to assign a mutable variable.
   The other forms rarely assign one in these places. *)
let operation_with_assignments ctx env ty gen =
  let operand ?(env = env) ty value =
    maybe_assign_before ~chance:0.8 ctx env ty gen value
  in
  let leaf ?(env = env) ty = gen.leaf env ty in
  (* A read of a mutable variable can add a hash to the operand. As a loop bound or an
     index, that would run almost forever or be out of bounds. [largest] is one less than
     a power of two. *)
  let small_operand largest =
    let value = string_of_int (int_in ctx 0 largest) in
    let with_assignment = operand Int value in
    if with_assignment = value
    then value
    else [%string "(%{with_assignment} land %{largest#Int})"]
  in
  let at_least_one bound =
    if without_dead_code () then [%string "(%{bound} lor 1)"] else bound
  in
  choose
    ctx
    ([ (fun () ->
         let condition = operand Bool (leaf Bool) in
         let condition =
           if flip ctx
           then (
             let operator = pick ctx [ "&&"; "||" ] in
             [%string "(%{condition} %{operator} %{operand Bool (leaf Bool)})"])
           else condition
         in
         let { Branches.condition; if_true; if_false } =
           Branches.on_value ctx env condition
         in
         let result = gen.expr if_true ty in
         [%string "(if %{condition} then %{result} else %{leaf ~env:if_false ty})"])
     ; (fun () ->
         let var = fresh ctx "x" in
         let scrutinee, zero_env, other_env =
           if without_dead_code ()
           then (
             let { Branches.condition; if_true; if_false } = Branches.draw ctx env gen in
             let other = [%string "(%{leaf Int} lor 1)"] in
             let scrutinee = [%string "(if %{condition} then 0 else %{other})"] in
             operand Int scrutinee, if_true, if_false)
           else operand Int (leaf Int), env, env
         in
         let arm_env = bind other_env var Int in
         let guard = operand ~env:arm_env Bool (leaf ~env:arm_env Bool) in
         let { Branches.condition = guard; if_true; if_false } =
           Branches.on_value ctx arm_env guard
         in
         let guarded = gen.expr if_true ty in
         [%string
           "(match %{scrutinee} with 0 -> %{leaf ~env:zero_env ty} | %{var} when \
            %{guard} -> %{guarded} | %{var} -> %{leaf ~env:if_false ty})"])
     ; (fun () ->
         let loop_var = fresh ctx "i" in
         let first = small_operand 1 in
         let last = at_least_one (small_operand 3) in
         let body = operand Int (leaf ~env:(bind_varying env loop_var Int) Int) in
         [%string
           "(for %{loop_var} = %{first} to %{last} do ignore (%{body} : int) done; \
            %{gen.expr env ty})"])
     ; (fun () ->
         let count = fresh ctx "k" in
         let limit = at_least_one (small_operand 3) in
         let body = operand Int (leaf Int) in
         [%string
           "(let %{count} = ref 0 in while !%{count} < %{limit} do incr %{count}; ignore \
            (%{body} : int) done; %{gen.expr env ty})"])
     ]
     @ gate
         (not (restricted ty))
         [ (fun () ->
             let array = fresh ctx "a" in
             let index () = small_operand 1 in
             let first = gen.expr env ty in
             let second = leaf ty in
             let stored =
               if flip ctx
               then (
                 let index = index () in
                 [%string "%{array}.(%{index}) <- %{operand ty (leaf ty)}; "])
               else ""
             in
             [%string
               "(let %{array} : %{ty#Ty} array = [| %{first}; %{second} |] in \
                %{stored}%{array}.(%{index ()}))"])
         ])
;;

let mutable_var_type ctx ~let_mutable =
  choose
    ctx
    [ (fun () -> Int)
    ; (fun () ->
        let unboxed = let_mutable && flip ctx in
        decode ctx { first_order_types with unboxed })
    ]
;;

type declared_mutable_var =
  { mutable_var : mutable_var
  ; declaration : string
  }

let draw_mutable_var ctx env gen =
  let let_mutable = !ox_mode && on "mutables" && flip ctx in
  let mutable_var_ty = mutable_var_type ctx ~let_mutable in
  let mutable_var_ty =
    if Mutate_val.possible ctx mutable_var_ty then mutable_var_ty else Int
  in
  let init = gen.leaf env mutable_var_ty in
  let mutable_var = new_mutable_var ctx mutable_var_ty ~let_mutable in
  { mutable_var; declaration = declare_mutable_var mutable_var init }
;;

(* Declares mutable variables, runs an operation whose operands assign them, and shows
   their final values. *)
let declare ctx env ty gen =
  let declared = repeat ctx 1 3 (fun _ -> draw_mutable_var ctx env gen) in
  let mutable_vars = List.map (fun { mutable_var; _ } -> mutable_var) declared in
  let declarations = List.map (fun { declaration; _ } -> declaration) declared in
  let env = { env with mutable_vars = mutable_vars @ env.mutable_vars } in
  let operation_in env =
    if flip ctx then operation_with_assignments ctx env ty gen else gen.expr env ty
  in
  let operation =
    if on "exits" && flip ctx
    then
      with_rollback ctx env (fun restore ->
        let raises = flip ctx in
        let body_in env = operation_in { env with in_try = true } in
        let body =
          if raises
          then [%string "let _ : %{ty#Ty} = %{body_in env} in %{Literal.raise_at ctx ty}"]
          else (Exits.body ctx env ty body_in).body
        in
        let handler = show_mutable_vars env ty mutable_vars (gen.leaf env ty) in
        [%string "(try %{body} with Exit -> %{restore}%{handler})"])
    else operation_in env
  in
  let held = fresh ctx "held" in
  [%string
    "(%{String.concat \"\" declarations}let %{held} : %{ty#Ty} = %{operation} in \
     %{show_mutable_vars env ty mutable_vars held})"]
;;

type raising =
  { operation : string
  ; caught : string
  }

(* Operations that raise from a primitive or a library function. Those that the -unsafe
   flag changes are left out. *)
let raising_operation ctx env gen =
  let expr ty = maybe_assign_before ctx env ty gen (gen.expr env ty) in
  let raises caught operation = { operation; caught } in
  let primitive caught var_ty apply () =
    let var = fresh ctx "x" in
    let bind_operand, operand =
      Bindings.raising_operand ctx { var; var_ty; value = expr var_ty }
    in
    raises caught [%string "%{bind_operand}%{apply operand}"]
  in
  let divides = primitive "Division_by_zero" in
  choose
    ctx
    [ divides Int (fun operand -> [%string "%{operand} / 0"])
    ; divides Int (fun operand -> [%string "%{operand} mod 0"])
    ; divides Int64 (fun operand -> [%string "Int64.to_int (Int64.div %{operand} 0L)"])
    ; primitive "Failure _" String (fun operand -> [%string "int_of_string %{operand}"])
    ; (fun () -> raises "Invalid_argument _" [%string "Char.code (Char.chr %{expr Int})"])
    ; (fun () -> raises "Failure _" [%string "List.hd %{expr (List Int)}"])
    ; (fun () ->
        let index = expr Int in
        raises
          "(Failure _ | Invalid_argument _)"
          [%string "List.nth %{expr (List Int)} %{index}"])
    ; (fun () -> raises "Invalid_argument _" [%string "Option.get %{expr (Option Int)}"])
    ; (fun () ->
        let start = expr Int in
        let length = expr Int in
        raises
          "Invalid_argument _"
          [%string "String.length (String.sub %{expr String} %{start} %{length})"])
    ]
;;

let catch_raising_operation ctx env ty gen =
  let { operation; caught } = raising_operation ctx env gen in
  let value = fresh ctx "x" in
  let body = gen.leaf (bind env value Int) ty in
  let handler = show_a_mutable_var ctx env ty (gen.leaf env ty) in
  [%string
    "(try let %{value} : int = %{operation} in %{body} with %{caught} -> %{handler})"]
;;

(* Raises an exception after its arguments have assigned mutable variables. *)
let raise_with_payload ctx env ty gen =
  let exn = fresh ctx "X" in
  let count = int_in ctx 1 3 in
  let payload = Bindings.bindings ctx gen env count first_order_types (Fun.const "x") in
  let joined separator part = String.concat separator (List.map part payload) in
  let payload_types = joined " * " (fun binding -> show_ty binding.var_ty) in
  let vars = joined ", " (fun binding -> binding.var) in
  let bound, args = List.split (List.map (Bindings.raising_operand ctx) payload) in
  let raised =
    maybe_assign_before
      ctx
      env
      ty
      gen
      [%string
        "(%{String.concat \"\" bound}raise (%{exn} (%{String.concat \", \" args})))"]
  in
  let handler =
    show_a_mutable_var ctx env ty (gen.leaf (bind_all env (Bindings.types payload)) ty)
  in
  [%string
    "(let exception %{exn} of %{payload_types} in try %{raised} with %{exn} (%{vars}) -> \
     %{handler})"]
;;

let forms ctx env ty gen =
  if not (on "assigns" && !checks_on)
  then []
  else (
    let declares =
      gate
        (can_show_mutable_vars env ty)
        [ form "mutable_variable" (fun () -> declare ctx env ty gen) ]
    in
    (* The program often drops the result of a function, and then a wrong mutable variable
       in it does not show. *)
    (if env.in_fun then declares else declares @ declares @ declares)
    @ gate
        (assignable_mutable_vars env <> [])
        [ form "catch_raising_operation" (fun () ->
            catch_raising_operation ctx env ty gen)
        ]
    @ gate
        (on "exceptions" && assignable_mutable_vars env <> [] && not (restricted ty))
        [ form "raise_with_payload" (fun () -> raise_with_payload ctx env ty gen) ])
;;
