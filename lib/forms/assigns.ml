open Config
open Ty
open Ctx
open Gen_ty
open Env

(* Upstream OCaml has no primitive with the name that [convert] uses for [float]. *)
let of_int ty value =
  if ty = Float then [%string "(float_of_int %{value})"] else convert Int ty value
;;

(* A new value that depends on the old one, so that a lost or repeated assignment
   changes every later value. *)
let next_value ctx env cell gen =
  let old = read_in_operand cell in
  let from_old =
    match cell.cell_ty with
    | Int -> Some (fun () -> [%string "(%{old} * 31) + %{int_in ctx 1 99#Int}"])
    | ty when is_num ty ->
      Some
        (fun () ->
          let step = of_int ty (string_of_int (int_in ctx 1 99)) in
          [%string "%{num_module ty}.add %{old} %{step}"])
    | Bool -> Some (fun () -> [%string "not %{old}"])
    | Str -> Some (fun () -> [%string "%{old} ^ \"%{int_in ctx 1 99#Int}\""])
    | List elem_ty ->
      Some (fun () -> [%string "%{Literal.literal ctx elem_ty} :: %{old}"])
    | Option content_ty ->
      Some
        (fun () ->
          let content = paren (Literal.literal ctx content_ty) in
          [%string "match %{old} with None -> Some %{content} | Some _ -> None"])
    | _ -> None
  in
  let any_value () =
    gen.leaf { env with cells = List.filter (( <> ) cell) env.cells } cell.cell_ty
  in
  match from_old with
  | Some from_old when not (flip ctx) -> from_old ()
  | _ -> any_value ()
;;

let assignable_cells env = List.filter (fun cell -> cell.assignable) env.cells

let assigns_here ?(chance = 0.3) ctx env =
  on "assigns" && assignable_cells env <> [] && !checks_on && flip ~p:chance ctx
;;

let printable cell = first_order cell.cell_ty

(* [value], in code that also makes the values of [cells] visible. Outside functions they
   go to the output. A function can run a different number of times in each version of a
   program, so inside one they change [value] instead, which not every type allows. *)
let show_cells env ty cells value =
  let printed =
    List.map
      (fun cell -> [%string "%{Printer.printer cell.cell_ty} %{read_cell cell}"])
      cells
  in
  let hash = [%string "Hashtbl.hash (%{String.concat \", \" printed})"] in
  if not env.in_fun
  then [%string "track (String.concat \"\" [%{String.concat \"; \" printed}]); %{value}"]
  else (
    match ty with
    | Int -> [%string "%{value} + %{hash}"]
    | ty when is_num ty ->
      [%string "%{num_module ty}.add %{value} %{of_int ty (\"(\" ^ hash ^ \")\")}"]
    | Str -> [%string "%{value} ^ string_of_int (%{hash})"]
    | Bool -> [%string "%{value} <> (%{hash} land 1 = 0)"]
    | _ -> raise Inapplicable)
;;

let can_show_cells env ty = (not env.in_fun) || is_num ty || ty = Str || ty = Bool

let show_a_cell ctx env ty value =
  match List.filter printable env.cells with
  | _ :: _ as cells when can_show_cells env ty ->
    show_cells env ty [ pick ctx cells ] value
  | _ -> value
;;

(* An assignment, then [value]. A read of the cell between them shows whether the
   assignment has run at that point. *)
let assign_then ctx env ty gen value =
  let cell = pick ctx (assignable_cells env) in
  let new_value = next_value ctx env cell gen in
  let value =
    if printable cell && can_show_cells env ty && flip ctx
    then show_cells env ty [ cell ] value
    else value
  in
  [%string "%{assign_cell cell new_value}; %{value}"]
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
          if can_show_cells env ty
          then [%string "(%{show_a_cell ctx env ty code})"]
          else raise Inapplicable)
      ]
;;

(* A condition, guard, loop bound or index that is likely to assign a cell. The other forms
   rarely assign one in these places. *)
let operation_with_assignments ctx env ty gen =
  let operand ?(env = env) ty value =
    maybe_assign_before ~chance:0.8 ctx env ty gen value
  in
  let leaf ?(env = env) ty = gen.leaf env ty in
  (* A read of a cell can add a hash to the operand. As a loop bound or an index, that would
     run almost forever or be out of bounds. [largest] is one less than a power of two. *)
  let small_operand largest =
    let value = string_of_int (int_in ctx 0 largest) in
    let with_assignment = operand Int value in
    if with_assignment = value
    then value
    else [%string "(%{with_assignment} land %{largest#Int})"]
  in
  choose
    ctx
    ([ (fun () ->
         let condition = operand Bool (leaf Bool) in
         let condition =
           if flip ctx
           then (
             let operator = pick ctx [ "&&"; "||" ] in
             [%string "%{condition} %{operator} %{operand Bool (leaf Bool)}"])
           else condition
         in
         let if_true = gen.expr env ty in
         [%string "(if %{condition} then %{if_true} else %{leaf ty})"])
     ; (fun () ->
         let var = fresh ctx "x" in
         let scrutinee = operand Int (leaf Int) in
         let arm_env = bind env var Int in
         let guard = operand ~env:arm_env Bool (leaf ~env:arm_env Bool) in
         let guarded = gen.expr arm_env ty in
         [%string
           "(match %{scrutinee} with 0 -> %{leaf ty} | %{var} when %{guard} -> \
            %{guarded} | %{var} -> %{leaf ~env:arm_env ty})"])
     ; (fun () ->
         let loop_var = fresh ctx "i" in
         let first = small_operand 1 in
         let last = small_operand 3 in
         let body = operand Int (leaf ~env:(bind_varying env loop_var Int) Int) in
         [%string
           "(for %{loop_var} = %{first} to %{last} do ignore (%{body} : int) done; \
            %{gen.expr env ty})"])
     ; (fun () ->
         let count = fresh ctx "k" in
         let limit = small_operand 3 in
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

let cell_type ctx ~let_mutable =
  choose
    ctx
    [ (fun () -> Int)
    ; (fun () ->
        let unboxed = let_mutable && flip ctx in
        decode ctx { first_order_types with unboxed })
    ]
;;

(* Declares cells, runs an operation whose operands assign them, and shows their final
   values. *)
let declare ctx env ty gen =
  let declare_one _ =
    let let_mutable = !ox_mode && on "mutables" && flip ctx in
    let cell_ty = cell_type ctx ~let_mutable in
    let init = gen.leaf env cell_ty in
    let cell = new_cell ctx cell_ty ~let_mutable in
    cell, declare_cell cell init
  in
  let cells, declarations = List.split (repeat ctx 1 3 declare_one) in
  let env = { env with cells = cells @ env.cells } in
  let operation_in env =
    if flip ctx then operation_with_assignments ctx env ty gen else gen.expr env ty
  in
  let operation =
    if on "exits" && flip ctx
    then
      with_rollback ctx env (fun restore ->
        let body = operation_in { env with in_try = true } in
        let body =
          if flip ctx
          then [%string "let _ : %{ty#Ty} = %{body} in %{Literal.raise_at ctx ty}"]
          else body
        in
        let handler = show_cells env ty cells (gen.leaf env ty) in
        [%string "(try %{body} with Exit -> %{restore}%{handler})"])
    else operation_in env
  in
  let held = fresh ctx "held" in
  [%string
    "(%{String.concat \"\" declarations}let %{held} : %{ty#Ty} = %{operation} in \
     %{show_cells env ty cells held})"]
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
    ; primitive "Failure _" Str (fun operand -> [%string "int_of_string %{operand}"])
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
          [%string "String.length (String.sub %{expr Str} %{start} %{length})"])
    ]
;;

let catch_raising_operation ctx env ty gen =
  let { operation; caught } = raising_operation ctx env gen in
  let value = fresh ctx "x" in
  let body = gen.leaf (bind env value Int) ty in
  let handler = show_a_cell ctx env ty (gen.leaf env ty) in
  [%string
    "(try let %{value} : int = %{operation} in %{body} with %{caught} -> %{handler})"]
;;

(* Raises an exception after its arguments have assigned cells. *)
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
      [%string "%{String.concat \"\" bound}raise (%{exn} (%{String.concat \", \" args}))"]
  in
  let handler =
    show_a_cell ctx env ty (gen.leaf (bind_all env (Bindings.types payload)) ty)
  in
  [%string
    "(let exception %{exn} of %{payload_types} in try %{raised} with %{exn} (%{vars}) -> \
     %{handler})"]
;;

let forms ctx env ty gen =
  if not (on "assigns" && !checks_on)
  then []
  else (
    let declares = gate (can_show_cells env ty) [ (fun () -> declare ctx env ty gen) ] in
    (* The program often drops the result of a function, and then a wrong cell in it does
       not show. *)
    (if env.in_fun then declares else declares @ declares @ declares)
    @ gate
        (assignable_cells env <> [])
        [ (fun () -> catch_raising_operation ctx env ty gen) ]
    @ gate
        (on "exns" && assignable_cells env <> [] && not (restricted ty))
        [ (fun () -> raise_with_payload ctx env ty gen) ])
;;
