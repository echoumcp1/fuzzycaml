open Config
open Ty
open Ctx
open Gen_ty
open Env

(* A value that is defined before a loop, a branch, a call, a handler or an effect, and
   used after it. *)
type survivor =
  { name : string
  ; survivor_ty : ty
  }

let tracked env = on "observe" && env.observable
let can_show env ty = !checks_on && (Assigns.can_mix ty || tracked env)

(* [value], in code that makes the values of [survivors] and [cell] visible. *)
let show_all env ty survivors cell value =
  let shown =
    List.map
      (fun { name; survivor_ty } ->
         [%string "%{Printer.short_printer survivor_ty} %{name}"])
      survivors
    @ [ [%string "%{Printer.short_printer cell.cell_ty} %{read_cell cell}"] ]
  in
  Assigns.show ~tracked:(tracked env) ty shown value
;;

let survivor_type ctx =
  draw_ty
    ctx
    ~candidates:[ Int; Float; Str ]
    ~p:0.6
    (Any { first_order_types with unboxed = true })
;;

(* Without the call, the compiler would copy a constant to its uses, and nothing would
   survive. *)
let survivor_value ctx env ty gen =
  if flip ctx
  then gen.expr env ty
  else (
    let value = gen.leaf env ty in
    if restricted ty then value else [%string "(Sys.opaque_identity %{value})"])
;;

type definition =
  { survivor : survivor
  ; value : string
  }

(* One survivor, or two that are taken out of a pair, with their code. *)
let define ctx env gen =
  let definition () =
    let survivor_ty = survivor_type ctx in
    let survivor = { name = fresh ctx "x"; survivor_ty } in
    { survivor; value = survivor_value ctx env survivor_ty gen }
  in
  let first = definition () in
  let second =
    span ctx (fun () -> if flip ~p:0.3 ctx then Some (definition ()) else None)
  in
  let let_first name =
    [%string "let %{name} : %{first.survivor.survivor_ty#Ty} = %{first.value} in "]
  in
  match second with
  | None -> [ first.survivor ], let_first first.survivor.name
  | Some second ->
    let survivors = [ first.survivor; second.survivor ] in
    let names = List.map (fun { name; _ } -> name) survivors in
    let unboxed =
      List.exists (fun { survivor_ty; _ } -> restricted survivor_ty) survivors
    in
    (* Compilers evaluate the parts of a pair in different orders, so one is bound first. *)
    let part = fresh ctx "s" in
    let parts =
      [ part; [%string "(%{second.value} : %{second.survivor.survivor_ty#Ty})"] ]
    in
    let pattern, pair =
      if unboxed
      then utuple names, utuple parts
      else (
        let tuple values = "(" ^ String.concat ", " values ^ ")" in
        tuple names, "Sys.opaque_identity " ^ tuple parts)
    in
    survivors, [%string "%{let_first part}let %{pattern} = %{pair} in "]
;;

(* A new value for the cell, computed from [old]. The code around it does not read the cell
   itself: in nested loops, [s := !s ^ !s] would fill the memory. *)
let changed ctx env cell gen old =
  let env = { env with cells = List.filter (( <> ) cell) env.cells } in
  let step () =
    if flip ctx
    then [%string "((%{gen.expr env Int} land 63) lor 1)"]
    else Changes.constant_step ctx ()
  in
  let fresh_value ty =
    if flip ctx then gen.expr env ty else paren (Literal.literal ctx ty)
  in
  Changes.value ctx ~step ~fresh_value cell.cell_ty old
;;

let next_value ctx env cell gen = changed ctx env cell gen (read_cell cell)

let loop_crossing ctx env cell gen =
  let loop_var = fresh ctx "i" in
  let last = int_in ctx 0 3 in
  let step = next_value ctx (bind_varying env loop_var Int) cell gen in
  [%string "for %{loop_var} = 0 to %{last#Int} do %{assign_cell cell step} done; "]
;;

(* Code that raises, with the last value that it computes before the exception. *)
type failing_operation =
  { apply : string -> string
  ; operand : string
  ; caught : string
  }

(* The array is not read with [a.(i)], because -unsafe removes the check of that syntax. *)
let draw_failing_operation ctx =
  let ignored fn operand caught () =
    { apply = (fun operand -> [%string "ignore (%{fn} %{operand})"]); operand; caught }
  in
  let divides operator () =
    { apply = (fun operand -> [%string "ignore (%{operand} %{operator} 0)"])
    ; operand = string_of_int (int_in ctx 0 99)
    ; caught = "Division_by_zero"
    }
  in
  choose
    ctx
    ([ divides "/"
     ; divides "mod"
     ; ignored "Array.get [| 1; 2 |]" "2" "Invalid_argument _"
     ; ignored {|String.get "ab"|} "(-1)" "Invalid_argument _"
     ; ignored "List.hd" "[]" "Failure _"
     ; ignored "(Sys.opaque_identity int_of_string)" {|"x"|} "Failure _"
     ]
     @ gate
         (on "exits")
         (let raises () =
            { apply = (fun operand -> "raise " ^ operand)
            ; operand = "Exit"
            ; caught = "Exit"
            }
          in
          [ raises; raises; raises ]))
;;

let handler_crossing ctx env cell gen =
  let { apply; operand; caught } = draw_failing_operation ctx in
  let body_env = { env with in_try = env.in_try || caught = "Exit" } in
  let assignment = assign_cell cell (next_value ctx body_env cell gen) in
  let in_operand = flip ctx && assigns_in_raising_operands in
  let body =
    if in_operand
    then apply [%string "(%{assignment}; %{operand})"]
    else if flip ctx
    then [%string "%{assignment}; if %{gen.leaf env Bool} then %{apply operand}"]
    else [%string "%{assignment}; %{apply operand}"]
  in
  (* Most handlers leave the cell as it is, so that the output shows the assignment before
     the exception. *)
  let handler =
    if flip ~p:0.3 ctx then assign_cell cell (next_value ctx env cell gen) else "()"
  in
  with_rollback ctx env (fun restore ->
    [%string "(try %{body} with %{caught} -> %{restore}%{handler})"])
  ^ "; "
;;

let join_crossing ctx env cell gen =
  let condition = gen.leaf env Bool in
  let if_true = assign_cell cell (next_value ctx env cell gen) in
  let if_false =
    if flip ctx
    then [%string " else %{assign_cell cell (next_value ctx env cell gen)}"]
    else ""
  in
  [%string "(if %{condition} then %{if_true}%{if_false}); "]
;;

let call_crossing ctx env cell gen =
  let param = fresh ctx "x" in
  let result = changed ctx (closure env) cell gen param in
  let call =
    [%string
      "(Sys.opaque_identity (fun (%{param} : %{cell.cell_ty#Ty}) : %{cell.cell_ty#Ty} -> \
       %{result})) %{read_cell cell}"]
  in
  assign_cell cell call ^ "; "
;;

let crossing ctx env cell gen =
  let assigning crossing () = env, crossing ctx env cell gen in
  choose
    ctx
    ([ assigning join_crossing; assigning loop_crossing ]
     @ (if restricted cell.cell_ty then [] else [ assigning call_crossing ])
     @ [ assigning handler_crossing; assigning handler_crossing ]
     @ gate
         (env.handled_effects <> [])
         (let perform () =
            perform ctx env (pick ctx env.handled_effects) ~argument:(gen.leaf env)
          in
          [ perform; perform; perform; perform ]))
;;

(* Values defined before one or more crossings and used after all of them. *)
let across ctx env ty gen =
  if not (can_show env ty) then raise Inapplicable;
  let env = ref env in
  let survivors, definitions =
    List.split
      (repeat ~p:0.5 ctx 1 2 (fun _ ->
         let survivors, code = define ctx !env gen in
         env
         := bind_all
              !env
              (List.map (fun { name; survivor_ty } -> name, survivor_ty) survivors);
         survivors, code))
  in
  let survivors = List.concat survivors in
  let { Assigns.cell; declaration } = Assigns.draw_cell ctx !env gen in
  env := { !env with cells = cell :: !env.cells };
  let crossings =
    repeat ~p:0.4 ctx 1 3 (fun _ ->
      let after, code = crossing ctx !env cell gen in
      env := after;
      code)
  in
  let held = fresh ctx "held" in
  let value = gen.leaf !env ty in
  [%string
    "(%{String.concat \"\" definitions}%{declaration}%{String.concat \"\" crossings}let \
     %{held} : %{ty#Ty} = %{value} in %{show_all !env ty survivors cell held})"]
;;

let forms ctx env ty gen =
  gate (ctx.survivor_chance > 0.) (boost [ (fun () -> across ctx env ty gen) ])
;;
