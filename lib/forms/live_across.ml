open Config
open Ty
open Ctx
open Gen_ty
open Env

(* A value that is defined before a loop, a branch, a call, a handler or an effect, and
   used after it. *)
type live_value =
  { name : string
  ; value_ty : ty
  }

let tracked env = on "observe" && env.observable
let can_show env ty = !checks_on && (Assigns.can_add_dependency ty || tracked env)

(* [value], in code that makes [live_values] and [mutable_var] visible. *)
let show_all env ty live_values mutable_var value =
  let shown =
    List.map
      (fun { name; value_ty } -> [%string "%{Printer.short_printer value_ty} %{name}"])
      live_values
    @ [ [%string
          "%{Printer.short_printer mutable_var.mutable_var_ty} %{read_mutable_var \
           mutable_var}"]
      ]
  in
  Assigns.show ~tracked:(tracked env) ty shown value
;;

let live_value_type ctx =
  draw_ty
    ctx
    ~candidates:[ Int; Float; String ]
    ~p:0.6
    (Any { first_order_types with unboxed = true })
;;

(* Without the call, the compiler would copy a constant to its uses, and nothing would
   have to be kept. *)
let initial_value ctx env ty gen =
  if flip ctx
  then gen.expr env ty
  else (
    let value = gen.leaf env ty in
    if restricted ty then value else [%string "(Sys.opaque_identity %{value})"])
;;

type definition =
  { live_value : live_value
  ; value : string
  }

(* One live value, or two that are taken out of a pair, with their code. *)
let define ctx env gen =
  let definition () =
    let value_ty = live_value_type ctx in
    let live_value = { name = fresh ctx "x"; value_ty } in
    { live_value; value = initial_value ctx env value_ty gen }
  in
  let first = definition () in
  let second =
    span ctx (fun () -> if flip ~p:0.3 ctx then Some (definition ()) else None)
  in
  let let_first name =
    [%string "let %{name} : %{first.live_value.value_ty#Ty} = %{first.value} in "]
  in
  match second with
  | None -> [ first.live_value ], let_first first.live_value.name
  | Some second ->
    let live_values = [ first.live_value; second.live_value ] in
    let names = List.map (fun { name; _ } -> name) live_values in
    let unboxed = List.exists (fun { value_ty; _ } -> restricted value_ty) live_values in
    (* Compilers evaluate the parts of a pair in different orders, so one is bound first. *)
    let part = fresh ctx "s" in
    let parts =
      [ part; [%string "(%{second.value} : %{second.live_value.value_ty#Ty})"] ]
    in
    let pattern, pair =
      if unboxed
      then unboxed_tuple names, unboxed_tuple parts
      else (
        let tuple values = "(" ^ String.concat ", " values ^ ")" in
        tuple names, "Sys.opaque_identity " ^ tuple parts)
    in
    live_values, [%string "%{let_first part}let %{pattern} = %{pair} in "]
;;

(* A new value for the mutable variable, computed from [old]. The code around it does not
   read the mutable variable itself: in nested loops, [s := !s ^ !s] would fill the
   memory. *)
let changed ctx env mutable_var gen old =
  let env =
    { env with mutable_vars = List.filter (( <> ) mutable_var) env.mutable_vars }
  in
  let step () =
    if flip ctx
    then [%string "((%{gen.expr env Int} land 63) lor 1)"]
    else Mutate_val.constant_step ctx ()
  in
  let fresh_value ty =
    (* [Mutate_val] can put this value in a branch that depends on the old value. That
       branch may never run, so without dead code it gets only a literal. *)
    if flip ctx && not (without_dead_code ())
    then gen.expr env ty
    else paren (Literal.literal ctx ty)
  in
  Mutate_val.value ctx ~step ~fresh_value mutable_var.mutable_var_ty old
;;

let next_value ctx env mutable_var gen =
  changed ctx env mutable_var gen (read_mutable_var mutable_var)
;;

let across_loop ctx env mutable_var gen =
  let loop_var = fresh ctx "i" in
  let last = int_in ctx 0 3 in
  let step = next_value ctx (bind_varying env loop_var Int) mutable_var gen in
  [%string
    "for %{loop_var} = 0 to %{last#Int} do %{assign_mutable_var mutable_var step} done; "]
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

let across_handler ctx env mutable_var gen =
  let { apply; operand; caught } = draw_failing_operation ctx in
  let body_env = { env with in_try = env.in_try || caught = "Exit" } in
  let assignment =
    assign_mutable_var mutable_var (next_value ctx body_env mutable_var gen)
  in
  let in_operand = flip ctx && assigns_in_raising_operands in
  let body, handler_env =
    if in_operand
    then apply [%string "(%{assignment}; %{operand})"], env
    else if flip ctx
    then (
      let { Branches.condition; if_true; _ } =
        Branches.draw_with ctx env ~unknown:(fun () -> gen.leaf env Bool)
      in
      [%string "%{assignment}; if %{condition} then %{apply operand}"], if_true)
    else [%string "%{assignment}; %{apply operand}"], env
  in
  (* Most handlers leave the mutable variable as it is, so that the output shows the
     assignment before the exception. *)
  let handler =
    if flip ~p:0.3 ctx
    then assign_mutable_var mutable_var (next_value ctx handler_env mutable_var gen)
    else "()"
  in
  with_rollback ctx env (fun restore ->
    [%string "(try %{body} with %{caught} -> %{restore}%{handler})"])
  ^ "; "
;;

let across_branch ctx env mutable_var gen =
  let { Branches.condition; if_true = true_env; if_false = false_env } =
    Branches.draw_with ctx env ~unknown:(fun () -> gen.leaf env Bool)
  in
  let if_true =
    assign_mutable_var mutable_var (next_value ctx true_env mutable_var gen)
  in
  let if_false =
    if flip ctx
    then
      [%string
        " else %{assign_mutable_var mutable_var (next_value ctx false_env mutable_var \
         gen)}"]
    else ""
  in
  [%string "(if %{condition} then %{if_true}%{if_false}); "]
;;

let across_call ctx env mutable_var gen =
  let param = fresh ctx "x" in
  let result = changed ctx (closure env) mutable_var gen param in
  let call =
    [%string
      "(Sys.opaque_identity (fun (%{param} : %{mutable_var.mutable_var_ty#Ty}) : \
       %{mutable_var.mutable_var_ty#Ty} -> %{result})) %{read_mutable_var mutable_var}"]
  in
  assign_mutable_var mutable_var call ^ "; "
;;

let code_between ctx env mutable_var gen =
  let assigning code () = env, code ctx env mutable_var gen in
  choose
    ctx
    ([ assigning across_branch; assigning across_loop ]
     @ (if restricted mutable_var.mutable_var_ty then [] else [ assigning across_call ])
     @ [ assigning across_handler; assigning across_handler ]
     @ gate
         (env.handled_effects <> [])
         (let perform () =
            perform ctx env (pick ctx env.handled_effects) ~argument:(gen.leaf env)
          in
          [ perform; perform; perform; perform ]))
;;

(* Values that are live across one to three pieces of code. *)
let across ctx env ty gen =
  if not (can_show env ty) then raise Inapplicable;
  let env = ref env in
  let live_values, definitions =
    List.split
      (repeat ~p:0.5 ctx 1 2 (fun _ ->
         let live_values, code = define ctx !env gen in
         env
         := bind_all
              !env
              (List.map (fun { name; value_ty } -> name, value_ty) live_values);
         live_values, code))
  in
  let live_values = List.concat live_values in
  let { Assigns.mutable_var; declaration } = Assigns.draw_mutable_var ctx !env gen in
  env := { !env with mutable_vars = mutable_var :: !env.mutable_vars };
  let between =
    repeat ~p:0.4 ctx 1 3 (fun _ ->
      let after, code = code_between ctx !env mutable_var gen in
      env := after;
      code)
  in
  let held = fresh ctx "held" in
  let value = gen.leaf !env ty in
  [%string
    "(%{String.concat \"\" definitions}%{declaration}%{String.concat \"\" between}let \
     %{held} : %{ty#Ty} = %{value} in %{show_all !env ty live_values mutable_var held})"]
;;

let forms ctx env ty gen =
  gate
    (ctx.live_across_chance > 0.)
    (boost [ form "live_across" (fun () -> across ctx env ty gen) ])
;;
