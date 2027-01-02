(* OCaml evaluates function arguments and [%string] holes right to left, so
   generators bind the draws of a template's holes before the template, in the
   order the program reads. *)
open Hegel
open Ty

type ctx =
  { tc : test_case
  ; mutable next : int
  ; mutable decls : decl array
  ; mutable effects : effect_decl list
  ; used : (string, unit) Hashtbl.t
  ; decides : (string, unit) Hashtbl.t (* variables that a condition reads *)
  ; mutable all_mutable_vars :
      string list (* every local [ref] and [let mutable] so far *)
  ; mutable let_mutables : string list (* those that are [let mutable]s *)
  ; mutable local_bindings : int
    (* the number of [Locals.local_binding]s since [Program.program] last set it to 0 *)
  ; varied_args_chance : float
    (* how strongly this program prefers the varied_args feature *)
  ; live_across_chance : float (* the same for the live_across feature *)
  }

let fresh ctx prefix =
  ctx.next <- ctx.next + 1;
  [%string "%{prefix}%{ctx.next#Int}"]
;;

let int_in ctx lo hi = Draw.int ctx.tc lo hi
let flip ?p ctx = Draw.bool ?p ctx.tc
let pick ctx l = Draw.pick ctx.tc l

(* Code for a branch that never runs. Half the time it is [assert false], so
   that a miscompiled branch that does run crashes the program, and shrinking
   prefers it. *)
let unreachable ctx junk = if flip ctx then junk () else "(assert false)"

(* A call of [Gc.full_major] or [Gc.compact]. A function without dead code has up to 80 calls,
   and a full collection in each of them would make the program too slow. So these programs
   run only the first few, and minor collections after that. *)
let full_collection collect =
  if Config.on "no_dead_code" then "limited_collection " ^ collect else collect ^ " ()"
;;

(* The start of a range at most [width] long: usually [usual], sometimes at an
   end of [int]. *)
let range_start ctx ~usual ~width =
  if flip ~p:0.15 ctx
  then pick ctx [ [%string "(max_int - %{width#Int})"]; "min_int" ]
  else usual
;;

(* The range of a [for] loop or comprehension. *)
let for_range ~down ~low ~high =
  if down then [%string "%{high} downto %{low}"] else [%string "%{low} to %{high}"]
;;

exception Inapplicable

let gate applicable forms =
  if applicable then forms else List.map (fun _ () -> raise Inapplicable) forms
;;

(* The form called [name], whose code [build] generates. *)
let form name build () = Form.mark name (build ())

let choose ctx options =
  let local_bindings = ctx.local_bindings in
  let rec go n =
    if n = 0 then invalid_arg "choose: no applicable form";
    match pick ctx options () with
    | v -> v
    | exception Inapplicable ->
      (* The code of this attempt is thrown away, so its local bindings do not count. *)
      ctx.local_bindings <- local_bindings;
      go (n - 1)
  in
  go 10_000
;;

let recursion_attribute ctx =
  pick
    ctx
    ([ ""; "[@inline never]"; "[@inline always]"; "[@specialise]" ]
     @ if !Config.ox_mode then [ "[@unrolled 2]"; "[@loop always]" ] else [])
;;

let indexed_decls ctx = List.mapi (fun i d -> i, d) (Array.to_list ctx.decls)

(* Each element of [l] with probability 1/2. At least [n] coins are drawn
   whatever the length of [l], so the draws after it stay in place when [l]
   shrinks. *)
let subset ctx n l =
  let coins = List.init (max n (List.length l)) (fun _ -> flip ctx) in
  List.filteri (fun i _ -> List.nth coins i) l
;;

let split_at ~count elements =
  ( List.filteri (fun index _ -> index < count) elements
  , List.filteri (fun index _ -> index >= count) elements )
;;

let unused ctx vars = List.filter (fun (x, _) -> not (Hashtbl.mem ctx.used x)) vars
let paren s = if String.length s > 0 && s.[0] = '-' then [%string "(%{s})"] else s

(* [=] is false for nan, also when it is inside another value. *)
let equals ty value known_value =
  match ty with
  | Int | Bool | Char | Int64 | String -> [%string "%{value} = %{paren known_value}"]
  | _ -> [%string "compare %{value} (%{known_value}) = 0"]
;;

(* The [f = v; ...] inside a record expression, with each value drawn by [value]. *)
let field_values value fields =
  String.concat
    "; "
    (List.map (fun (field, field_ty) -> [%string "%{field} = %{value field_ty}"]) fields)
;;

let label = Generators.Ppx_internal.Labels.from_name
let repeat_label = label "fuzzycaml.repeat"
let expr_label = label "fuzzycaml.expr"

let span ?(label = repeat_label) ctx f =
  if Draw.replaying ()
  then f ()
  else
    draw_silent
      ctx.tc
      (Generators.Ppx_internal.composite_with_label ~label (fun _ -> f ()))
;;

let repeat ?(p = 0.7) ctx lo hi f =
  (* The stop flip is drawn after the last element too, so that shrinking can
     delete any element without shifting the draws after the list. *)
  let continue_p i = if i < lo then 1. else if i < hi then p else 0. in
  let rec go i =
    match
      span ctx (fun () -> if flip ~p:(continue_p i) ctx then Some (f i) else None)
    with
    | Some x -> x :: go (i + 1)
    | None -> []
  in
  go 0
;;
