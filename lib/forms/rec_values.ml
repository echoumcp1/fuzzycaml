open Config
open Ty
open Ctx
open Env

(* Compilers crash on [let rec x = C] and [let rec x = lazy C] if [C] is an exception or
   an extension constructor without arguments. *)
let allowed_in_let_rec ty = not (restricted ty || is_extension ty)

type steps =
  { steps : string
  ; if_two : env (* for code that runs only if the count is 2 *)
  ; if_three : env (* for code that runs only if the count is 3 *)
  }

(* The number of steps of a function that calls itself with a smaller count until it is 0 or
   1. In a program without dead code it is 2 or 3, so both cases are reached, each by
   other calls. *)
let draw_steps ?(mask = 7) ctx env gen =
  if without_dead_code ()
  then (
    let { Branches.condition; if_true; if_false } = Branches.draw ctx env gen in
    { steps = [%string "(if %{condition} then 2 else 3)"]
    ; if_two = if_true
    ; if_three = if_false
    })
  else
    { steps = [%string "(%{gen.expr env Int} land %{mask#Int})"]
    ; if_two = env
    ; if_three = env
    }
;;

let rec_value ctx env ty gen =
  let expr = gen.expr in
  let fn = fresh ctx "f" in
  let count = fresh ctx "n" in
  let body env = expr (bind_varying (closure env) count Int) ty in
  (* The count's parity picks the result, so it reaches the output. *)
  gate
    (allowed_in_let_rec ty)
    [ (fun () ->
        let lazy_var = fresh ctx "lz" in
        let { steps; if_two; if_three } = draw_steps ctx env gen in
        [%string
          "(let rec %{lazy_var} : %{ty#Ty} Lazy.t = lazy %{expr (lazy_body if_two) ty} \
           and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 then \
           Lazy.force %{lazy_var} else if %{count} = 1 then %{body if_three} else %{fn} \
           (%{count} - 2) in %{fn} %{steps})"])
    ]
  @ [ (fun () ->
        let value = fresh ctx "v" in
        let pair = fresh ctx "pr" in
        let { steps; if_three; _ } = draw_steps ctx env gen in
        [%string
          "(let %{value} : %{ty#Ty} = %{expr env ty} in let rec %{pair} = (%{fn}, \
           %{value}) and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 then \
           snd %{pair} else if %{count} = 1 then %{body if_three} else (fst %{pair}) \
           (%{count} - 2) in (fst %{pair}) %{steps})"])
    ; (fun () ->
        let other = fresh ctx "g" in
        let { steps; if_two; if_three } = draw_steps ~mask:15 ctx env gen in
        [%string
          "(let rec %{fn} (%{count} : int) : %{ty#Ty} = if %{count} <= 0 then %{body \
           if_two} else %{other} (%{count} - 1) and %{other} (%{count} : int) : %{ty#Ty} \
           = if %{count} <= 0 then %{body if_three} else %{fn} (%{count} - 1) in %{fn} \
           %{steps})"])
    ]
  @
  match ty with
  | List elem_ty ->
    [ (fun () ->
        let first = fresh ctx "a" in
        let second = fresh ctx "b" in
        let cycle = fresh ctx "c" in
        [%string
          "(let %{first} : %{elem_ty#Ty} = %{expr env elem_ty} in let %{second} : \
           %{elem_ty#Ty} = %{expr env elem_ty} in let rec %{cycle} = %{first} :: \
           %{second} :: %{cycle} in take (%{expr env Int} land 15) %{cycle})"])
    ]
  | _ -> []
;;

(* One [let rec] defines the block and a function that returns it. Sometimes it also
   defines an argument of the block. *)
let rec_constructor ctx env ty gen (constructor, args) =
  let arguments =
    List.map
      (fun var_ty ->
         let value = gen.expr env var_ty in
         { Bindings.var = fresh ctx "a"; var_ty; value })
      args
  in
  (* OxCaml fails with "letrec: No size found" if a value in the [let rec] declares a
     [let mutable]. *)
  let values =
    List.filter
      (fun (argument : Bindings.binding) ->
         allowed_in_let_rec argument.var_ty
         && not (List.exists (declares_mutable_var argument.value) ctx.let_mutables))
      arguments
  in
  let bound_with_block =
    if values <> [] && flip ctx then Some (pick ctx values) else None
  in
  let before =
    List.filter (fun argument -> Some argument <> bound_with_block) arguments
  in
  let bound_together =
    match bound_with_block with
    | Some { var; var_ty; value } -> [%string "and %{var} : %{var_ty#Ty} = %{value} "]
    | None -> ""
  in
  let block = fresh ctx "v" in
  let fn = fresh ctx "f" in
  let count = fresh ctx "n" in
  let { steps; if_three; _ } = draw_steps ctx env gen in
  let body = gen.expr (bind_varying (bind (closure if_three) block ty) count Int) ty in
  [%string
    "(%{Bindings.lets before}let rec %{block} : %{ty#Ty} = %{Literal.construct \
     constructor (List.map (fun argument -> argument.Bindings.var) arguments)} \
     %{bound_together}and %{fn} : int -> %{ty#Ty} = fun %{count} -> if %{count} <= 0 \
     then %{block} else if %{count} = 1 then %{body} else %{fn} (%{count} - 2) in %{fn} \
     %{steps})"]
;;

let constructor_forms ctx env ty gen =
  match ty with
  | Named decl ->
    (match ctx.decls.(decl) with
     | Variant constructors ->
       List.filter_map
         (fun (constructor, args) ->
            if args = []
            then None
            else Some (fun () -> rec_constructor ctx env ty gen (constructor, args)))
         constructors
     | Record _ | URecord _ -> [])
  | _ -> []
;;

let forms ctx env ty gen =
  if (not (restricted ty)) && on "recvals"
  then boost (rec_value ctx env ty gen @ constructor_forms ctx env ty gen)
  else []
;;
