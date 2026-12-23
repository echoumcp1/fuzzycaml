open Ctx
open Env

let is_name =
  String.for_all (function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' | '.' -> true
    | _ -> false)
;;

(* Without flambda, native code computes the [f] of [f a] before [a], and bytecode
   computes it after. So if computing [f] can show the order, [f] is bound first. The
   parentheses stop [is_name] from taking the variable for a name with a known type. *)
let sequenced_head ctx fn =
  if shows_order ctx fn
  then (
    let head = fresh ctx "h" in
    [%string "let %{head} = %{fn} in "], [%string "(%{head})"])
  else "", fn
;;

(* [fn] applied to [args], directly or, when [primitive], through a primitive
   that applies it. [@@] and [|>] become a direct application of [fn], so [fn]
   must be a name, and since they are polymorphic they need [values]: the last
   argument and the result have value layouts. *)
let call ?primitive ctx ~values fn args =
  let bind_head, fn = sequenced_head ctx fn in
  let primitive =
    match primitive with
    | Some primitive -> primitive
    | None -> not (flip ctx)
  in
  let words = String.concat " " in
  let through_primitive () =
    (* An over-applied primitive when [fn] is a name. Otherwise [fn] may not
       have a known arrow type, and over-application is a type error. *)
    let head primitive = if is_name fn then primitive else [%string "(%{primitive})"] in
    let identity =
      [ (fun () -> words (head [%string "Fun.id %{fn}"] :: args))
      ; (fun () -> words (head [%string "fst (%{fn}, ())"] :: args))
      ]
    in
    match List.rev args with
    | last :: rev_init when values && is_name fn ->
      let partial = words (fn :: List.rev rev_init) in
      choose
        ctx
        ([ (fun () -> [%string "%{partial} @@ %{last}"])
         ; (fun () -> [%string "%{last} |> %{partial}"])
         ]
         @ identity)
    | _ -> choose ctx identity
  in
  let call = if primitive then through_primitive () else words (fn :: args) in
  [%string "(%{bind_head}%{call})"]
;;
