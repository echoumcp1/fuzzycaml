open Ctx

let is_name =
  String.for_all (function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' | '.' -> true
    | _ -> false)
;;

(* [fn] applied to [args], directly or, when [primitive], through a primitive
   that applies it. [@@] and [|>] become a direct application of [fn], so [fn]
   must be a name, and since they are polymorphic they need [values]: the last
   argument and the result have value layouts. *)
let call ?primitive ctx ~values fn args =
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
  [%string "(%{call})"]
;;
