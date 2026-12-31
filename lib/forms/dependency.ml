(* Code whose result changes with another value, so that a wrong value reaches the output. *)
open Config
open Ty
open Ctx
open Literal

(* A value of type [ty] that changes with the int variable [number], as far as the
   type allows. *)
let rec from_number ctx number ty =
  let from_number = from_number ctx number in
  match ty with
  | Int -> number
  | Bool -> [%string "(%{number} land 1 = 0)"]
  | Unboxed_bool ->
    [%string
      "(if %{number} land 1 = 0 then %{unboxed_bool true} else %{unboxed_bool false})"]
  | Unboxed_unit -> unboxed_unit ()
  | Char -> [%string "(Char.chr (%{number} land 255))"]
  | Float -> [%string "(float_of_int %{number})"]
  | Int64 -> [%string "(Int64.of_int %{number})"]
  | String -> [%string "(string_of_int %{number})"]
  | Num Float32 | Unboxed Float32_u ->
    (* A float32 has 24 bits of precision, so a larger number would be rounded. *)
    convert Int ty [%string "(%{number} land 0xffffff)"]
  | Num _ | Unboxed _ -> convert Int ty number
  | List elem_ty -> [%string "[%{from_number elem_ty}]"]
  | Array elem_ty -> [%string "[| %{from_number elem_ty} |]"]
  | Option elem_ty -> [%string "(Some %{from_number elem_ty})"]
  | Or_null elem_ty -> this (from_number elem_ty)
  | Pair (first, second) -> [%string "(%{from_number first}, %{from_number second})"]
  | Unboxed_tuple types -> unboxed_tuple (List.map from_number types)
  | Arrow (arg, result) -> [%string "(fun (_ : %{arg#Ty}) -> %{from_number result})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record fields -> [%string "{ %{field_values from_number (field_types fields)} }"]
     | Record_unboxed_product fields -> unboxed_record (field_values from_number fields)
     | Variant constructors ->
       let build (constructor, args) =
         construct constructor (List.map from_number args)
       in
       (match List.find_opt (fun (_, args) -> args <> []) constructors, constructors with
        | Some constructor, _ -> build constructor
        | None, first :: second :: _ ->
          [%string "(if %{number} land 1 = 0 then %{build first} else %{build second})"]
        | None, _ -> build (List.hd constructors)))
;;

let all_constant constructors = List.for_all (fun (_, args) -> args = []) constructors

(* An extensible type has more constructors than these, so the last case is [_]. *)
let match_cases value cases =
  let last = List.length cases - 1 in
  let case index (pattern, result) =
    [%string "%{if index = last then \"_\" else pattern} -> %{result}"]
  in
  [%string "(match %{value} with %{String.concat \" | \" (List.mapi case cases)})"]
;;

let constructor_index constructors value =
  match_cases
    value
    (List.mapi
       (fun index (constructor, _) -> constructor, string_of_int index)
       constructors)
;;

let constructor_at constructors index =
  match_cases
    [%string "(%{index} land max_int) mod %{List.length constructors#Int}"]
    (List.mapi
       (fun index (constructor, _) -> string_of_int index, constructor)
       constructors)
;;

(* An int that changes with a value of type [ty], if its printed form does. A function is
   applied to a literal. A constant constructor gives its index, because [depend_on] often
   reads only the lowest bit. The indexes of neighboring constructors differ in it, and their
   hashes may not. *)
let rec hash_of ctx ty value =
  let hash () = if Printer.shows ty then Some (Printer.hash ty value) else None in
  match ty with
  | Arrow (arg_ty, result_ty) ->
    hash_of ctx result_ty [%string "(%{value} %{paren (literal ctx arg_ty)})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Variant constructors when all_constant constructors ->
       Some (constructor_index constructors value)
     | _ -> hash ())
  | _ -> hash ()
;;

(* Records can hold other records, so changing all fields could make the code very long. *)
let max_changed_fields = 3

(* An expression that runs [body] and changes with [number]. *)
let rec depend_on ctx number ty body =
  (* A sum of floats can lose either of them, and an array has no simple way to combine the
     two. The result comes from the sum of [number] and the hash of [body]. This can still
     lose a wrong [body] if the type has few values. *)
  let add_hash value =
    match hash_of ctx ty value with
    | Some hash -> [%string "(%{hash} + %{number})"]
    | None -> number
  in
  let changed_or_same () =
    let value = fresh ctx "value" in
    let sum = fresh ctx "h" in
    [%string
      "(let %{value} : %{ty#Ty} = %{body} in let %{sum} = %{add_hash value} in if %{sum} \
       land 1 = 0 then %{value} else %{from_number ctx sum ty})"]
  in
  let changed_record ~hash ~dot fields =
    let value = fresh ctx "value" in
    let changed_field (name, field_ty) =
      let field = [%string "%{value}%{dot}%{name}"] in
      [%string "%{name} = %{depend_on ctx number field_ty field}"]
    in
    match List.filter (fun (_, field_ty) -> field_ty <> Unboxed_unit) fields with
    | [] -> body
    | fields ->
      let changed, _ = split_at ~count:max_changed_fields fields in
      let changed = String.concat "; " (List.map changed_field changed) in
      [%string
        "(let %{value} : %{ty#Ty} = %{body} in %{hash}{ %{value} with %{changed} })"]
  in
  (* The constructor stays and one argument changes. That shows [number], and the other
     arguments stay as they are, so a wrong one is not lost. A constructor without arguments
     becomes another one. If there is no other, it stays, which loses [number]. *)
  let changed_variant ~is_extensible constructors =
    let value = fresh ctx "value" in
    let constants, with_args = List.partition (fun (_, args) -> args = []) constructors in
    let constant_cases =
      match constants with
      | [] -> []
      | [ (constructor, _) ] -> [ constructor, constructor ]
      | _ ->
        let index = constructor_index constants value in
        [ ( String.concat " | " (List.map fst constants)
          , constructor_at constants [%string "(%{index} + %{number})"] )
        ]
    in
    let case_with_args (constructor, arg_tys) =
      let args = List.map (fun arg_ty -> fresh ctx "arg", arg_ty) arg_tys in
      let changed_arg = List.find_opt (fun (_, arg_ty) -> arg_ty <> Unboxed_unit) args in
      let new_value ((arg, arg_ty) as this_arg) =
        if Some this_arg = changed_arg then depend_on ctx number arg_ty arg else arg
      in
      ( construct constructor (List.map fst args)
      , construct constructor (List.map new_value args) )
    in
    let other_cases = if is_extensible then [ "_", value ] else [] in
    let cases =
      constant_cases @ List.map case_with_args with_args @ other_cases
      |> List.map (fun (pattern, result) -> [%string "%{pattern} -> %{result}"])
      |> String.concat " | "
    in
    [%string "(let %{value} : %{ty#Ty} = %{body} in match %{value} with %{cases})"]
  in
  match ty with
  | Bool -> [%string "(%{body} <> (%{number} land 1 = 0))"]
  | Unboxed_bool ->
    let same = from_number ctx number Unboxed_bool in
    let flipped = from_number ctx [%string "(%{number} + 1)"] Unboxed_bool in
    [%string
      "(match %{body} with %{unboxed_bool true} -> %{same} | %{unboxed_bool false} -> \
       %{flipped})"]
  | Char -> [%string "(Char.chr ((Char.code %{body} + %{number}) land 255))"]
  | String -> [%string "(%{body} ^ string_of_int %{number})"]
  | List elem_ty -> [%string "(%{from_number ctx number elem_ty} :: %{body})"]
  | ty when is_float ty -> from_number ctx (add_hash body) ty
  | ty when is_num ty ->
    [%string "(%{num_module ty}.add %{body} %{from_number ctx number ty})"]
  | Pair (first_ty, second_ty) ->
    let first = fresh ctx "first" in
    let second = fresh ctx "second" in
    [%string
      "(let %{first}, %{second} = %{body} in (%{depend_on ctx number first_ty first}, \
       %{depend_on ctx number second_ty second}))"]
  | Option elem_ty ->
    let value = fresh ctx "value" in
    [%string
      "(match %{body} with None -> Some %{from_number ctx number elem_ty} | Some \
       %{value} -> Some %{depend_on ctx number elem_ty value})"]
  | Arrow (arg_ty, result_ty) ->
    (* A call here could be too early, for example while a recursive module is defined. *)
    let fn = fresh ctx "g" in
    let arg = fresh ctx "x" in
    let result = depend_on ctx number result_ty [%string "(%{fn} %{arg})"] in
    [%string
      "(let %{fn} : %{ty#Ty} = %{body} in fun (%{arg} : %{arg_ty#Ty}) -> %{result})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Variant constructors when all_constant constructors ->
       let index = constructor_index constructors body in
       constructor_at constructors [%string "(%{index} + %{number})"]
     | Variant constructors ->
       changed_variant
         ~is_extensible:(List.mem_assoc decl !Declared.extensions)
         constructors
     | Record fields -> changed_record ~hash:"" ~dot:"." (field_types fields)
     | Record_unboxed_product fields ->
       changed_record ~hash:(unboxed_hash ()) ~dot:(ox_syntax ".#" ".") fields)
  | _ -> changed_or_same ()
;;

(* [body], changed so that its result depends on the variable, if the type of the variable
   allows it. *)
let on_variable ctx body_ty body (var, var_ty) =
  match hash_of ctx var_ty var with
  | None -> body
  | Some hash ->
    let number = fresh ctx "h" in
    let changed = depend_on ctx number body_ty ("(" ^ body ^ ")") in
    [%string "(let %{number} = %{hash} in %{changed})"]
;;

(* [body], changed so that its result depends on all of [vars] and their order. Where the
   program allows it, [track] sends them to the output too, because the surrounding code may
   drop the result. The result still has to change, because a handler can cancel [track]. *)
let on_all ctx env body_ty body vars =
  let hash_code (var, var_ty) =
    match var_ty, hash_of ctx var_ty var with
    | Int, _ -> Some ([], var)
    | Arrow _, Some value ->
      (* This hash calls the function, which can have effects, and the evaluation order of
         the elements of a list is unspecified. So it is bound first. *)
      let hash = fresh ctx "h" in
      Some ([ { Bindings.var = hash; var_ty = Int; value } ], hash)
    | _, hash -> Option.map (fun hash -> [], hash) hash
  in
  match List.split (List.filter_map hash_code vars) with
  | _, [] -> body
  | hash_bindings, hashes ->
    let digest = fresh ctx "h" in
    let tracked =
      if Env.tracked env then [%string "track (string_of_int %{digest}); "] else ""
    in
    (* The low bit of the digest does not depend on the order of the variables, and a bool
       changes only with the low bit. So the digest is hashed. *)
    let hashed = fresh ctx "h" in
    let changed = depend_on ctx hashed body_ty ("(" ^ body ^ ")") in
    [%string
      "(%{Bindings.lets (List.concat hash_bindings)}let %{digest} = List.fold_left (fun \
       sum number -> (sum * 31) + number) 0 [%{String.concat \"; \" hashes}] in \
       %{tracked}let %{hashed} = Hashtbl.hash %{digest} in %{changed})"]
;;
