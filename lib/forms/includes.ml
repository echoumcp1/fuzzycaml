open Config
open Ty
open Ctx
open Gen_ty
open Literal
open Env

type member =
  | Value of
      { name : string
      ; ty : ty
      ; code : string (* empty when a functor's argument will give the value *)
      }
  | Primitive of
      { name : string
      ; primitive : string
      ; param : ty
      ; result : ty
      ; as_value : bool
      }
  | Exception of
      { constructor : string
      ; thrower : string
      ; payload : ty
      }
  | Abstract of
      { type_name : string
      ; hide : string
      ; show : string
      ; hidden : ty
      }
  | Class of
      { name : string
      ; init : ty
      }
  | Module of
      { name : string
      ; members : member list
      }
  | Functor of
      { name : string
      ; params : (string * ty) list
      ; result : member list
      }

let value_members = List.map (fun (name, ty) -> Value { name; ty; code = "" })

(* Classes, abstract types and exceptions give a value of type [ty] together with a
   number that no other member has. Without the number, two such members could give
   the same value, and a compiler that mixes them up would go unnoticed. *)
let numbered ty = Pair (Int, ty)

let rec declaration = function
  | Value { name; ty; _ } -> [%string "val %{name} : %{ty#Ty}"]
  | Primitive { name; primitive; param; result; as_value } ->
    let keyword, definition =
      if as_value then "val", "" else "external", [%string " = %{primitive}"]
    in
    [%string "%{keyword} %{name} : %{param#Ty} -> %{result#Ty}%{definition}"]
  | Exception { constructor; thrower; payload } ->
    [%string
      "exception %{constructor} of %{numbered payload#Ty} val %{thrower} : %{payload#Ty} \
       -> %{numbered payload#Ty}"]
  | Abstract { type_name; hide; show; hidden } ->
    [%string
      "type %{type_name} val %{hide} : %{hidden#Ty} -> %{type_name} val %{show} : \
       %{type_name} -> %{numbered hidden#Ty}"]
  | Class { name; init } ->
    [%string "class %{name} : %{init#Ty} -> object method get : %{numbered init#Ty} end"]
  | Module { name; members } -> [%string "module %{name} : %{signature members}"]
  | Functor { name; params; result } ->
    [%string
      "module %{name} (_ : %{signature (value_members params)}) : %{signature result}"]

and signature members =
  [%string "sig %{String.concat \" \" (List.map declaration members)} end"]
;;

let shuffle ctx members =
  List.fold_right
    (fun member rest ->
       let position = int_in ctx 0 (List.length rest) in
       List.filteri (fun index _ -> index < position) rest
       @ (member :: List.filteri (fun index _ -> index >= position) rest))
    members
    []
;;

let param ctx earlier =
  let repeats = flip ~p:(if earlier = [] then 0. else 0.6) ctx in
  let ty = if repeats then snd (pick ctx earlier) else first_order_type ctx in
  fresh ctx "k", ty
;;

(* The members of a random signature that a structure with [members] matches: it
   may leave some out and list the rest in another order. *)
let rec coerce ctx members =
  List.filter (fun _ -> not (flip ~p:0.2 ctx)) members
  |> List.map (coerce_member ctx)
  |> shuffle ctx

and coerce_member ctx = function
  | Primitive primitive ->
    Primitive { primitive with as_value = primitive.as_value || flip ctx }
  | Module { name; members } -> Module { name; members = coerce ctx members }
  | Functor { name; params; result } ->
    (* A functor matches a signature that gives its argument more members than it
       needs. *)
    let extra = if flip ctx then [ param ctx params ] else [] in
    let params = shuffle ctx (params @ extra) in
    Functor { name; params; result = coerce ctx result }
  | (Value _ | Exception _ | Abstract _ | Class _) as member -> member
;;

let rec member_vars prefix = function
  | Value { name; ty; _ } -> [ prefix ^ name, ty ]
  | Primitive { name; param; result; _ } -> [ prefix ^ name, Arrow (param, result) ]
  | Module { name; members } ->
    List.concat_map (member_vars [%string "%{prefix}%{name}."]) members
  | Exception _ | Abstract _ | Class _ | Functor _ -> []
;;

let bind_members env prefix members =
  bind_all env (List.concat_map (member_vars prefix) members)
;;

let let_value name ty value = [%string "let %{name} : %{ty#Ty} = %{value}"]

let member_names = function
  | Value { name; _ }
  | Primitive { name; _ }
  | Class { name; _ }
  | Module { name; _ }
  | Functor { name; _ } -> [ name ]
  | Exception { constructor; thrower; _ } -> [ constructor; thrower ]
  | Abstract { type_name; hide; show; _ } -> [ type_name; hide; show ]
;;

type primitive =
  { external_name : string
  ; arg : ty
  ; returns : ty
  }

(* Several primitives have the same type. [primitive_arg] picks arguments for which
   they give different results, so that the output shows when the compiler calls the
   wrong one. *)
let primitives any =
  let primitive external_name arg returns = { external_name; arg; returns } in
  [ (if on "opaque"
     then primitive {|"%opaque"|} any any
     else primitive {|"%identity"|} any any)
  ; primitive {|"%field0"|} (Pair (any, any)) any
  ; primitive {|"%field1"|} (Pair (any, any)) any
  ; primitive {|"%succint"|} Int Int
  ; primitive {|"%predint"|} Int Int
  ; primitive {|"%negint"|} Int Int
  ; primitive {|"%boolnot"|} Bool Bool
  ; primitive {|"%negfloat"|} Float Float
  ; primitive {|"caml_floor_float" "floor" [@@unboxed] [@@noalloc]|} Float Float
  ; primitive {|"caml_sqrt_float" "sqrt" [@@unboxed] [@@noalloc]|} Float Float
  ; primitive {|"%floatofint"|} Int Float
  ; primitive {|"%int64_neg"|} Int64 Int64
  ; primitive {|"%bswap_int64"|} Int64 Int64
  ]
;;

let primitive_member ctx { external_name; arg; returns } =
  Primitive
    { name = fresh ctx "prim"
    ; primitive = external_name
    ; param = arg
    ; result = returns
    ; as_value = false
    }
;;

(* A module has many parts, so most of them are a variable or a literal. Full
   expressions everywhere would double the size of the programs. *)
let small_expr ?(taken = []) ctx env gen ty =
  if flip ~p:0.1 ctx
  then gen.expr env ty
  else (
    let same_type =
      List.filter (fun (var, var_ty) -> var_ty = ty && not (List.mem var taken)) env.vars
    in
    match int_in ctx 0 (List.length same_type) with
    | 0 -> literal ctx ty
    | index ->
      let var, _ = List.nth same_type (index - 1) in
      Hashtbl.replace ctx.used var ();
      var)
;;

(* Tries to draw an expression that is not in [taken]. It stops after five draws,
   because some types have only one value. *)
let distinct_expr ctx env gen ty ~taken =
  let rec draw attempts =
    let code = small_expr ~taken ctx env gen ty in
    if attempts > 1 && List.mem code taken then draw (attempts - 1) else code
  in
  draw 5
;;

(* Zero is left out because it stays the same when it is negated or when its bytes are
   swapped. The fraction .5 is there because [floor] returns whole numbers
   unchanged. *)
let primitive_arg ctx env gen = function
  | Int -> string_of_int (int_in ctx 1 1000)
  | Float -> [%string "%{int_in ctx 1 1000#Int}.5"]
  | Int64 -> [%string "%{int_in ctx 1 100#Int}L"]
  | Pair (Bool, Bool) ->
    let first = flip ctx in
    [%string "(%{first#Bool}, %{not first#Bool})"]
  | Pair (first_ty, second_ty) when first_ty = second_ty ->
    let first = literal ctx first_ty in
    let gen = { gen with expr = (fun _ -> literal ctx) } in
    let env = { env with vars = [] } in
    let second = distinct_expr ctx env gen second_ty ~taken:[ first ] in
    [%string "(%{first}, %{second})"]
  | ty -> small_expr ctx env gen ty
;;

(* [calls] are definitions that use members which are not plain values. [results]
   are the variables they define and the members that are plain values. *)
type uses =
  { calls : string list
  ; results : (string * ty) list
  }

let rec use ctx env gen prefix member =
  let call ty code =
    let result = fresh ctx "r" in
    { calls = [ let_value result ty code ]; results = [ result, ty ] }
  in
  match member with
  | Value { name; ty; _ } -> { calls = []; results = [ prefix ^ name, ty ] }
  | Primitive { name; param; result; _ } ->
    call result [%string "%{prefix}%{name} %{primitive_arg ctx env gen param}"]
  | Exception { constructor; thrower; payload } ->
    call
      (numbered payload)
      [%string
        "try %{prefix}%{thrower} %{small_expr ctx env gen payload} with \
         %{prefix}%{constructor} payload -> payload"]
  | Abstract { hide; show; hidden; _ } ->
    call
      (numbered hidden)
      [%string "%{prefix}%{show} (%{prefix}%{hide} %{small_expr ctx env gen hidden})"]
  | Class { name; init } ->
    call
      (numbered init)
      [%string "(new %{prefix}%{name} %{small_expr ctx env gen init})#get"]
  | Module { name; members } -> use_all ctx env gen [%string "%{prefix}%{name}."] members
  | Functor { name; params; result } ->
    let instance = fresh ctx "Inst" in
    let args =
      List.fold_left
        (fun args (param, ty) ->
           let taken = List.map (fun (_, _, value) -> value) args in
           (param, ty, distinct_expr ctx env gen ty ~taken) :: args)
        []
        params
      |> List.rev_map (fun (param, ty, value) -> let_value param ty value)
    in
    let { calls; results } = use_all ctx env gen (instance ^ ".") result in
    let instantiate =
      [%string
        "module %{instance} = %{prefix}%{name} (struct %{String.concat \" \" args} end)"]
    in
    { calls = instantiate :: calls; results }

and use_all ctx env gen prefix members =
  let uses = List.map (use ctx env gen prefix) members in
  { calls = List.concat_map (fun uses -> uses.calls) uses
  ; results = List.concat_map (fun uses -> uses.results) uses
  }
;;

let in_expression definition =
  if String.starts_with ~prefix:"module " definition
  then [%string "let %{definition} in "]
  else definition ^ " in "
;;

let rec has_values members =
  List.exists
    (function
      | Module { members; _ } -> has_values members
      | Functor { result; _ } -> has_values result
      | Value _ | Primitive _ | Exception _ | Abstract _ | Class _ -> true)
    members
;;

(* An int that changes when the printed form of one of the members' values does,
   for the members of the module that the prefix names. The code is repeated, so
   its arguments are small. *)
let digest ctx env gen members =
  let placeholder = fresh ctx "Members" ^ "." in
  let { calls; results } =
    use_all ctx env { gen with expr = (fun _ -> literal ctx) } placeholder members
  in
  let shown =
    List.filter_map
      (fun (var, ty) ->
         match ty with
         | Arrow _ -> None
         | _ -> Some [%string "%{Printer.printer ty} %{var}"])
      results
  in
  let code =
    [%string
      "(%{String.concat \"\" (List.map in_expression calls)}Hashtbl.hash (String.concat \
       \";\" [%{String.concat \"; \" shown}]))"]
  in
  fun prefix -> Text.replace_all placeholder ~by:prefix code
;;

(* The OxCaml backends share the code that builds coercions, so they can all give the
   same wrong result. The program therefore compares the members itself: [record]
   stores their digest before a coercion, and [compare] prints a failure if the
   digest is different after it. *)
type comparison =
  { declare : string
  ; record : string
  ; compare : string -> string
  }

let comparison ctx env gen members =
  if flip ~p:(if has_values members && !checks_on then 0.9 else 0.) ctx
  then (
    let digest = digest ctx env gen members in
    let expected = fresh ctx "expected" in
    Some
      { declare = [%string "let %{expected} = ref 0"]
      ; record = [%string "let () = %{expected} := %{digest \"\"}"]
      ; compare =
          (fun prefix ->
            [%string
              "let () = if %{digest prefix} <> !%{expected} then print_endline \
               \"%{Markers.failure}%{expected} differs after a coercion\""])
      })
  else None
;;

(* A value of type [ty] that changes with the int variable [number], as far as the
   type allows. *)
let rec from_number ctx number ty =
  let from_number = from_number ctx number in
  match ty with
  | Int -> number
  | Bool -> [%string "(%{number} land 1 = 0)"]
  | UBool -> [%string "(if %{number} land 1 = 0 then %{ubool true} else %{ubool false})"]
  | UUnit -> uunit ()
  | Char -> [%string "(Char.chr (%{number} land 255))"]
  | Float -> [%string "(float_of_int %{number})"]
  | Int64 -> [%string "(Int64.of_int %{number})"]
  | Str -> [%string "(string_of_int %{number})"]
  | Num _ | Unboxed _ -> convert Int ty number
  | List elem_ty -> [%string "[%{from_number elem_ty}]"]
  | Arr elem_ty -> [%string "[| %{from_number elem_ty} |]"]
  | Option elem_ty -> [%string "(Some %{from_number elem_ty})"]
  | Or_null elem_ty -> this (from_number elem_ty)
  | Pair (first, second) -> [%string "(%{from_number first}, %{from_number second})"]
  | UTuple types -> utuple (List.map from_number types)
  | Arrow (arg, result) -> [%string "(fun (_ : %{arg#Ty}) -> %{from_number result})"]
  | Named decl ->
    (match ctx.decls.(decl) with
     | Record fields -> [%string "{ %{field_values from_number (field_types fields)} }"]
     | URecord fields -> urecord (field_values from_number fields)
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

(* An expression that runs [body] and changes with [number]. A type such as a record
   has no simple way to combine the two, so [number] decides whether the result is
   [body] or a value made from [number]. *)
let rec depend_on ctx number ty body =
  match ty with
  | Bool -> [%string "(%{body} <> (%{number} land 1 = 0))"]
  | Char -> [%string "(Char.chr ((Char.code %{body} + %{number}) land 255))"]
  | Str -> [%string "(%{body} ^ string_of_int %{number})"]
  | List elem_ty -> [%string "(%{from_number ctx number elem_ty} :: %{body})"]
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
  | _ ->
    let value = fresh ctx "value" in
    [%string
      "(let %{value} : %{ty#Ty} = %{body} in if %{number} land 1 = 0 then %{value} else \
       %{from_number ctx number ty})"]
;;

type definition =
  { names : string list (* empty if it must stay *)
  ; text : string
  }

type structure =
  { definitions : definition list (* latest first *)
  ; defined : member list
  ; scope : env
  }

let define structure definitions =
  let definitions = List.map (fun text -> { names = []; text }) definitions in
  { structure with definitions = List.rev_append definitions structure.definitions }
;;

let add structure definition members =
  { definitions =
      { names = List.concat_map member_names members; text = definition }
      :: structure.definitions
  ; defined = structure.defined @ members
  ; scope = bind_members structure.scope "" members
  }
;;

let struct_code texts = [%string "struct %{String.concat \" \" texts} end"]

let structure_code structure =
  struct_code (List.rev_map (fun definition -> definition.text) structure.definitions)
;;

(* The code without definitions that nothing uses. Members that a signature hides
   would otherwise stay in the program after shrinking. *)
let used_structure_code structure signatures =
  let definitions =
    List.rev_map (fun { names; text } -> names, text) structure.definitions
  in
  Emi.without_unused definitions ~used_by:(String.concat " " signatures)
  |> List.map snd
  |> struct_code
;;

let declare_all = List.map (fun comparison -> comparison.declare)

let record_all structure comparisons =
  define structure (List.map (fun comparison -> comparison.record) comparisons)
;;

type functor_code =
  { functor_name : string
  ; header : string
  ; unit_arg : string
  ; body : structure
  }

let functor_definition ?body_code { functor_name; header; body; _ } =
  let body_code = Option.value body_code ~default:(structure_code body) in
  [%string "module %{functor_name} = %{header} -> %{body_code}"]
;;

type application =
  { params : member list
  ; argument_comparison : comparison option
  ; applied : functor_code
  }

(* [helpers] define what [code] uses. [compare_all] goes after the module, with the
   prefix that names its members. *)
type module_code =
  { helpers : string list
  ; code : string
  ; members : member list
  ; compare_all : string -> string list
  }

let value_code ctx gen structure ?(taken = []) ty =
  let same_type =
    List.concat_map
      (function
        | Value member when member.ty = ty -> [ member.name; member.code ]
        | _ -> [])
      structure.defined
  in
  distinct_expr ctx structure.scope gen ty ~taken:(taken @ same_type)
;;

let add_value structure name ty code =
  add structure (let_value name ty code) [ Value { name; ty; code } ]
;;

let add_abstract ctx structure hidden =
  let type_name = fresh ctx "abs" in
  let hide = fresh ctx "hide" in
  let show = fresh ctx "show" in
  let hide_number = fresh ctx "" in
  let show_number = fresh ctx "" in
  let attr = pick ctx [ ""; "[@inline never]" ] in
  add
    structure
    [%string
      "type %{type_name} = %{numbered hidden#Ty} let%{attr} %{hide} (x : %{hidden#Ty}) : \
       %{type_name} = (%{hide_number}, x) let%{attr} %{show} ((number, x) : \
       %{type_name}) : %{numbered hidden#Ty} = (number * %{show_number}, x)"]
    [ Abstract { type_name; hide; show; hidden } ]
;;

let add_exception ctx structure payload =
  let constructor = fresh ctx "Ex" in
  let thrower = fresh ctx "throw" in
  let number = fresh ctx "" in
  add
    structure
    [%string
      "exception %{constructor} of %{numbered payload#Ty} let %{thrower} (payload : \
       %{payload#Ty}) : %{numbered payload#Ty} = raise (%{constructor} (%{number}, \
       payload))"]
    [ Exception { constructor; thrower; payload } ]
;;

let add_class ctx gen structure init =
  let name = fresh ctx "cls" in
  let init_var = fresh ctx "init" in
  let number = fresh ctx "" in
  let env = bind (Objects.capturable structure.scope) init_var init in
  let value = small_expr ctx env gen init in
  add
    structure
    [%string
      "class %{name} (%{init_var} : %{init#Ty}) = object method get : %{numbered \
       init#Ty} = (%{number}, %{value}) end"]
    [ Class { name; init } ]
;;

(* What every functor body starts with: usually a digest of the parameters, so that a
   wrong argument changes a member. *)
let functor_start ctx gen env arg_module params =
  let prefix = arg_module ^ "." in
  (* The body runs again for each application of the functor. *)
  let env = { env with in_fun = true } in
  let start =
    { definitions = []; defined = []; scope = bind_members env prefix params }
  in
  if flip ~p:(if has_values params && !checks_on then 0.9 else 0.) ctx
  then (
    let code = digest ctx env gen params prefix in
    add_value start (fresh ctx "mv") Int code)
  else start
;;

let functor_attribute ctx = pick ctx [ ""; "[@inline never]"; "[@inline]" ]

(* Adds a member with the same type as an existing one but another value. If the
   compiler exchanges two members of different types, the program often crashes.
   Two of the same type just give a wrong result, which the output must show. A
   primitive is repeated if no other one has its type. *)
let rec add_same_type_member ctx gen structure = function
  | Value { ty; code; _ } ->
    let name = fresh ctx "mv" in
    add_value structure name ty (value_code ctx gen structure ~taken:[ code ] ty)
  | Primitive { primitive; param; result; _ } ->
    let same_type other = other.arg = param && other.returns = result in
    let original = { external_name = primitive; arg = param; returns = result } in
    let others = List.filter same_type (primitives result) in
    let member =
      match List.filter (( <> ) original) others with
      | [] -> primitive_member ctx original
      | others -> primitive_member ctx (pick ctx others)
    in
    add structure (declaration member) [ member ]
  | Exception { payload; _ } -> add_exception ctx structure payload
  | Abstract { hidden; _ } -> add_abstract ctx structure hidden
  | Class { init; _ } -> add_class ctx gen structure init
  | Module { members; _ } ->
    let same_type_members = same_type_members ctx gen structure.scope members in
    let name = fresh ctx "Sub" in
    add
      structure
      [%string "module %{name} = %{structure_code same_type_members}"]
      [ Module { name; members = same_type_members.defined } ]
  | Functor { params; result; _ } ->
    let arg_module = fresh ctx "X" in
    let start = functor_start ctx gen structure.scope arg_module (value_members params) in
    let same_type_members = List.fold_left (add_same_type_member ctx gen) start result in
    let name = fresh ctx "Fn" in
    let attr = functor_attribute ctx in
    add
      structure
      [%string
        "module %{name} = functor%{attr} (%{arg_module} : %{signature (value_members \
         params)}) -> %{structure_code same_type_members}"]
      [ Functor { name; params; result = same_type_members.defined } ]

and same_type_members ctx gen scope members =
  List.fold_left
    (add_same_type_member ctx gen)
    { definitions = []; defined = []; scope }
    members
;;

(* Not drawn with [decode], which would rarely pick an unboxed type because most of
   its choices are boxed. *)
let unboxed_number ctx =
  let numbers = if on "numbers" then unboxed_numbers else [ UFloat ] in
  Unboxed (pick ctx numbers)
;;

let rec structure ctx gen level start =
  let extend structure =
    if flip ~p:(if structure.defined = [] then 0. else 0.6) ctx
    then add_same_type_member ctx gen structure (pick ctx structure.defined)
    else choose ctx (items ctx gen level structure)
  in
  let structure = ref start in
  if flip ~p:0.95 ctx
  then ignore @@ repeat ctx 1 3 (fun _ -> structure := extend !structure);
  !structure

and items ctx gen level structure =
  let nested = level > 0 in
  let modules =
    List.filter_map
      (function
        | Module { name; members } -> Some (name, members)
        | _ -> None)
      structure.defined
  in
  let values =
    List.filter_map
      (function
        | Value { name; _ } -> Some name
        | _ -> None)
      structure.defined
  in
  let value_ty () =
    if flip ~p:(if !ox_mode && on "layouts" then 0.5 else 0.) ctx
    then unboxed_number ctx
    else first_order_type ctx
  in
  [ (fun () ->
      let ty = value_ty () in
      let code = value_code ctx gen structure ty in
      add_value structure (fresh ctx "mv") ty code)
  ; (fun () ->
      (* An arrow in the result would count towards the primitive's arity. *)
      let any = first_order_type ctx in
      let member = primitive_member ctx (pick ctx (primitives any)) in
      add structure (declaration member) [ member ])
  ; (fun () -> add_abstract ctx structure (first_order_type ctx))
  ]
  @ gate
      (values <> [])
      [ (fun () ->
          let name = pick ctx values in
          let ty = value_ty () in
          let code = value_code ctx gen structure ty in
          let hides = function
            | Value member -> member.name = name
            | _ -> false
          in
          let vars = List.filter (fun (var, _) -> var <> name) structure.scope.vars in
          add_value
            { structure with
              defined = List.filter (Fun.negate hides) structure.defined
            ; scope = { structure.scope with vars }
            }
            name
            ty
            code)
      ]
  @ gate (on "exns") [ (fun () -> add_exception ctx structure (first_order_type ctx)) ]
  @ gate (on "objects") [ (fun () -> add_class ctx gen structure (first_order_type ctx)) ]
  @ gate
      (modules <> [])
      [ (fun () ->
          let original, members = pick ctx modules in
          let name = fresh ctx "Sub" in
          add
            structure
            [%string "module %{name} = %{original}"]
            [ Module { name; members } ])
      ]
  @ gate
      nested
      [ (fun () ->
          let { helpers; code; members; compare_all } =
            module_expr ctx structure.scope gen level
          in
          let name = fresh ctx "Sub" in
          let structure =
            add
              (define structure helpers)
              [%string "module %{name} = %{code}"]
              [ Module { name; members } ]
          in
          define structure (compare_all (name ^ ".")))
      ; (fun () ->
          let { helpers; code; members; compare_all } =
            module_expr ctx structure.scope gen level
          in
          let structure =
            add (define structure helpers) [%string "include %{code}"] members
          in
          define structure (compare_all ""))
      ]
  @ gate
      (nested && on "functors")
      [ (fun () ->
          let params =
            let first = param ctx [] in
            if flip ctx then [ first; param ctx [ first ] ] else [ first ]
          in
          let applied =
            functor_over
              ctx
              structure.scope
              gen
              level
              ~generative:false
              (value_members params)
          in
          add
            structure
            (functor_definition applied)
            [ Functor
                { name = applied.functor_name; params; result = applied.body.defined }
            ])
      ; (fun () -> include_functor ctx gen level structure)
      ; (fun () -> include_functor ctx gen level structure)
      ; (fun () -> include_functor ctx gen level structure)
      ]

and functor_over ctx env gen level ~generative ?comparison params =
  let functor_name = fresh ctx "Fn" in
  let arg_module = fresh ctx "X" in
  let attr = functor_attribute ctx in
  let start = functor_start ctx gen env arg_module params in
  let compared =
    Option.map (fun comparison -> comparison.compare (arg_module ^ ".")) comparison
  in
  let start = define start (Option.to_list compared) in
  let unit_param, unit_arg = if generative then " ()", " ()" else "", "" in
  { functor_name
  ; header = [%string "functor%{attr} (%{arg_module} : %{signature params})%{unit_param}"]
  ; unit_arg
  ; body = structure ctx gen (level - 1) start
  }

and with_same_type_member ctx gen structure =
  let structure =
    if structure.defined = [] then choose ctx (items ctx gen 0 structure) else structure
  in
  add_same_type_member ctx gen structure (pick ctx structure.defined)

(* Upstream has no [include functor]. There, and in the erased version, the
   structure so far becomes a module of its own, and the functor is applied to
   it. *)
and include_functor ctx gen level structure =
  let structure =
    if flip ~p:0.8 ctx then with_same_type_member ctx gen structure else structure
  in
  let params = coerce ctx structure.defined in
  let generative = flip ctx in
  let comparison = comparison ctx structure.scope gen params in
  let applied =
    functor_over ctx structure.scope gen level ~generative ?comparison params
  in
  let comparisons = Option.to_list comparison in
  let with_functor =
    define
      (record_all (define structure (declare_all comparisons)) comparisons)
      [ functor_definition applied ]
  in
  let base = fresh ctx "Base" in
  let definitions =
    if !erase || not !ox_mode
    then
      [ { names = []
        ; text =
            [%string
              "module %{base} = %{structure_code with_functor} include %{base} include \
               %{applied.functor_name} (%{base})%{applied.unit_arg}"]
        }
      ]
    else
      { names = []; text = [%string "include functor %{applied.functor_name}"] }
      :: with_functor.definitions
  in
  { (add structure "" applied.body.defined) with definitions }

(* A structure or the result of a functor. Up to two signatures follow, so that
   the compiler has to combine two coercions. *)
and module_expr ctx env gen level =
  let base =
    structure ctx gen (level - 1) { definitions = []; defined = []; scope = env }
  in
  let from_functor =
    if flip ~p:(if on "functors" then 0.4 else 0.) ctx
    then (
      let params = coerce ctx base.defined in
      let generative = flip ctx in
      let argument_comparison = comparison ctx env gen params in
      let applied =
        functor_over ctx env gen level ~generative ?comparison:argument_comparison params
      in
      Some { params; argument_comparison; applied })
    else None
  in
  let source =
    match from_functor with
    | Some { applied; _ } -> applied.body
    | None -> base
  in
  let coerce_once (signatures, members) _ =
    if flip ctx
    then (
      let members = coerce ctx members in
      signature members :: signatures, members)
    else signatures, members
  in
  let signatures, members = List.fold_left coerce_once ([], source.defined) [ (); () ] in
  let result_comparison =
    if signatures = [] then None else comparison ctx env gen members
  in
  let result_comparisons = Option.to_list result_comparison in
  let hides_members = signatures <> [] || Option.is_some from_functor in
  let keeps_unused = (not hides_members) || flip ~p:0.9 ctx in
  let closed structure comparisons signatures =
    let structure = record_all structure comparisons in
    if keeps_unused
    then structure_code structure
    else used_structure_code structure signatures
  in
  let result_signatures = signature members :: signatures in
  let helpers, uncoerced =
    match from_functor with
    | None ->
      declare_all result_comparisons, closed base result_comparisons result_signatures
    | Some { params; argument_comparison; applied } ->
      let argument_comparisons = Option.to_list argument_comparison in
      let body_code = closed applied.body result_comparisons result_signatures in
      let argument = closed base argument_comparisons [ signature params ] in
      ( declare_all (result_comparisons @ argument_comparisons)
        @ [ functor_definition ~body_code applied ]
      , [%string "%{applied.functor_name} (%{argument})%{applied.unit_arg}"] )
  in
  { helpers
  ; code =
      List.fold_right
        (fun signature code -> [%string "(%{code} : %{signature})"])
        signatures
        uncoerced
  ; members
  ; compare_all =
      (fun prefix ->
        List.map (fun comparison -> comparison.compare prefix) result_comparisons)
  }
;;

let max_level = 2

let local_module ctx env ty gen =
  let inner = closure env in
  let { helpers; code; members; compare_all } =
    module_expr ctx inner gen (int_in ctx 1 max_level)
  in
  let name = fresh ctx "Mod" in
  let prefix = name ^ "." in
  let body = gen.expr (bind_members env prefix members) ty in
  let body =
    if flip ~p:(if has_values members && !checks_on then 0.9 else 0.) ctx
    then (
      let number = fresh ctx "digest" in
      let code = digest ctx inner gen members prefix in
      let changed = depend_on ctx number ty body in
      [%string "let %{number} = %{code} in %{changed}"])
    else body
  in
  let definitions =
    helpers @ [ [%string "module %{name} = %{code}"] ] @ compare_all prefix
  in
  [%string "(%{String.concat \"\" (List.map in_expression definitions)}%{body})"]
;;

(* The code of a top-level include or module that prints its members' values, and
   the variables that later code can use. *)
let toplevel ctx env gen =
  let { helpers; code; members; compare_all } =
    module_expr ctx env gen (int_in ctx 1 max_level)
  in
  let definition, prefix =
    if flip ctx
    then (
      let name = fresh ctx "Mod" in
      [%string "module %{name} = %{code}"], name ^ ".")
    else "include " ^ code, ""
  in
  let { calls; results } = use_all ctx env gen prefix members in
  let print (var, ty) =
    [%string "let () = print_endline (%{Printer.printer ty} %{var})"]
  in
  let lines =
    helpers @ [ definition ] @ compare_all prefix @ calls @ List.map print results
  in
  ( String.concat "\n" lines ^ "\n"
  , List.filter (fun (_, ty) -> first_order ty || is_num ty) results )
;;

let forms ctx env ty gen =
  gate (on "includes") [ (fun () -> local_module ctx env ty gen) ]
;;
