open Ty
open Ctx
open Gen_ty
open Config

(* What generated code can use at a point in the program. *)
type env =
  { vars : (string * ty) list
  ; locals : (string * ty) list
    (* Stack-allocated values, which are only matched on or have an immediate
         field read, so none escapes its region. *)
  ; in_try : bool (* whether a handler for [Exit] is around *)
  ; escapes : bool (* whether the top-level binding handles [Exit] *)
  ; handled_effects : effect_decl list
  ; mutables : (string * ty) list (* [let mutable]s, which no closure can use *)
  ; in_fun : bool (* inside a function that may run more than once, or later *)
  }

let bind env var ty = { env with vars = (var, ty) :: env.vars }
let bind_all env vars = List.fold_left (fun env (var, ty) -> bind env var ty) env vars
let bind_local env var ty = { env with locals = (var, ty) :: env.locals }
let closure env = { env with locals = []; mutables = []; in_fun = true }

(* For the operands of a call that runs where it is written. With the order
   feature they may tick, trace and use what is around the call, since every
   backend evaluates them in the same order. *)
let operand_env env = if on "order" then env else closure env

(* For the body of a function that one call runs, where that call is written. *)
let called_once env =
  if on "order" then { (closure env) with in_fun = env.in_fun } else closure env
;;

(* Whether running [code] earlier or later than its neighbours can change the
   output. Only code with one of these words does something visible: the others
   that raise catch what they raise, and [ticks] commutes. *)
let shows_order code =
  on "order" && List.exists (Text.mentions code) [ "trace"; "raise"; "perform"; "force" ]
;;

(* A closure that escapes may run outside the try blocks and handlers around it. *)
let escape env =
  { (closure env) with handled_effects = []; in_try = false; escapes = false }
;;

(* A lazy must not perform an effect, as that could leave it unfinished. *)
let lazy_body env = { (escape env) with in_try = env.in_try; escapes = env.escapes }

(* Code that cannot raise, perform, tick, or use a local or a mutable, so that
   evaluating it anywhere does not change the output. Generated code only
   mutates values it creates. A lazy from outside is left out, since forcing it
   can raise or tick, and earlier than the program would. *)
let without_lazies vars =
  List.filter (fun (var, _) -> not (String.starts_with ~prefix:"(Lazy.force " var)) vars
;;

let pure env =
  { vars = without_lazies env.vars
  ; locals = []
  ; mutables = []
  ; in_try = false
  ; escapes = false
  ; handled_effects = []
  ; in_fun = true
  }
;;

(* Whether a raise of [Exit] here can skip code, so the order of side effects is
   visible. *)
let handles_exit env = env.in_try || env.escapes

let immediate = function
  | Int | Bool -> true
  | _ -> false
;;

(* Usually a type found by [extract] in a variable in scope, so that eliminators
   use computed values rather than literals. *)
let candidates ctx env extract =
  let all = env.vars @ env.locals in
  let found vars = List.filter_map (fun (_, ty) -> extract ty) vars in
  match found (unused ctx all) with
  | [] -> found all
  | found -> found
;;

(* Extractors for [candidates]. *)
let some_ty ty = Some ty

let lists = function
  | List _ as ty -> Some ty
  | _ -> None
;;

let first_order_ty ty = if first_order ty then Some ty else None

let elem_of = function
  | List elem_ty -> elem_ty
  | _ -> invalid_arg "elem_of"
;;

(* The expression generators one level down. [leaf] only draws a variable or a literal;
   [of_shape] draws the type too; [scrutinee] may return a local, and says whether it
   did. *)
type gen =
  { expr : env -> ty -> string
  ; leaf : env -> ty -> string
  ; of_shape : ?candidates:ty list -> ?p:float -> env -> shape -> ty * string
  ; scrutinee :
      ?candidates:ty list
      -> ?alt:(ty -> (unit -> string) option)
      -> env
      -> shape
      -> ty * string * bool
  }

(* Since generated code only mutates values it creates, a record that a form
   writes to is a new one. *)
let fresh_record ctx env gen decl =
  match ctx.decls.(decl) with
  | Record fields ->
    [%string "({ %{Literal.record_values ctx (gen.expr env) fields} } : t%{decl#Int})"]
  | URecord _ | Variant _ -> invalid_arg "fresh_record"
;;

let mutable_records ctx =
  List.filter_map
    (fun (decl, decl_def) ->
       match decl_def with
       | Record fields ->
         (match List.filter (fun (field : record_field) -> field.is_mutable) fields with
          | [] -> None
          | mutable_fields -> Some (decl, mutable_fields))
       | URecord _ | Variant _ -> None)
    (indexed_decls ctx)
;;
