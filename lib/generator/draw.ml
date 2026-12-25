open Hegel

type draw =
  | Int_draw of int
  | Float_draw of float

(* In props mode, the draws of the program being generated, so it can be
   generated again with the same choices. *)
let recorded = ref []
let to_replay = ref None
let replaying () = Option.is_some !to_replay

(* Hegel's records list the choices of a program without saying where the generator made
   them. While records are on, each choice is named after the function and line that drew
   it, and a note in the record lists the names in the same order as the choices. *)
let observing = Option.is_some (Sys.getenv_opt "HEGEL_OBSERVABILITY")
let choice_names : string list ref = ref []

let call_site () =
  let in_generator slot =
    match Printexc.Slot.location slot, Printexc.Slot.name slot with
    | Some { filename; line_number; _ }, Some name
      when String.starts_with ~prefix:"lib/" filename
           && not (List.mem (Filename.basename filename) [ "draw.ml"; "ctx.ml" ]) ->
      Some [%string "%{name}:%{line_number#Int}"]
    | _ -> None
  in
  Printexc.get_callstack 30
  |> Printexc.backtrace_slots
  |> Option.fold ~none:[] ~some:Array.to_list
  |> List.find_map in_generator
  |> Option.value ~default:"unknown"
;;

let new_choice draw =
  if observing then choice_names := call_site () :: !choice_names;
  draw ()
;;

let naming_choices tc generate =
  choice_names := [];
  let generated = generate () in
  if observing then note tc ("choices: " ^ String.concat " " (List.rev !choice_names));
  generated
;;

let captured = ref []

(* What [generate] makes, with its draws. To see if two values are equal, compare the draws: the
   text can differ when the program is generated again without OxCaml's syntax. *)
let with_draws generate =
  let outer = !captured in
  captured := [];
  let generated = generate () in
  let draws = !captured in
  captured := draws @ outer;
  generated, draws
;;

let next_replayed () =
  match !to_replay with
  | Some (value :: rest) ->
    to_replay := Some rest;
    Some value
  | Some [] -> failwith "Draw: replay ran out of draws"
  | None -> None
;;

let replayable_int draw =
  match next_replayed () with
  | Some (Int_draw value as drawn) ->
    captured := drawn :: !captured;
    value
  | Some (Float_draw _) -> failwith "Draw: replayed a float as an int"
  | None ->
    let value = new_choice draw in
    captured := Int_draw value :: !captured;
    if !Config.props then recorded := Int_draw value :: !recorded;
    value
;;

let int tc lo hi =
  replayable_int (fun () -> draw_silent tc (integers ~min_value:lo ~max_value:hi ()))
;;

let pick tc l = List.nth l (int tc 0 (List.length l - 1))

let bool ?p tc =
  replayable_int (fun () -> Bool.to_int (draw_silent tc (booleans ?p ()))) = 1
;;

let unbounded tc = replayable_int (fun () -> draw_silent tc (integers ()))

let float tc generator =
  match next_replayed () with
  | Some (Float_draw value as drawn) ->
    captured := drawn :: !captured;
    value
  | Some (Int_draw _) -> failwith "Draw: replayed an int as a float"
  | None ->
    let value = new_choice (fun () -> draw_silent tc generator) in
    captured := Float_draw value :: !captured;
    if !Config.props then recorded := Float_draw value :: !recorded;
    value
;;

let replay f =
  to_replay := Some (List.rev !recorded);
  Fun.protect ~finally:(fun () -> to_replay := None) f
;;
