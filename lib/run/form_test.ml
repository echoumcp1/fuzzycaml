(* --test-form: how often generated programs run a form, and how often their output changes
   if the result of the form is wrong. *)
open Backend
open Exec

type counts =
  { mutable programs : int
  ; mutable rejected : int
  ; mutable stopped : int (* at a time or memory limit, or by a signal *)
  ; mutable ran : int
  ; mutable changed : int (* places whose result was changed *)
  ; mutable visible : int (* changed places that changed the output *)
  }

let no_counts () =
  { programs = 0; rejected = 0; stopped = 0; ran = 0; changed = 0; visible = 0 }
;;

(* Each place needs another compile, so only some places of a program are changed. *)
let max_changed_places = 4

(* At most [count] elements from all parts of the list. *)
let spread count list =
  let length = List.length list in
  List.filteri
    (fun i _ ->
       length <= count || i * count / length <> (i - 1) * count / length || i = 0)
    list
;;

(* Compiles and runs each version of a program with the same backend. *)
let run_versions backend versions =
  let name i = [%string "%{backend.name} version %{i#Int}"] in
  let backends = List.mapi (fun i _ -> { backend with name = name i }) versions in
  let sources =
    List.map2 (fun (b : backend) source -> b.name, source) backends versions
  in
  run_all ~source_for:(fun b _ -> List.assoc b.name sources) backends ""
;;

(* The added code allocates, which changes the numbers in the lines of zero_alloc tests. *)
let output result =
  match observable result with
  | `Compile_error -> `Compile_error
  | `Ran (status, out) ->
    let is_failure = String.starts_with ~prefix:Markers.failure in
    let lines = String.split_on_char '\n' out in
    `Ran (status, List.filter (Fun.negate is_failure) lines)
;;

let test_program counts backend source =
  let source = Markers.without_wrappers source in
  let version code = Prelude.prune code in
  counts.programs <- counts.programs + 1;
  match run_versions backend [ version (Places.telling source) ] with
  | [ (Compile_error _ as result) ] when Check.finished result ->
    counts.rejected <- counts.rejected + 1;
    Check.save
      [ backend ]
      (Markers.strip Places.place source)
      "rejected"
      counts.rejected
      "";
    print_endline (report [ backend ] [ result ])
  | [ (Ran (Exited _, _, err) as correct) ] ->
    let places = Places.that_ran err in
    if places <> [] then counts.ran <- counts.ran + 1;
    let changed = spread max_changed_places (List.filter Places.can_change places) in
    List.map (fun place -> version (Places.with_changed_result source place)) changed
    |> run_versions backend
    |> List.iter2
         (fun place result ->
            match result with
            | Compile_error _ when Check.finished result ->
              failwith
                [%string
                  "--test-form: cannot change %{place}: %{report [ backend ] [ result ]}"]
            | Ran (Exited _, _, err) when Places.has_changed err ->
              counts.changed <- counts.changed + 1;
              if output result <> output correct then counts.visible <- counts.visible + 1
            | Compile_error _ | Ran _ -> ())
         changed
  | _ -> counts.stopped <- counts.stopped + 1
;;

let show mode form { programs; rejected; stopped; ran; changed; visible } =
  Printf.printf
    "%s: %d programs, %d rejected, %d stopped early, %d ran the form\n"
    mode
    programs
    rejected
    stopped
    ran;
  if changed > 0
  then
    Printf.printf
      "%s: the output changed for %d of %d wrong results (%d%%)\n"
      mode
      visible
      changed
      (100 * visible / changed)
  else if ran > 0
  then
    Printf.printf
      "%s: this test could not make a result of %s wrong, so check by hand that the \
       output would show it\n"
      mode
      form;
  flush stdout
;;
