open Backend

(* Flags that must not change a program's meaning, mostly off by default. The
   toggles backend draws a few per program. The DWARF check turns SSA validation
   off, because that validation rejects correct code under OxCaml's own DWARF. *)
let ox_toggles =
  [ "-cfg-merge-blocks"
  ; "-reorder-blocks-random 7"
  ; "-vectorize"
  ; "-g"
  ; "-g -gdwarf-may-alter-codegen"
  ; "-dcfg-invariants"
  ; "-debug-long-frames-threshold 0"
  ; "-function-layout source"
  ; "-no-cfg-prologue-shrink-wrap"
  ; "-cfg-prologue-shrink-wrap-threshold 1"
  ; "-no-cfg-value-propagation"
  ; "-no-cfg-peephole-optimize"
  ; "-cfg-stack-checks-threshold 0"
  ; "-caml-apply-inline-fast-path"
  ; "-flambda2-advanced-meet"
  ; "-no-flambda2-join-points"
  ; "-no-flambda2-unbox-along-intra-function-control-flow"
  ; "-flambda2-expert-max-unboxing-depth 0"
  ; "-flambda2-expert-cmm-safe-subst"
  ; "-flambda2-expert-phantom-lets"
  ; "-flambda2-backend-cse-at-toplevel"
  ; "-flambda2-inline-max-depth 0"
  ; "-flambda2-inline-threshold 1000 -flambda2-inline-max-depth 6"
  ; "-flambda2-cse-depth 0"
  ; "-flambda2-join-depth 0"
  ; "-regalloc irc"
  ; "-regalloc ls"
  ; "-regalloc gi"
  ; "-regalloc-linscan-threshold 0"
  ; "-runtime-variant d"
  ; "-flambda2-reaper"
  ; "-use-ssa"
  ; "-flambda2-result-types-all-functions"
  ; "-flambda2-expert-can-inline-recursive-functions"
  ; "-flambda2-join-algorithm n-way"
  ; "-experimental-universe ai-reviewed"
  ; "-cfg-block-layout"
  ; "-cfg-copy-propagation"
  ; "-use-ssa -no-ssa-validate"
  ; "-use-ssa -no-ssa-simplify"
  ; "-dbranch-relaxation-max-displacement 16"
  ; "-dbranch-relaxation-max-displacement 1024"
  ; "-verify-binary-emitter"
  ; "-no-flambda2-simplify-stubs"
  ; "-g -gdwarf-may-alter-codegen -gdwarf-may-alter-codegen-experimental"
  ; "-flambda2-debug-concrete-types-only-on-canonicals"
  ; "-X flambda2-meet-strategy=hybrid"
  ; "-cfg-eliminate-dead-code-validate"
  ; "-no-ssa-validate -gdwarf-pedantic -g -gno-upstream-dwarf"
  ; "-dflambda-heavy-invariants"
  ; "-test-optimizations"
  ; "-regalloc-param SPLIT_REMATERIALIZE:on"
  ; "-regalloc-param SPLIT_LIVE_RANGES:off"
  ; "-regalloc-param SPLIT_AROUND_LOOPS:off"
  ; "-regalloc-param SPLIT_MORE_DESTR_POINTS:on"
  ; "-regalloc-param STACK_SLOTS_THRESHOLD:0"
  ; "-regalloc irc -regalloc-param IRC_SPILLING_HEURISTICS:hierarchical_uses"
  ; "-regalloc irc -regalloc-param IRC_INTERF_THRESHOLD:0"
  ; "-regalloc gi -regalloc-param GI_SELECTION_HEURISTICS:best_fit"
  ; "-regalloc gi -regalloc-param GI_SELECTION_HEURISTICS:worst_fit"
  ; "-regalloc gi -regalloc-param GI_SPILLING_HEURISTICS:hierarchical_uses"
  ; "-regalloc-validate"
  ; "-cfg-value-propagation-flow"
  ; "-cfg-value-propagation-float"
  ; "-cfg-prologue-validate"
  ; "-use-ssa -no-ssa-sink"
  ; "-safer-matching"
  ; "-opaque"
  ; "-flambda2-expert-fallback-inlining-heuristic"
  ; "-flambda2-speculative-inlining-track-lifted-constants"
  ; "-no-flambda2-speculative-inlining-only-if-arguments-useful"
  ; "-flambda2-inline-max-rec-depth 2"
  ]
;;

(* The heavy flambda invariants can take ten times as long as the compile they
   check, and several rounds of inlining can take minutes and more than 2GB, so
   a timeout or running out of memory under them does not count as a bug. *)
let slow_to_compile b =
  List.exists
    (fun flag -> List.mem flag b.argv)
    [ "-dflambda-heavy-invariants"; "-rounds" ]
;;

(* The flags that the toggles backend of an upstream compiler draws. Programs do not
   rely on bounds checks, so -unsafe must not change them. *)
let upstream_toggles =
  [ "-linscan"
  ; "-unsafe"
  ; "-g"
  ; "-compact"
  ; "-no-float-const-prop"
  ; "-no-insn-sched"
  ; "-nodynlink"
  ; "-opaque"
  ; "-safer-matching"
  ; "-match-context-rows 1"
  ; "-runtime-variant d"
  ]
;;

(* Compilers without flambda accept these flags and ignore them. *)
let flambda_toggles =
  [ "-unbox-closures"
  ; "-unbox-closures-factor 1"
  ; "-remove-unused-arguments"
  ; "-no-unbox-free-vars-of-closures"
  ; "-no-unbox-specialised-args"
  ; "-inline-max-depth 3"
  ; "-inline-max-unroll 2"
  ; "-inline-toplevel 1000"
  ; "-inline-branch-factor 0"
  ; "-inline-call-cost 100"
  ; "-inline-lifting-benefit 0"
  ]
;;

(* Only drawn when the reaper runs, which they configure. *)
let reaper_toggles =
  [ "-reaper-local-fields"
  ; "-no-reaper-unbox"
  ; "-reaper-max-unbox-size 1"
  ; "-no-reaper-change-calling-conventions"
  ; "-lto-support"
  ]
;;

(* Only drawn with match-in-match, each with its own chance. The threshold lets it copy more
   code. The lifting budget limits how many parameters it may add in one function. A budget
   of 5 is soon used up, which turns off about half of the copies, so it is rare. The last
   flag keeps bindings that only a debugger reads, and match-in-match has to copy them too. *)
let match_in_match_toggles =
  [ "-flambda2-expert-cont-specialization-threshold 1000", 0.3
  ; "-flambda2-expert-cont-lifting-budget 5", 0.08
  ; "-flambda2-expert-phantom-lets -g", 0.3
  ]
;;

(* The flags that together push flambda2 hardest. Some programs get all of them
   at -O4, each drawn, -O4 too, so that shrinking can turn it off. *)
let aggressive_toggles =
  [ "-flambda2-result-types-all-functions"
  ; "-flambda2-expert-can-inline-recursive-functions"
  ; "-flambda2-match-in-match"
  ; "-flambda2-join-algorithm n-way"
  ; "-experimental-universe ai-reviewed"
  ; "-caml-apply-inline-fast-path"
  ]
;;

(* Each compiler only gets the flags its -help lists, since newer versions add
   flags. *)
let help = Hashtbl.create 4

let supports compiler toggle =
  let text =
    match Hashtbl.find_opt help compiler with
    | Some help_text -> help_text
    | None ->
      let help_text = Option.value ~default:"" (read_process [| compiler; "-help" |]) in
      Hashtbl.add help compiler help_text;
      help_text
  in
  Text.contains text ("  " ^ List.hd (String.split_on_char ' ' toggle) ^ " ")
;;

let unsupported compiler =
  List.filter
    (fun toggle -> not (supports compiler toggle))
    (ox_toggles @ reaper_toggles @ List.map fst match_in_match_toggles)
;;

let with_flags b flags =
  { b with
    name = [%string {|%{b.name} %{String.concat " " flags}|}]
  ; argv = b.argv @ flags
  }
;;

let with_upstream_toggles tc b =
  let flambda = List.mem "-dflambda-invariants" b.argv in
  let level = if flambda then Draw.pick tc [ "-O3"; ""; "-O2"; "-Oclassic" ] else "" in
  let inline = Draw.pick tc [ ""; "-inline 0"; "-inline 200"; "-inline 1000" ] in
  let picked =
    List.filter
      (fun toggle -> supports (compiler b) toggle && Draw.bool ~p:0.25 tc)
      (upstream_toggles @ if flambda then flambda_toggles else [])
  in
  (* Several rounds can take minutes to compile, so they are rare. *)
  let rounds = if flambda && Draw.bool ~p:0.08 tc then "-rounds 4" else "" in
  level :: inline :: rounds :: picked
  |> List.concat_map (Text.split_nonempty ' ')
  |> with_flags b
;;

let with_ox_toggles tc backends =
  let levels = [ "-O3"; ""; "-O2"; "-Oclassic"; "-O4" ] in
  let level = Draw.pick tc levels in
  let picked = List.filter (fun _ -> Draw.bool ~p:0.08 tc) ox_toggles in
  let aggressive = Draw.bool ~p:0.2 tc in
  let level = if aggressive && Draw.bool ~p:0.9 tc then "-O4" else level in
  let picked =
    if aggressive
    then
      picked
      @ List.filter
          (fun toggle -> Draw.bool ~p:0.9 tc && not (List.mem toggle picked))
          aggressive_toggles
    else picked
  in
  let match_in_match = "-flambda2-match-in-match" in
  let copies_matches = Draw.bool ~p:0.3 tc in
  let picked =
    if copies_matches && not (List.mem match_in_match picked)
    then match_in_match :: picked
    else picked
  in
  (* Below -O2, flambda2 does not combine what it knows about the paths that meet, so
     match-in-match does nothing. *)
  let level =
    if copies_matches && List.mem level [ ""; "-Oclassic" ] && Draw.bool ~p:0.9 tc
    then "-O3"
    else level
  in
  let picked =
    if List.mem match_in_match picked
    then
      picked
      @ List.filter_map
          (fun (toggle, p) -> if Draw.bool ~p tc then Some toggle else None)
          match_in_match_toggles
    else picked
  in
  let picked =
    if level = "-O4" || List.mem "-flambda2-reaper" picked
    then picked @ List.filter (fun _ -> Draw.bool ~p:0.25 tc) reaper_toggles
    else picked
  in
  List.map
    (fun b ->
       if toggles b
       then (
         let picked = List.filter (supports (compiler b)) picked in
         let flags = List.concat_map (Text.split_nonempty ' ') (level :: picked) in
         let reaper = List.mem "-flambda2-reaper" flags || List.mem "-O4" flags in
         let rejected =
           if reaper then rejected_flags (compiler b) reaper_probes else []
         in
         let flags = List.filter (fun flag -> not (List.mem flag rejected)) flags in
         let b = List.fold_left (fun b flag -> without_flag flag b) b rejected in
         with_flags b flags)
       else b)
    backends
;;

let with_toggles ~ox tc backends =
  if ox
  then with_ox_toggles tc backends
  else List.map (fun b -> if toggles b then with_upstream_toggles tc b else b) backends
;;
