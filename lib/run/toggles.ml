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
  ; "-no-cfg-eliminate-dead-trap-handlers"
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
  ; "-flambda2-match-in-match"
  ; "-flambda2-join-algorithm n-way"
  ; "-experimental-optimizations"
  ; "-cfg-block-layout"
  ; "-cfg-copy-propagation"
  ; "-use-ssa -no-ssa-validate"
  ; "-use-ssa -no-ssa-simplify"
  ; "-dbranch-relaxation-max-displacement 16"
  ; "-dbranch-relaxation-max-displacement 1024"
  ; "-verify-binary-emitter"
  ; "-flambda2-expert-cont-specialization-threshold 1000"
  ; "-no-flambda2-simplify-stubs"
  ; "-g -gdwarf-may-alter-codegen -gdwarf-may-alter-codegen-experimental"
  ; "-flambda2-debug-concrete-types-only-on-canonicals"
  ; "-X flambda2-meet-strategy=hybrid"
  ; "-cfg-eliminate-dead-code-validate"
  ; "-no-ssa-validate -gdwarf-pedantic -g -gno-upstream-dwarf"
  ; "-flambda2-kind-checks"
  ; "-dflambda-heavy-invariants"
  ]
;;

(* The heavy flambda invariants can take ten times as long as the compile they
   check, so a timeout under them does not count as a hang. *)
let slow_to_compile b = List.mem "-dflambda-heavy-invariants" b.argv

(* Only drawn when the reaper runs, which they configure. *)
let reaper_toggles =
  [ "-reaper-preserve-direct-calls never"
  ; "-reaper-preserve-direct-calls always"
  ; "-reaper-preserve-direct-calls zero-alloc"
  ; "-reaper-preserve-direct-calls auto"
  ; "-reaper-local-fields"
  ; "-no-reaper-unbox"
  ; "-reaper-max-unbox-size 1"
  ; "-no-reaper-change-calling-conventions"
  ; "-lto-support"
  ]
;;

(* The flags that together push flambda2 hardest. Some programs get all of them
   at -O4, each drawn, -O4 too, so that shrinking can turn it off. *)
let aggressive_toggles =
  [ "-flambda2-result-types-all-functions"
  ; "-flambda2-expert-can-inline-recursive-functions"
  ; "-flambda2-match-in-match"
  ; "-flambda2-join-algorithm n-way"
  ; "-experimental-optimizations"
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
  List.filter (fun toggle -> not (supports compiler toggle)) (ox_toggles @ reaper_toggles)
;;

let with_toggles tc backends =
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
         (* The reaper with phantom lets leaves dangling symbols, so they are
            never combined; experimental DWARF codegen turns phantom lets on.
            The reaper (also on at -O4) makes -dcmm-invariants and
            -dcfg-invariants reject correct programs, so both checks are
            dropped with it. *)
         let drop banned l =
           if reaper then List.filter (fun f -> not (List.mem f banned)) l else l
         in
         let flags =
           drop
             [ "-flambda2-expert-phantom-lets"
             ; "-gdwarf-may-alter-codegen-experimental"
             ; "-dcfg-invariants"
             ]
             flags
         in
         let b = if reaper then without_flag "-dcmm-invariants" b else b in
         { b with
           name = [%string {|%{b.name} %{String.concat " " flags}|}]
         ; argv = b.argv @ flags
         })
       else b)
    backends
;;
