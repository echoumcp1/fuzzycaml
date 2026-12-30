(* In props mode, which version of the generated program a backend compiles:
   the original, the erased program checked to use no extensions and compiled
   with few optimizations, the variant with neutral wrappers, or the original
   with the regions it never evaluates replaced. *)
type version =
  | Original
  | Erased
  | Variant
  | Emi

(* [heap] is added to OCAMLRUNPARAM when the program runs. *)
type backend =
  { name : string
  ; argv : string list
  ; version : version
  ; heap : string
  }

let no_warnings = [ "-w"; "-a"; "-alert"; "-all" ]
let compiler b = List.hd b.argv
let is_toplevel b = Filename.basename (compiler b) = "ocaml"
let toggles b = Text.contains b.name "-toggles"

let rec has_debug_runtime = function
  | "-runtime-variant" :: "d" :: _ -> true
  | _ :: rest -> has_debug_runtime rest
  | [] -> false
;;

let debug_runtime b = has_debug_runtime b.argv

let rec without_debug_runtime = function
  | "-runtime-variant" :: "d" :: rest -> without_debug_runtime rest
  | arg :: rest -> arg :: without_debug_runtime rest
  | [] -> []
;;

let without_flag flag b = { b with argv = List.filter (( <> ) flag) b.argv }

let read_process cmd =
  let ic = Unix.open_process_args_in cmd.(0) cmd in
  let out = In_channel.input_all ic in
  match Unix.close_process_in ic with
  | WEXITED 0 -> Some (String.trim out)
  | _ -> None
;;

let switch_bin switch =
  read_process [| "opam"; "var"; "--switch"; switch; "bin" |]
  |> Option.map (fun bin -> switch, bin)
;;

(* NEON builtins compile to instructions, but the object file still names
   their symbols, so the linker needs empty definitions. Built once. *)
let neon_stub_definitions symbols =
  String.concat "" (List.map (Printf.sprintf "void %s(void) {}\n") symbols)
;;

let neon_stubs =
  lazy
    (let dir = Filename.temp_dir "fuzzycaml" "neon" in
     let c = Filename.concat dir "neon_stubs.c" in
     let o = Filename.concat dir "neon_stubs.o" in
     Files.write_file c (neon_stub_definitions (Neon.symbols ()));
     if Sys.command (Filename.quote_command "cc" [ "-c"; c; "-o"; o ]) <> 0
     then failwith "could not compile the NEON stubs";
     o)
;;

let discover ~ox =
  let switches =
    match read_process [| "opam"; "switch"; "list"; "-s" |] with
    | Some out -> Text.split_nonempty '\n' out
    | None -> []
  in
  let switches =
    match Sys.getenv_opt "FUZZYCAML_SWITCHES" with
    | None -> switches
    | Some only ->
      List.filter (fun s -> List.mem s switches) (String.split_on_char ',' only)
  in
  List.filter_map switch_bin switches
  |> List.concat_map (fun (switch, bin) ->
    let ocamlopt = Filename.concat bin "ocamlopt" in
    let ocamlc = Filename.concat bin "ocamlc" in
    if not (Sys.file_exists ocamlopt)
    then []
    else (
      let config var = read_process [| ocamlopt; "-config-var"; var |] in
      let flambda2 = config "flambda2" = Some "true" in
      let flambda = config "flambda" = Some "true" || flambda2 in
      let neon = ox && flambda2 && config "architecture" = Some "arm64" in
      if neon then Config.neon := true;
      let libs ext =
        if ox
        then
          (if neon then [ "-extension"; "simd_beta" ] else [])
          @ [ "-extension"
            ; "comprehensions"
            ; "-I"
            ; "+stdlib_stable"
            ; "-I"
            ; "+stdlib_upstream_compatible"
            ; "stdlib_stable" ^ ext
            ; "stdlib_upstream_compatible" ^ ext
            ]
        else []
      in
      let nat flags =
        (ocamlopt
         :: "-dcmm-invariants"
         :: (if flambda then [ "-dflambda-invariants" ] else []))
        @ libs ".cmxa"
        @ (if neon then [ Lazy.force neon_stubs ] else [])
        @ flags
      in
      let opt suffix flags =
        { name = [%string "%{switch}/ocamlopt%{suffix}"]
        ; argv = nat flags
        ; version = Original
        ; heap = ""
        }
      in
      let byte =
        { name = [%string "%{switch}/ocamlc"]
        ; argv = (ocamlc :: libs ".cma") @ [ "-runtime-variant"; "d" ]
        ; version = Original
        ; heap = ""
        }
      in
      let toplevel =
        { name = [%string "%{switch}/ocaml"]
        ; argv = Filename.concat bin "ocaml" :: libs ".cma"
        ; version = Original
        ; heap = ""
        }
      in
      if ox
      then
        if not flambda2
        then []
        else
          [ byte
          ; opt "-Oclassic" [ "-Oclassic" ]
          ; opt "" []
          ; opt "-O3" [ "-O3" ]
          ; opt "-toggles" []
          ; toplevel
          ]
      else if flambda2
      then []
      else
        [ byte; opt "" []; opt "-linscan" [ "-linscan" ]; toplevel ]
        @
        if flambda
        then
          [ opt "-O3" [ "-O3" ]
          ; opt "-Oclassic" [ "-Oclassic" ]
          ; opt "-O3-linscan" [ "-O3"; "-linscan" ]
          ; opt
              "-O3-aggressive"
              [ "-O3"
              ; "-unbox-closures"
              ; "-inline"
              ; "1000"
              ; "-rounds"
              ; "4"
              ; "-inline-max-depth"
              ; "3"
              ; "-remove-unused-arguments"
              ; "-unsafe"
              ; "-runtime-variant"
              ; "d"
              ]
          ]
        else
          (* Programs do not rely on bounds checks. *)
          [ opt "-unsafe-inline" [ "-unsafe"; "-inline"; "1000"; "-runtime-variant"; "d" ]
          ; opt "-compact" [ "-compact"; "-no-float-const-prop"; "-no-insn-sched" ]
          ; opt "-inline-g" [ "-inline"; "200"; "-g" ]
          ]))
;;

let extra () =
  match Sys.getenv_opt "FUZZYCAML_EXTRA" with
  | None -> []
  | Some spec ->
    Text.split_nonempty ';' spec
    |> List.map (fun entry ->
      match String.index_opt entry '=' with
      | None -> failwith ("FUZZYCAML_EXTRA: expected name=command, got " ^ entry)
      | Some i ->
        { name = String.sub entry 0 i
        ; argv =
            Text.split_nonempty
              ' '
              (String.sub entry (i + 1) (String.length entry - i - 1))
        ; version = Original
        ; heap = ""
        })
;;

let effect_syntax backends =
  List.for_all
    (fun b ->
       match read_process [| compiler b; "-vnum" |] with
       | Some v ->
         (match String.split_on_char '.' (String.trim v) with
          | major :: minor :: _ -> (int_of_string major, int_of_string minor) >= (5, 3)
          | _ -> false)
       | None -> false)
    backends
;;

let is_bytecode b =
  is_toplevel b || String.starts_with ~prefix:"ocamlc" (Filename.basename (compiler b))
;;

(* Features newer compilers add, each with a program that uses it. *)
type probe =
  { feature : string
  ; source : string
  ; ox_syntax : bool
  }

let probes =
  [ { feature = "atomic_loc"
    ; source =
        "type r = { mutable a : int [@atomic] }\n\
         let f r = Atomic.Loc.fetch_and_add [%atomic.loc r.a] 1"
    ; ox_syntax = false
    }
  ; { feature = "atomic_array"
    ; source = "let f () = Atomic.Array.fetch_and_add (Atomic.Array.make 4 0) 1 2"
    ; ox_syntax = false
    }
  ; { feature = "float16"; source = "let kind = Bigarray.float16"; ox_syntax = false }
  ; { feature = "popcount"
    ; source = "let f x = Int.popcount x + Int.leading_zeros x + Int.trailing_zeros x"
    ; ox_syntax = false
    }
  ; { feature = "address_sigil"
    ; source = "let f p = match p with &^ (x : int) -> x"
    ; ox_syntax = true
    }
  ; { feature = "address_keyword"
    ; source = "let f p = match p with addr_ (x : int) -> x"
    ; ox_syntax = true
    }
  ; { feature = "unboxed_elements"
    ; source = "let r = ref [ Some #1. ]\nlet f ?(o = #1.) () = o, 0"
    ; ox_syntax = true
    }
  ]
;;

(* The probes that the ocamlc next to every backend's compiler accepts. An
   upstream compiler only builds erased programs, so it is not asked about
   OxCaml syntax. *)
let compiles compiler flags source =
  Files.with_temp_dir "probe"
  @@ fun dir ->
  let file = Filename.concat dir "probe.ml" in
  Files.write_file file source;
  Sys.command
    (Filename.quote_command
       ~stdout:"/dev/null"
       ~stderr:"/dev/null"
       compiler
       (flags @ no_warnings @ [ "-c"; file ]))
  = 0
;;

let probe backends =
  let bins =
    List.sort_uniq compare (List.map (fun b -> Filename.dirname (compiler b)) backends)
  in
  let compiles source bin = compiles (Filename.concat bin "ocamlc") [] source in
  let ox_bins = List.filter (compiles "let x = #1.") bins in
  let has_flambda bin =
    match read_process [| Filename.concat bin "ocamlopt"; "-config" |] with
    | None -> false
    | Some config ->
      List.exists (Text.contains config) [ "flambda: true"; "flambda2: true" ]
  in
  (if List.for_all has_flambda bins then [ "ordered_reads" ] else [])
  @ List.filter_map
      (fun probe ->
         if
           List.for_all
             (compiles probe.source)
             (if probe.ox_syntax then ox_bins else bins)
         then Some probe.feature
         else None)
      probes
;;

(* Some OxCaml compilers reject correct programs when they are given [flag]. Each
   [source] is such a program, so a compiler that accepts it can keep the flag. *)
type flag_probe =
  { flag : string
  ; with_flags : string list
  ; source : string
  }

let unboxed_returns =
  { flag = "-dcmm-invariants"
  ; with_flags = []
  ; source =
      "let[@inline never] swap x y = #(y, x)\n\
       let swapped x = let #(a, b) = swap x (x + 1) in a - b\n\
       let[@inline never] nothing (_ : int) : unit# = #()\n\
       let one x = match nothing x with #() -> 1"
  }
;;

let reaper_probes =
  let local_module =
    "let () = let module M = struct let f a = a + 1 end in print_int (M.f 1)"
  in
  [ { flag = "-dcmm-invariants"
    ; with_flags = [ "-O3"; "-flambda2-reaper" ]
    ; source =
        "let v = if (let[@inline never] rec go n = if n <= 0 then false else go (n - 1) \
         in go 1) then 0 else 0\n\
         let () = print_int v"
    }
  ; { flag = "-flambda2-expert-phantom-lets"
    ; with_flags = [ "-O4"; "-g" ]
    ; source = local_module
    }
  ; { flag = "-gdwarf-may-alter-codegen-experimental"
    ; with_flags = [ "-O4"; "-g"; "-gdwarf-may-alter-codegen" ]
    ; source = local_module
    }
  ]
;;

let accepts =
  let known = Hashtbl.create 8 in
  fun compiler probe ->
    match Hashtbl.find_opt known (compiler, probe) with
    | Some accepted -> accepted
    | None ->
      let accepted = compiles compiler (probe.flag :: probe.with_flags) probe.source in
      Hashtbl.add known (compiler, probe) accepted;
      accepted
;;

let rejected_flags compiler probes =
  List.filter (fun probe -> not (accepts compiler probe)) probes
  |> List.map (fun probe -> probe.flag)
;;
