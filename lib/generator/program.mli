(** [program ~ox ~effect_syntax tc] is the source of a complete program that
    prints its values; with [~ox:true] it also uses OxCaml-only features, and
    with [~effect_syntax:true] OCaml 5.3's effect handler syntax. *)
val program : ox:bool -> effect_syntax:bool -> Hegel.test_case -> string

(** A line at which a program splits into modules. *)
val module_boundary : string

(** [erased ~ox ~effect_syntax tc] is the program just generated from [tc],
    without OxCaml syntax, neutral wrappers or optimization hints. Its
    zero_alloc tests keep their functions and printed results, without the
    annotation or the allocation check. *)
val erased : ox:bool -> effect_syntax:bool -> Hegel.test_case -> string

(** The definitions of the number conversions that the code generated so far uses. *)
val conversion_definitions : unit -> string

(** Hegel's checks for programs that are large or slow to generate, and for a test that
    skips many of them, as --forms does. *)
val health_checks_off : Hegel.Settings.health_check list
