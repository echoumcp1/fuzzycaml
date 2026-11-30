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
