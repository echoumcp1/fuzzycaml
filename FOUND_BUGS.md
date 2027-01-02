# Found bugs

Compiler bugs found by fuzzycaml that had not been reported before.

## OCaml

- [ocaml/ocaml#15196](https://github.com/ocaml/ocaml/issues/15196) (fixed): native code leaves a dangling minor-heap pointer in a shallow fiber's effect handler after a nested `perform`, and the GC later crashes.
- [ocaml/ocaml#15202](https://github.com/ocaml/ocaml/issues/15202) (fixed): flambda `-Oclassic` reads a constant field of a block as the block itself, so a `char` read from it is garbage.
- [ocaml/ocaml#15530](https://github.com/ocaml/ocaml/issues/15530): `ocamlc` and `ocamlopt` crash with `letrec: No size found for Static binding` on `let rec x = Not_found`.
- [ocaml/ocaml#15541](https://github.com/ocaml/ocaml/issues/15541): `-dsource` leaves out the parentheses around a function type in `fun x : (int -> bool) -> ...`, so the printed program has a syntax error.
- [ocaml/ocaml#15542](https://github.com/ocaml/ocaml/issues/15542): `ocamlc` and `ocamlopt` take exponential time on nested `match`es inside a `let rec` value.
- [ocaml/ocaml#15544](https://github.com/ocaml/ocaml/issues/15544): with flambda, a program segfaults when `Effect.Deep.continue` gets a boxed float in a function defined under a toplevel `if`.
- [ocaml/ocaml#15545](https://github.com/ocaml/ocaml/issues/15545): `Effect.Shallow.fiber` raises `Failure "impossible"` when a `Gc.Memprof` callback raises an exception while it creates the fiber.
- [ocaml/ocaml#15550](https://github.com/ocaml/ocaml/issues/15550): with flambda and `-O2 -inline-call-cost 200`, `new` creates an object of another class or segfaults when both classes are in a recursive module.

## OxCaml

- [oxcaml/oxcaml#7737](https://github.com/oxcaml/oxcaml/issues/7737): `-flambda2-reaper` calls a Cmm handler declared with 0 arguments with 1, which `-dcmm-invariants` rejects.
- [oxcaml/oxcaml#7746](https://github.com/oxcaml/oxcaml/issues/7746) (fixed): on arm64, a `float32#` constant such as 2^62 is emitted as an `fmov` immediate it cannot encode, and the assembler rejects it.
- [oxcaml/oxcaml#7763](https://github.com/oxcaml/oxcaml/issues/7763) (fixed): `-flambda2-match-in-match` crashes with `Variable unboxed_field_0 not expected to be free in whole-compilation-unit term`, depending on the file name.
- [oxcaml/oxcaml#7789](https://github.com/oxcaml/oxcaml/issues/7789) (fixed): `ocamlopt` crashes with `Invalid_argument("fold_left_map2")` on a local function applied to the contents of a `ref`.
- [oxcaml/oxcaml#7891](https://github.com/oxcaml/oxcaml/issues/7891): with `-Oclassic -dcfg-invariants`, a `[@zero_alloc]` function returning an unboxed tuple fails the CFG invariants (`return with 1 argument(s), expected 2`).
- [oxcaml/oxcaml#7892](https://github.com/oxcaml/oxcaml/issues/7892) (fixed): a `[@tail_mod_cons]` function fails to compile with `Unable to restore region stack`.
- [oxcaml/oxcaml#7895](https://github.com/oxcaml/oxcaml/issues/7895): the toplevel crashes with `Bytegen.merge_repr` on an unused `float#` let after an unknown call.
- [oxcaml/oxcaml#7921](https://github.com/oxcaml/oxcaml/issues/7921) (fixed): a method passing an unboxed float constant to a function aborts at run time with `[flambda2] Invalid code`.
- [oxcaml/oxcaml#7927](https://github.com/oxcaml/oxcaml/issues/7927): with `-use-ssa -caml-apply-inline-fast-path`, the SSA validator aborts with `CFG comparison MISMATCH`.
- [oxcaml/oxcaml#7952](https://github.com/oxcaml/oxcaml/issues/7952) (fixed): with `-flambda2-reaper`, a function returns before printing, after an unused `float` computed by a loop.
- [oxcaml/oxcaml#7958](https://github.com/oxcaml/oxcaml/issues/7958) (known to the maintainers, not reported before): with `-flambda2-reaper`, `ocamlopt` uses memory without bound on a local function that builds an infinite list.
- [oxcaml/oxcaml#7977](https://github.com/oxcaml/oxcaml/issues/7977): with `-flambda2-match-in-match`, a program segfaults calling a closure inlined from another module inside `try`, because the closure's statically allocated slot is filled only on another path.
- [oxcaml/oxcaml#8024](https://github.com/oxcaml/oxcaml/issues/8024): with `-use-ssa -cfg-block-layout`, the SSA validator aborts with `CFG comparison MISMATCH` on a block's `cold` flag in a `[@zero_alloc]` function.
- [oxcaml/oxcaml#8056](https://github.com/oxcaml/oxcaml/issues/8056): on arm64, branch relaxation turns a three-way branch on a constructor tag into tests for 0, 1 and 2, so a match on a tag above 2 takes the first case.
- [oxcaml/oxcaml#8123](https://github.com/oxcaml/oxcaml/issues/8123): `ocamlopt` crashes on a mixed record of more than 256 words with an `int8#` or `int16#` field.
- [oxcaml/oxcaml#8230](https://github.com/oxcaml/oxcaml/issues/8230): with `-use-ssa` and the reaper, the SSA validator aborts with `Terminator dbg mismatch` on a match inside an exception handler.
- [oxcaml/oxcaml#8231](https://github.com/oxcaml/oxcaml/issues/8231): a `[@tailcall]` call under a type constraint with an arrow type is not a tail call, and overflows the stack.
- [oxcaml/oxcaml#8326](https://github.com/oxcaml/oxcaml/issues/8326): after an uncaught `Sys.Break` raised asynchronously, the runtime restores a stale local allocation pointer, and a minor collection at exit crashes with a bus error.
- [oxcaml/oxcaml#8375](https://github.com/oxcaml/oxcaml/issues/8375) (fixed): with `-O2 -dflambda-heavy-invariants`, `ocamlopt` crashes with `Canonical element ... is not earlier than all of its aliases` on a match on an option computed in another module.
- [oxcaml/oxcaml#8376](https://github.com/oxcaml/oxcaml/issues/8376): with `-g -flambda2-expert-phantom-lets`, `ocamlopt` crashes with `The following symbol is used but not defined` on a call to a function of a local module.
- [oxcaml/oxcaml#8377](https://github.com/oxcaml/oxcaml/issues/8377) (fixed): with `-O2 -flambda2-match-in-match`, `ocamlopt` crashes with `The following symbol is used but not defined` on a match on polymorphic variants with a `#t` pattern.
- [oxcaml/oxcaml#8411](https://github.com/oxcaml/oxcaml/issues/8411): allocating a block of more than 256 words inside `try` fails register allocation validation with `successor id has changed`, and without validation the handler reads garbage.
- [oxcaml/oxcaml#8412](https://github.com/oxcaml/oxcaml/issues/8412): with `-g -gdwarf-may-alter-codegen-experimental -gno-upstream-dwarf`, the minor GC segfaults on a stack slot that a `for` loop counter has reused.
- [oxcaml/oxcaml#8413](https://github.com/oxcaml/oxcaml/issues/8413): with `-g -gdwarf-may-alter-codegen-experimental -gno-upstream-dwarf`, the minor GC aborts on a stale pointer left on the stack by a C call that collects.
- [oxcaml/oxcaml#8820](https://github.com/oxcaml/oxcaml/issues/8820) (regression, fixed): at `-O2`, `ocamlopt` crashes with `code ID ... not bound` on a local function that combines closures in continuation-passing style.
- [oxcaml/oxcaml#8835](https://github.com/oxcaml/oxcaml/issues/8835): with `-g -gdwarf-may-alter-codegen -gno-upstream-dwarf`, reading an inline record field of an exception aborts at run time with `[flambda2] Invalid code`.
- [oxcaml/oxcaml#8838](https://github.com/oxcaml/oxcaml/issues/8838) (fixed): inside a `try`, native code loses an assignment to a local `ref` made in the argument of `raise` or in an operand of a primitive that raises.
- [oxcaml/oxcaml#8848](https://github.com/oxcaml/oxcaml/issues/8848) (regression, fixed): native code reads an element of a `complex32` or `complex64` bigarray after the GC has freed the bigarray.
- [oxcaml/oxcaml#8856](https://github.com/oxcaml/oxcaml/issues/8856): with `-g -gdwarf-may-alter-codegen -gno-upstream-dwarf`, a match with the same action for inline records of two constructors aborts at run time with `[flambda2] Invalid code`.
- [oxcaml/oxcaml#8861](https://github.com/oxcaml/oxcaml/issues/8861): at `-O2`, `ocamlopt` crashes with `The data_flow analysis marked the following param as not required` on a match on a polymorphic variant with a case that is never built.
- [oxcaml/oxcaml#8892](https://github.com/oxcaml/oxcaml/issues/8892): with `-O2 -flambda2-match-in-match -flambda2-expert-phantom-lets -g`, `ocamlopt` crashes with `Variable cse_param not bound in typing environment` on a condition that is tested twice.
- [oxcaml/oxcaml#1655](https://github.com/oxcaml/oxcaml/issues/1655#issuecomment-6773715941) (regression, fixed): with `-flambda2-result-types-all-functions`, `ocamlopt -O3` crashes with `Variable my_depth not expected to be free in whole-compilation-unit term` on a recursive function that returns a closure.
