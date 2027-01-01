# WARNING

This fuzzer is an experiment in autonomous software development by large language models. I used Claude Opus 5.5 and Claude Fable 5.2 and instrumented Hegel locally to provide information on generation time, shrink time, shrink passes, and shrink failures, among other metrics. Claude used this data to improve generation. I also periodically checked the generated programs and suggested fixes or improvements, but almost all of the code in this repository is not human checked.

## About

fuzzycaml generates random O(x)Caml programs that terminate normally and have deterministic outputs, then compiles and runs them with several compilers and sets of flags. When compilation fails, a program crashes, or the outputs differ, fuzzycaml uses Hegel to shrink the failing program before reporting it.

## Quickstart

fuzzycaml uses [`hegel`](https://opam.ocaml.org/packages/hegel/) to generate and shrink programs. Install the dependencies, then build and run the fuzzer.

```
opam install hegel ppx_string cmdliner otoml
dune build
dune exec bin/fuzzycaml.exe -- [OPTION]... [TEST_CASES]
```

`TEST_CASES` sets how many programs to generate and test. The default is 200, or 5 with `--sample`.

## Options

`--help` describes all options. These options choose the compilers and the mode:

- `--ox` enables OxCaml-only features and limits testing to OxCaml (flambda2) switches.
- `--props` enables Props mode, described below.
- `--switches a,b` limits testing to the listed opam switches in that order.
- `--extra-backends "name=compiler flags;..."` adds backends.
- `--backends a,b` uses only these backends. The names are the ones in the `backend` lines that fuzzycaml prints at the start.
- `--sample` prints generated programs without testing them, separated by `(* ---- *)`.
- `--seed 1` generates the same programs each time.

These options choose what the programs contain:

- `--forms a,b` tests only programs that contain all of these forms. FuzzyCaml skips other programs before compiling them. It stops at startup if a form is unknown, or if the mode or the compilers do not support it.
- `--force-features a,b` enables these features in every program. A program may still not use the forms of the feature.
- `--allow-features a,b` limits each program's random feature selection to this list.
- `--feature-probability 0.2` sets the probability of enabling each feature. The default is 0.5.

These options save and replay failures:

- `--save dir` writes rejected programs to `dir/rejected<pid>-<n>.ml` and programs that timed out, in a compiler or when they ran, to `dir/slow<pid>-<n>.ml`. It also writes a bash script that repeats the reported failure to `dir/failure<pid>.sh`.
- `--database dir` saves failures in Hegel's database at `dir`. Later runs replay saved failures first.
- `--defer-shrink` stores a failure in the database without shrinking it, and `--shrink` later shrinks the failure stored there. Use the same binary and the same options for both.
- `--failure-blob blob` replays the blob from the failure report's `rerun with` line and reports the failure without shrinking. The replay fails if it can't reproduce the failure.

### Configuration file

You can keep options that you use often in a file `fuzzycaml.toml`. Each profile is a set of options, and `default` names the profile that fuzzycaml uses without `--profile`. The names are those of the flags, with `_` in place of `-`.

```toml
default = "ocaml"

[profiles.ocaml]
switches = ["ocaml-trunk", "ocaml-trunk-flambda"]
seed = 1

[profiles.oxcaml]
switches = ["oxcaml-main"]
ox = true
test_cases = 1000

[profiles.locals]
extends = "oxcaml"
force_features = ["locals"]
seed = "none"
```

With this file, `--profile oxcaml` tests 1000 programs with the switch `oxcaml-main` and the seed 1. fuzzycaml looks for the file in the working directory and then in each parent directory. `--config file` reads another file. A run first prints which file and profile it uses. With `--sample`, this line goes to stderr.

Profiles work as in Hegel's `hegel.toml`:

- A profile takes the options that it does not set from the profile in `extends`, or else from the default profile.
- `default` is optional. Without it, fuzzycaml uses a profile only if you choose one with `--profile`.
- Numbers, booleans and lists are written as such in TOML: `test_cases = 1000`, `ox = true`, `forms = ["for_loop"]`. Any other type is an error, and so is an unknown key.
- `seed = "none"` removes an inherited seed.

Some things are different:

- There are no built-in profiles such as `base` and `ci`.
- A profile that the default profile extends, directly or through other profiles, takes nothing from the default profile. In `hegel.toml`, it has to say `extends = "base"`.
- `database` is always a folder, so `"disabled"` and `"default"` have no special meaning. The empty string removes an inherited `database` or `save`, and `[]` removes an inherited list.

Relative paths in the file are relative to the working directory.

A flag overrides an environment variable, and an environment variable overrides the file. For example, `--switches` overrides `FUZZYCAML_SWITCHES`, and `--seed` overrides `HEGEL_SEED`. `--help` lists the variables. An empty variable counts as not set. A `fuzzycaml.toml` in the working directory or above it also applies to runs that only use environment variables. `FUZZYCAML_CONFIG=/dev/null` turns that off. `--no-ox`, `--no-props` and `--no-defer-shrink` turn off what the file turns on.

`--print-config` prints the options that are in effect as a `fuzzycaml.toml` and exits. `--sample`, `--shrink` and `--failure-blob` cannot be in the file, so it leaves them out.

Hegel's own settings, such as its verbosity, are still in `hegel.toml`.

## Long runs

```
./run.sh <dir> <hours> <workers> \
  --switches ocaml-trunkfix,ocaml-trunkfix-flambda \
  --extra-backends "ocaml-5.5.1/ocamlc=$(opam var --switch ocaml-5.5.1 bin)/ocamlc -runtime-variant d"
./watch.sh <dir>
```

All arguments after `<workers>` are options of fuzzycaml. The fuzzers run in the directory where you start `run.sh`, so they use its `fuzzycaml.toml`. `run.sh` copies the built binary to `<dir>/fuzz.exe`, checks that the compilers accept a small batch of programs, and starts `<workers>` fuzzers. When a fuzzer finds a failure and exits, the script restarts it. If a fuzzer cannot start, for example because of a wrong option, the script prints the end of its log and stops the run. The run ends after `<hours>`, when `<dir>/stop` exists, or when the script gets Ctrl-C or `kill`. Fuzzers run with `--defer-shrink`, so a failure costs no shrinking time during the run. To update the binary, replace `<dir>/fuzz.exe`. Workers use the new binary after restarting.

The run writes these files to `<dir>`.
```
w<w>-<i>.log   log of worker w's i-th fuzzer. A failure ends with the unshrunk program
db/w<w>-<i>/   its Hegel database, which keeps the failure even if the log is cut short
run.log        the fuzzycaml commit, options and compilers of the run
saved/         programs that were rejected or timed out
fuzz.exe       the binary the workers run
stop           create this file to stop the run
seen.txt       the failures and rejected programs that watch.sh has reported
```

When `watch.sh` finds a failure or a rejected program, it prints the log or program name and exits. It adds the name to `<dir>/seen.txt`, so the next `./watch.sh <dir>` only reports new ones. It can watch several runs: `./watch.sh <dir1> <dir2>`.

- `-m 30` collects failures for 30 minutes before it reports them. Rejected programs are still reported at once.
- `-k known.txt` skips failures whose log contains a line of `known.txt`, for example the message of a known bug.

`watch.sh` stops the runs if the fuzzers of one run restart more than 40 times in 10 minutes or free disk space drops below 10 GB.

## Props mode

With `--props`, fuzzycaml compiles several versions of each program and checks that they all print the same output. It uses the `toggles` backend, an OxCaml `ocamlopt` configuration that randomly picks an optimization level and extra flags for each program.

- Original. The `toggles` backend compiles the generated program. The program reads the allocation counter before and after calling each `[@zero_alloc]` function and prints a failure if the function allocates.
- Variant. The generator wraps values in code that should return them unchanged, such as `(try raise (E x) with E v -> v)`. Some wrappers also check the returned value and print a failure if it changed.
- Erased. The generator removes optimization hints and rewrites OxCaml syntax as plain OCaml (`let local_ p = stack_ (a, b)` becomes `let p = (a, b)`). The fuzzer builds this version with `-Oclassic` and with upstream OCaml.
- EMI (equivalence modulo inputs). The generator marks some expressions as regions. The `toggles` backend builds the original without its drawn flags, and a coverage run records which regions the program evaluates. For each unvisited region, Hegel decides whether to keep it or replace it with a literal or a generated expression. The compiler has different code to optimize, and the output should stay the same because the program never evaluates the replacements.

## LLM workflow

The LLM starts a long run and keeps `watch.sh` running in the background. When the watcher reports a failure, the LLM first checks if the failure was caused by a buggy generator (e.g. generating an ill-typed program). Otherwise, the LLM:

- moves the failing log out of the run and restarts the watcher,
- shrinks the failure with `<dir>/fuzz.exe --shrink --database <dir>/db/w<w>-<i>` and the other options of the run, then shrinks compiler crashes further with Chamelon,
- checks whether the failure reproduces on unpatched compilers,
- searches existing issues and pull requests for the bug,
- writes a bug report for review with only the failing program, the command to compile/run it, and any other information discovered from watching shrinking, such as which constructs and flags are necessary to reproduce the bug.
- patch the bug in the local switch, so the same bug does not keep ending runs

In some cases, if the generated program is still fairly large, I ask the LLM to use LLDB while stepping through the program to find a possible root cause, then have it construct a smaller program to trigger the bug. In the past, I only used an error message string match to check if a failure was already known, but this was brittle and caused numerous false positives and false negatives.

## Backends

- Without `--ox`, fuzzycaml skips OxCaml switches. It uses `ocamlc`, `ocamlopt` and the `toggles` backend. Flambda switches add `-O3` and `-Oclassic`. The `toggles` backend draws flags such as `-linscan`, `-unsafe` and `-inline 1000` for each program, and on flambda switches also an optimization level and flags such as `-unbox-closures` and `-rounds 4`.
- With `--ox`, fuzzycaml uses flambda2 switches only. It runs `ocamlc`, three `ocamlopt` builds at `-Oclassic`, the default optimization level, and `-O3`, and a build with the `toggles` backend.
- Each switch also adds the `ocaml` toplevel, which runs the program as a script.

Each program is compiled with the first backend and at least one of the others, which Hegel picks for each program. When Hegel shrinks a failure, it keeps the backends that show it. With `--props`, every program uses all backends.

`ocamlc` uses the debug runtime. Each program's `toggles` build also runs on the debug runtime with a 257-word minor heap, an eager major GC and heap verification. `ocamlopt` runs with `-dcmm-invariants`, and flambda backends with `-dflambda-invariants`. Use `--extra-backends` to include a release build of `ocamlc` in the comparison.

fuzzycaml discards programs whose compilation uses more than 120 seconds of CPU time (10 minutes for builds with `-rounds`) or five times as much real time, and programs that hit the 30-second execution timeout.
