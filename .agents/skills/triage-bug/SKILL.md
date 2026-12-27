---
name: triage-bug
description: Triage a FuzzyCaml failure - confirm it, shrink it, check for duplicates, find the cause, and write a report. Use when the fuzzer, a benchmark run or an agent finds a compiler crash, wrong output or runtime crash.
---

# Triage a bug

Do the steps in order. Stop when a step shows that the failure is not a new bug, and say why.

1. **Confirm.** Save the original program, the exact flags and the compiler revision. Run it again. Compare with bytecode, the default level, `-Oclassic`, `-O2`, `-O3` and `-O4`. Make sure that the generator is not at fault: type error, race, unspecified order of evaluation, out-of-bounds access, timeout.
2. **Unpatched compiler.** Run it on a build of OxCaml's main branch without local changes. If only a compiler with local patches fails, the patches are the likely cause. All OxCaml builds report the same version, so note the commit.
3. **Shrink**, in this order:
   1. Hegel: if a fuzzer run found it, its database already holds it. Run the same binary, arguments and environment with `--shrink`. Never search for a known failure again. If a `--sample` script found it, there is no stored copy, so go to the next stage.
   2. Chamelon, only for compiler crashes: `chamelon prog.ml -c "<ocamlopt command>" -t "<ocamlc command> -bin-annot -c" -e "<part of the message>" -o red.ml`. `-t` must use the compiler that Chamelon was built with, or it fails with `Cmi_format.Error`. Keep a copy of the input: if Chamelon crashes, the output can be empty. If you stop it early, use the last file that still fails.
   3. [Shrink Ray](https://github.com/DRMacIver/shrinkray), for any failure that a script can check, such as wrong output or a segfault: `shrinkray --no-llm --ui basic --input-type arg --in-place ./test.sh prog.ml`. The script gets the path of a program and exits with 0 only if the program compiles and still fails in the same way. Give the program a time limit in the script, because a smaller one can loop forever. Shrink Ray overwrites `prog.ml`, so keep a copy. If it stops at once with an error about `downloaded_languages`, install `tree-sitter-language-pack<2`.
   4. By hand. If you are stuck, look at the failure in LLDB: the faulting instruction and the stack slot or register behind it often show which part of the program matters. `-dlinear` names the variable in each slot.
   If the bug needs a collection at one exact moment, do not use a long loop that waits for it: the count depends on the heap size. Call `Gc.minor ()` there. If there is no place for a call, start `Gc.Memprof` with `~sampling_rate:1.` and a callback that runs `Gc.full_major ()`, so that each allocation runs a full collection.
   After each stage, check that the same failure remains, and that the program type-checks and has only one correct output. Bytecode is not proof of that: the bug can be in bytecode. Work out the correct output from the program.
4. **Duplicates.** Look in `FOUND_BUGS.md`. Search open and closed issues and PRs in `oxcaml/oxcaml` for the message, the function name, the source file and the flags. Read the newest issues too. If a merged PR fixes the bug, check whether your compiler has it: `git merge-base --is-ancestor <merge commit> HEAD` in its sources. Two messages can have one cause, and one message can have two causes. If in doubt, compare both failures in LLDB: the backtrace, the failing instruction or assertion, and the values there. The same place and the same bad value support one cause. A different place does not rule it out.
5. **Cause.** If it helps the report, find the commit with `git bisect`, and read the discussion and follow-up PRs of that commit. Then test the newest main.
   **Where to file.** Test the program on the newest `ocaml/ocaml` trunk too. If it has the bug, the report goes to `ocaml/ocaml`. Search for duplicates there too. If `ocaml/ocaml` already has an issue or a fix for the bug, stop and write no report, also when OxCaml still has the bug: the OxCaml developers port fixes regularly.
6. **Decide.** Say "not a duplicate" only when steps 4 and 5 both support it. Otherwise say what is not known.
7. **Report.** Write `issue.md` in a new folder outside the repository, with the program next to it as `prog.ml`. Then run `python3 .agents/skills/triage-bug/check.py <folder>` and fix what it reports. Add the bug to `FOUND_BUGS.md` only after the issue is filed and has a number.
8. If you are an agent, never post. The person you work with checks the report and files it.

## Report style

The issues linked in `FOUND_BUGS.md` are good examples.

- Title: flags in backticks, the message in quotes, then "on" or "when" and the smallest trigger. Example: `` `-O2 -flambda2-match-in-match`: "The following symbol is used but not defined" on a match on polymorphic variants with a `#t` pattern ``.
- Give one command that shows the bug. If the compiler crashes, give only the compile command. If the compiled program is wrong, give one command that compiles and runs. Show the expected output and the real output as comments. Cut long messages with `...`.
- Then short sentences: where it also fails, where it works, and which small changes make it pass. State only what you ran.
- For a bug in upstream OCaml, write "OCaml trunk <10-character commit> (`<version>`), <platform>." and use `# ocaml:` in place of `# oxcaml:`. Give the commit that you tested.
- If you found the commit, write "It may be a regression from <PR link>."
- Do not add theories, severity or a proposed fix. If you want to give a cause that an agent found, put it in `<details>` and say who claims it.
- End with the line below. It says that the person who files the report checked it, so that person must do that first. If no model helped, leave out "assisted by".

````markdown
<title>

## Program (`prog.ml`)

```ocaml
<program>
```

## Results

OxCaml main <10-character commit> (`<version>`), <platform>.

```
ocamlopt <flags> prog.ml -o prog.exe && ./prog.exe
# expected: <output>
# oxcaml:   <first lines of the failure>
#           ...
```

Crashes at <levels>. Compiles and prints `<output>` at <levels>, and <small changes that make it pass>.

This bug was found with the [Hegel](https://hegel.dev/ocaml)-powered fuzzer [fuzzycaml](https://github.com/echoumcp1/fuzzycaml) assisted by <model>. I wrote this report and verified that the program produces the results above.
````
