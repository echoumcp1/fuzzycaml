---
name: review-change
description: Adversarial review of a FuzzyCaml change - correctness first, then shrinking, then the benchmark, then readability (descriptive names, no comments that describe the code). Use before any generator form, search change or fix goes into main, and when asked to review FuzzyCaml code.
---

# Review a FuzzyCaml change

You did not write this change. Your task is to prove that it is wrong. Do not edit the code. Do not accept a claim of the author, a comment or a name without a check: read the code and run it.

Set `REPO` to the repository under review and `BASE` to the commit before the change.

## 1. Read the change three times

Read before you run anything. Write down every suspicion that has a concrete failure, also one that you only half believe. Do not judge yet: a suspicion that you drop silently is the most common way to miss a bug.

1. **Line by line.** Read every changed line, and then the whole function around it. A bug in an unchanged line of that function counts if the change makes it reachable. For each line, ask which input, feature, compiler or mode makes it wrong. Look for a wrong or inverted condition, an index that is off by one, a variable that was copied from another place, a match case that swallows a new constructor, an exception that is caught too widely, a list that can be empty, and quoting in generated code.
2. **What was removed.** For each deleted or replaced line, name what it guaranteed: a guard, a feature switch, a `let` that fixed the order, a limit, a reset, an error message. Find where the new code guarantees the same. If you cannot find it, write it down.
3. **Across files.** For each changed function, find all callers and check them against the new behaviour: another result, a new exception, more or fewer draws, another order. Check the functions that it calls too. Then check what the text of a generated program can meet elsewhere: names that are the same as names of other forms or of the split files, and checks on the source text in `lib/run` and `lib/props`.

Then join the suspicions that are the same mistake at the same place, and test each one in the next part. Keep one that you cannot test, and mark it "not proved".

## 2. Correctness

Try to break each of these with a real program:

- **Valid programs.** They type-check, end, and print the same with every backend.
- **One correct output.** No use of unspecified evaluation order, NaN bits, addresses, hash order, timing, or an unsafe access out of bounds.
- **Visible results.** A wrong value reaches the output. A form whose result nobody reads cannot find a miscompilation. Run `--test-form <form>`, which makes the result of the form wrong and counts how often the output changes. Judge the number yourself: the average over all forms is about 55%, and 40% with `--props`. Runs with different seeds can differ by 20 points. Explain a number that stays far below this with more programs and another `--seed`. The test does not change values inside the form, so read the code for an inner value that can be wrong without changing the result, and test that one by hand.
- **Other modes.** `--props`, erased variants, plain OCaml compilers, and features turned off.
- **State.** Global references are reset for each program.

For each new or changed form, run FuzzyCaml with `--forms <form>`, so that every program contains the form, and require 0 rejected programs. `--test-form <form>` also shows how many programs run the form, because it can be in code that never runs. Run `.github/check.sh` too, which runs all checks of CI. If the change is not about a form, force its feature on with `--force-features <feature>` instead. Run a real fuzzer batch too, not only `--sample`.

## 3. Shrinking

- Every choice is its own Hegel draw, with the simple option on the false or minimum side.
- No forced flags, fixed types or lower bounds that stop shrinking.
- Record the shrinking test. Set `HEGEL_OBSERVABILITY=<folder>`, `HEGEL_OBSERVABILITY_PHASES=generate,target,shrink` and `HEGEL_EXPERIMENTAL_OBSERVABILITY_CHOICES=1`, then run `python3 .agents/skills/review-change/observe.py <folder>`. It shows which choices are left, with the function that made each one, and how many attempts were wasted. A choice of the new form that stays although the failure does not need it is a finding. The records are large: delete them after you have read them.
- Test it: make a check fail on the feature, let Hegel shrink, and look at the program. Leftover parts of the form are a finding.

## 4. Benchmark

Do this if the change alters which programs FuzzyCaml generates or how it searches. Skip it for a change that leaves the programs the same, and say so in the report.

Build the fuzzer at `BASE` and with the change, and compare both with [fuzzycaml-bench](https://github.com/echoumcp1/fuzzycaml-bench):

```
python3 bench.py run old.exe results/old.json --group newer --parallel <cores / 5>
python3 bench.py run new.exe results/new.json --group newer --parallel <cores / 5>
python3 bench.py compare --old results/old.json --new results/new.json
```

- Use the same number of runs, the same `--parallel` and the same load on the machine for both versions. Stop long fuzzing runs first.
- Look at the number of different bugs per run and the time to a bug. A difference counts only if p < 0.05. Without one, write "no difference shown", not "no difference".
- A significant loss is a finding. If the change promises to find more bugs and the benchmark does not show it, that is a finding too.
- Other counts, such as how much of the generated code runs, can explain a result but do not replace it.

## 5. Readability

Run `python3 .agents/skills/review-change/style.py REPO BASE`. It lists one-letter names, vague names and all new comments. Judge each line, then read the whole change for what a script cannot see:

- **Names say what the value is.** `loop_var`, `payload` and `index_ty` are good. `x`, `tmp`, `data` and `ret` are not. A one-letter name is acceptable only for a value that lives on one line and has no better name, such as a character in `String.map`.
- **Names tell the truth.** For each new name, compare it with what the code does. A function called `is_...` returns a bool and changes nothing. A name that was right before the change can be wrong after it.
- **Comments say why, never what.** A comment that explains a decision that can look odd at first is welcome. Delete a comment that repeats the code, the type or the name. If a comment explains a confusing name, change the name instead. Check that each remaining comment is true.
- **Comments are easy to read.** A person who does not know the code must understand it in one read: whole sentences, plain words, what goes wrong without this code. A comment that needs a second read is a finding.
- **Records over tuples** when a value has more than two parts or two parts of the same type.
- **Reuse** the helpers in `lib/generator`, `lib/types` and `lib/text.ml`. Point to the helper by name.
- **No dead or speculative code**, and no option that nobody asked for.
- No mention of other fuzzers, papers, people or issue numbers, except in `FOUND_BUGS.md`.

## 6. Report

List findings with the most serious first. For each one give `file:line`, what is wrong, the program or command that shows it, and a fix. Mark a finding without a reproduction as "not proved". Say if the change caused it, made it worse, or only did not fix it. If one mistake is in several places, report it once and name all of them.

End with one verdict: **accept**, **accept after fixes**, or **reject**. Say what you ran and what you did not check. If you found nothing, say which attempts to break the change failed.
