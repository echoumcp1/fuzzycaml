---
name: add-form
description: Add a new form (a shape of generated code) to FuzzyCaml, or change one. Covers the plan, where the code goes, and the mistakes that reviews of forms find most often - results that hide a wrong value, branches that never run, invalid programs and poor shrinking. Use before you write or change code in lib/forms or lib/generator.
---

# Add a form to FuzzyCaml

A form is a function that generates one shape of code, such as a loop or a partial application. A good form turns a compiler bug in that shape into a different output, so that FuzzyCaml notices the bug.

## 1. Plan first

Before you write any code, write a plan and ask a subagent with no context to review it. It should contain:

- Two or three programs that the form should generate. Write them by hand, then compile and run them with every backend.
- The compiler code that these programs should reach, and why the existing forms do not reach it. Search `lib/forms` first, because you can often add a choice to an existing form instead.
- Your design decisions with a reason for each, and a question for everything you are unsure about.

## 2. Write the form

- Put the form in the file in `lib/forms` where it fits best. If it works for any result type, add it to the list in `lib/generator/generic.ml`. If it needs a certain type, add it to `lib/generator/specific.ml`.
- Give the form a name with `form "name"` and add the name to `all_forms` in `lib/generator/config.ml`. You need the name to test the form with `--forms`. If only some modes or compilers support the form, also add it to `ox_forms` or `missing` in `lib/generator/form.ml`.
- If the form should be on in some programs and off in others, give it a feature. Add the name of the feature to `all_features` in `lib/generator/config.ml`.
- If the form cannot be used with the current type or environment, raise `Inapplicable`. `choose` then picks another form. If you call the form outside `choose`, wrap it in `undo_requests` and catch the exception yourself.
- Before you write a helper, look for one in `lib/generator`, `lib/types` and `lib/forms/dependency.ml`.

## 3. Common mistakes

**A wrong value does not change the output.** If a compiler bug changes a value in the form, the program has to print something else. `ignore` throws the value away, and `Hashtbl.hash x land 1` is the same for many different values of `x`. Return the value itself or use `Dependency.depend_on`. `--test-form` measures this for the result of the form (see part 4).

**A branch never runs.** If the form generates an `if`, draw the condition first with `Branches.draw`. Then generate each branch with its own environment, `if_true` or `if_false`. If a branch also needs variables that were bound after you drew the condition, pass its environment through `Branches.only_in`. If both branches share one environment, a condition inside a branch can have the same value in every call.

**A parameter has no effect.** If only the base case of a recursion reads a parameter, the parameter does nothing in the other calls. You have to check this by hand, because `no_unused_params` only checks that the name appears in the body.

**The program is not valid.** Every program has to type-check, terminate, and print the same output with all backends. These are the usual causes when it does not:

- Code that starts with `let`, `match`, `fun` or `if` needs parentheses. Without them it works until another form uses it as an argument.
- Backends can evaluate operands and arguments in a different order. If the order affects the output, bind them with `let` first.
- `--props` erases modes and other OxCaml syntax. Check that OxCaml still compiles the erased program.
- A function can be called up to 80 times, so recursion or allocation that is fine in one call can take too much time or memory.

**The program does not shrink well.** Use a separate Hegel draw for each choice, and make `false` or the minimum the simplest option. If a part of the code can be left out, put it behind its own `flip`. Do not draw values that have no effect.

## 4. Test the form

1. Use `--forms <form>`, so that FuzzyCaml only tests programs that contain the form. Run at least 200 programs each on OxCaml, on OCaml, and with `--props`, and leave out the modes that do not support the form. No program may be rejected, and you should be able to explain every timeout. With `--save <folder>`, FuzzyCaml saves the programs that were rejected or timed out.
2. Run `--test-form <form>`. It shows, for each mode, how many programs run the form and how often the output changes if the result of the form is wrong. Report both numbers, and find the cause if one is low. A program can contain the form in code that never runs, and the code around a form can drop its result. Over all forms, a wrong result changes the output in about 55% of cases, and in 40% with `--props`. Runs with different seeds can differ by 20 points. So test a form that is far below this again with more programs and another `--seed`. If the run stops because no program contains a rare form, pass the features that the form needs with `--allow-features`. The test only changes the result of the whole form. If the form computes other values, such as a loop counter or a stored field, check by hand that a wrong one reaches the result.
3. Run `.github/check.sh`, which runs all checks of CI. Its tests fail if a mode that supports the form never generates it. If the form is only rare, add it to `features_of_rare_forms` in `test/forms/forms_test.ml`. If you changed `Dependency.depend_on` for a new type, add a case to `test/dependency/generate.ml`.
4. Find the cause of every failure with the `triage-bug` skill. It is either a compiler bug or a mistake in the form.
5. Make a check fail on the form, let Hegel shrink the program, and read the result. Anything in the form that the failure does not need should be gone.
6. Read ten generated programs from start to end. Look for code that never runs, values that nothing reads, and shapes that are too rare.
7. Run `dune build @fmt --auto-promote` to format the code, then `.github/check.sh` again. If a linter reports that a listed function got longer and that is intended, run `.github/lint.py --update`.

When you are done, ask a subagent with no context to perform an adversarial review with the `review-change` skill.
