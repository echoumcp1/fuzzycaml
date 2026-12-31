---
name: add-form
description: Add a new form (a shape of generated code) to FuzzyCaml, or change one. Covers the plan, where the code goes, and the mistakes that reviews of forms find most often - results that hide a wrong value, branches that never run, invalid programs and poor shrinking. Use before you write or change code in lib/forms or lib/generator.
---

# Add a form to FuzzyCaml

A form is a function that generates one shape of code, such as a loop or a partial application. It is useful if a compiler bug in that shape changes the output of the program.

## 1. Plan first

Write the plan before the code, and let someone else read it:

- Two or three programs that the form should generate, written by hand. Compile and run them with every backend.
- The compiler code that they should reach, and why the forms that exist do not reach it. Search `lib/forms` first: often a new choice in an old form is enough.
- Each decision with its reason, and each doubt as a question.

## 2. Write it

- Put the form in the file of `lib/forms` that fits. Add it to the list in `lib/generator/generic.ml` if it works for any result type, or in `lib/generator/specific.ml` if it needs a certain type.
- A new feature needs a name in `all_features` in `lib/generator/config.ml`. Use one if the form should be on in some programs and off in others.
- Raise `Inapplicable` if the form does not fit the type or the environment, so that `choose` picks another form. Outside `choose`, wrap the form in `undo_requests` and catch the exception.
- Reuse the helpers in `lib/generator`, `lib/types` and `lib/forms/dependency.ml`.

## 3. Avoid these mistakes

**The result hides a wrong value.** A wrong value must change what the program prints. `Hashtbl.hash x land 1` is the same for many different values of `x`, and `ignore` drops the value. Use `Dependency.depend_on` or return the value itself. To test it, generate programs, change one value of the form on purpose, and count the programs that ran the change and the programs whose output changed.

**A branch never runs.** If the form chooses between two pieces of code, draw the condition first with `Branches.draw`. Then generate each piece with the environment of its branch, `if_true` or `if_false`. If a piece also needs variables that were bound after the condition was drawn, pass its environment through `Branches.only_in`. With one environment for both pieces, the conditions inside them can be the same in every call.

**A parameter only looks used.** A parameter that only the base case of a recursion reads has no effect on the other calls. Check this by hand, because `no_unused_params` only looks for the name in the body.

**The program is not valid.** Every program must type-check, end, and print the same with all backends. Common causes:

- Code that starts with `let`, `match`, `fun` or `if` and has no parentheses. It works until another form puts it in an argument.
- The order of evaluation of operands and arguments. Bind them with `let` if the order is visible.
- `--props` erases modes and other OxCaml syntax. Check that the erased program still compiles with OxCaml.
- Recursion or allocation that takes too much time or memory in one of up to 80 calls.

**The program does not shrink.** Each choice is a Hegel draw of its own, and `false` or the minimum is the simple option. Do not draw a value that has no effect. Generate a part that can go away under its own `flip`.

## 4. Test it

1. Force the feature on with `FUZZYCAML_FEATURES` and run at least 200 programs on OxCaml, on OCaml, and with `--props`. Require 0 rejected programs, and explain each timeout. `FUZZYCAML_SAVE=<folder>` saves the rejected programs and those that timed out.
2. Count the programs that contain the form, and those that run it. A feature that is forced on only offers its forms, so a batch with 0 rejected programs may not contain the new one. To count, let the form print a tag to stderr in a copy of the code, then generate programs with `--sample` and run them. Report both numbers next to the rejected programs. If fewer than 50 programs contain the form, run more or offer the form more often for the test.
3. Trace each failure. It is either a compiler bug or a mistake in the form. Use the `triage-bug` skill.
4. Make a check fail on the form, let Hegel shrink, and read the program. Parts of the form that are not needed for the failure should be gone.
5. Read ten generated programs from start to end. Look for code that never runs, values that nothing reads, and a shape that comes up too rarely.
6. Run `dune build @fmt --auto-promote` with the `ocamlformat` version in `.ocamlformat`. CI rejects code with another format.

Then someone who did not write the form reviews it with the `review-change` skill.
