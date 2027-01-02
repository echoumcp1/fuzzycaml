#!/bin/bash
# usage: short-run.sh <directory with ocamlc and ocamlopt> <new directory for saved programs>
# Tests about 100 programs with a released compiler.
#
# Random programs find bugs in released compilers: 18 of 40 seeds failed with OCaml 5.5.2,
# without any extra flags. If such a bug failed the check, people would learn to ignore it. So
# a crash or a different output only gives a warning. The check fails if a compiler rejects a
# program, if a program ends with an uncaught exception with both compilers, if fuzzycaml stops
# with another exception, or if it does not start, because those are mistakes in fuzzycaml.
set -o pipefail
bin=$1
saved=$2
backends="release/ocamlc=$bin/ocamlc -runtime-variant d;release/ocamlopt=$bin/ocamlopt"
found='^Fatal error: exception (backend crashed|backends disagree|property failed|compiler crash: no backend compiled the program)'
failed=0

error() {
  echo "::error title=$1::$2"
  failed=1
}

# The script has a second part if the program ran without the crash with the other compiler. A
# crash by a signal is a bug in the compiler, even with both.
crashed_everywhere() {
  local parts
  parts=$(grep '^echo .*--- .*, in the fuzzer: ' "$1")
  [[ $parts != *$'\n'* && $parts == *": exit "* ]]
}

for compiler in "$bin/ocamlc" "$bin/ocamlopt"; do
  if [ ! -x "$compiler" ]; then
    error "The short run did not start" "$compiler does not exist."
    exit 1
  fi
done
mkdir -p "$saved" || exit 1

# A crash or a difference ends a run, so the next seed tests the programs that are left. The
# seeds are fixed, so a PR that does not change the generator always gets the same programs.
# --backends leaves out the compilers of opam, which is only installed if the cache is empty.
# Shrinking takes minutes, so it is left to the person who looks at the warning.
left=100
seed=1
while [ "$left" -gt 0 ]; do
  log=$saved/seed$seed.log
  _build/default/bin/fuzzycaml.exe --extra-backends "$backends" \
    --backends release/ocamlc,release/ocamlopt --save "$saved" \
    --database "$saved/database$seed" --defer-shrink --seed "$seed" "$left" 2>&1 | tee "$log"
  status=$?
  counts=$(grep -E '^ran [0-9]+ programs, .* [0-9]+ rejected$' "$log" | tail -1)
  ran=$(echo "$counts" | cut -d' ' -f2)
  if [ -n "$counts" ] && [[ $counts != *" 0 rejected" ]]; then
    error "The compilers rejected a program" "This is a mistake in the generator. The programs are in $saved/rejected*.ml."
  fi
  if [ "$status" -ne 0 ]; then
    reason=$(grep -oE "$found" "$log" | tail -1)
    if [ -z "$reason" ]; then
      error "FuzzyCaml stopped with an exception" "See the end of $log."
      break
    fi
    script=$(ls -t "$saved"/failure*.sh 2> /dev/null | head -1)
    # The second line of the script says what failed. "compile error" means that only one
    # compiler rejected the program, and no compiler crashed.
    kind=$(sed -n '2s/^# //p' "${script:-/dev/null}")
    if [ "$kind" = "compile error" ]; then
      error "A compiler rejected a program" "Only one of the compilers rejected it. This is probably a mistake in the generator. The program is in $script."
    elif [ "$kind" = "crash of the program" ] && crashed_everywhere "$script"; then
      error "A program ends with an exception" "It does so with both compilers, so this is probably a mistake in the generator. The program is in $script."
    else
      echo "::warning title=Short run: ${kind:-failure}::This is a bug in the released compiler or a MISTAKE IN THE GENERATOR. Check it if this PR changes the generator. The program is in ${script:-$log}."
    fi
  fi
  if [ "${ran:-0}" -eq 0 ]; then
    error "FuzzyCaml did not test any program" "See $log."
    break
  fi
  left=$((left - ran))
  seed=$((seed + 1))
done

# A mistake in the generator can reject every program, so this prints only some of them.
for program in $(ls "$saved"/rejected*.ml 2> /dev/null | head -3); do
  cat "$program"
done
exit "$failed"
