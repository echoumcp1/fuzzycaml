#!/bin/bash
# usage: check.sh [--fast | build | format | lint | test | short-run ...]
# Runs the checks of CI and stops at the first one that fails. If lint fails, the other checks still
# run, and the script fails at the end. The workflows name the checks that they run. Without
# arguments it runs all of them, and --fast leaves out the last two.
# SHORT_RUN is the folder for the programs that short-run saves, by default a temporary one.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
setup=.github/actions/setup/action.yml

stop() {
  echo "check.sh: $*" >&2
  exit 1
}

# require <program> <how to get it>
require() {
  command -v "$1" > /dev/null || stop "$1 is not in PATH. $2"
}

# require_version <program> <version in CI> <version here>
require_version() {
  [ "$2" = "$3" ] || stop "$1 has version $3, but CI uses $2. Use another opam switch."
}

run() {
  case $1 in
    build) dune build ;;
    format) dune build @fmt ;;
    lint) .github/lint.py ;;
    test) dune test ;;
    short-run)
      .github/short-run.sh "$(dirname "$(command -v ocamlc)")" "${SHORT_RUN:-$(mktemp -d)}"
      ;;
  esac
}

case ${1-} in
  "") checks=(build format lint test short-run) ;;
  --fast) checks=(build format lint) ;;
  *) checks=("$@") ;;
esac

# All of this comes first, so that a missing program does not stop the script after minutes.
require ocamlc "Activate an opam switch."
require dune "Install it in the opam switch."
require_version OCaml "$(sed -n 's/^ *ocaml-compiler: *//p' $setup)" "$(ocamlc -version)"
require_version dune "$(sed -n 's/.*opam install.* dune\.\([0-9.]*\) .*/\1/p' $setup)" "$(dune --version)"
for check in "${checks[@]}"; do
  case $check in
    format)
      require ocamlformat "Install the version in .ocamlformat."
      require_version ocamlformat "$(sed -n 's/^version *= *//p' .ocamlformat)" "$(ocamlformat --version)"
      ;;
    lint)
      for linter in merlint zanuda dead_code_analyzer; do
        require $linter "Run .github/install-linters.sh."
      done
      ;;
    build | test | short-run) ;;
    *) stop "there is no check with the name $check" ;;
  esac
done

lint_failed=
for check in "${checks[@]}"; do
  echo "== $check"
  if ! run "$check"; then
    [ "$check" = lint ] || stop "the check $check failed"
    lint_failed=yes
  fi
done
[ -z "$lint_failed" ] || stop "the check lint failed"
