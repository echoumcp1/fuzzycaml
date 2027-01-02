#!/bin/bash
# usage: install-linters.sh
# Installs merlint, zanuda and dead_code_analyzer into the current opam switch, which must have
# OCaml 5.5.2: zanuda and dead_code_analyzer read only files of the compiler that built them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
merlint_commit=2f204713f62556794fb57b450c432adac1577893

opam install --yes --deps-only "$here/lint-tools.opam"

# merlint (https://tangled.org/gazagnaire.org/merlint) has no release. It skips files that go through
# a ppx, and it does not check the length of functions in submodules. The patch fixes both.
# opam finds a switch in _opam only from the folder that contains it.
export OPAMSWITCH=$(opam switch show)
source=$(mktemp -d)
trap 'rm -rf "$source"' EXIT
git clone --quiet https://git.recoil.org/did:plc:uz5jqxfepgcfccw7rzhylc72 "$source"
cd "$source"
git checkout --quiet "$merlint_commit"
git apply "$here/merlint-ppx.diff"
opam exec -- dune build --profile release bin/main.exe
install _build/default/bin/main.exe "$(opam var bin)/merlint"
