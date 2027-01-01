#!/bin/zsh
# usage: ./run.sh <dir> <hours> <workers> [fuzzer args, e.g. --ox]
# Runs <workers> fuzzers for <hours>; each restarts after a failure until time is up
# or <dir>/stop exists. Failures are left unshrunk in each fuzzer's database, for --shrink.
# The fuzzers run in the current directory, so relative paths and fuzzycaml.toml are found from there.
# First checks 60 programs per worker, and does not start the run if a compiler rejects any
# or if no worker generates a program with the forms of --forms.
set -e
L=${1:a}; hours=$2; workers=$3; shift 3
root=${0:a:h}
mkdir -p $L/saved
rm -f $L/stop
(cd $root && dune build bin/fuzzycaml.exe)
settings=$($root/_build/default/bin/fuzzycaml.exe --print-config "$@")
switches=$(sed -n 's/^switches = \["\(.*\)"\]$/\1/p' <<< $settings)
# without it, old switches with known bugs are used too
: ${switches:?choose the opam switches to test with --switches or in fuzzycaml.toml}
# a copy, so rebuilding doesn't disturb the run; replace it to update the workers as they restart
cp $root/_build/default/bin/fuzzycaml.exe $L/fuzz.new && chmod +w $L/fuzz.new && mv -f $L/fuzz.new $L/fuzz.exe
{ date; echo "fuzzycaml $(git -C $root describe --always --dirty), args: $@"
  print -r -- $settings
  for s in ${(s:", ":)switches}; do
    c=$(opam var --switch $s bin)/ocamlopt.opt
    echo "$s: installed $(date -r $c '+%F %T'), sha1 $(shasum $c | cut -c1-12)"
  done } >> $L/run.log
set +e
echo $$ > $L/run.pid
# workers ignore SIGINT as background jobs, so an interrupt stops the run as the stop file does
trap 'touch $L/stop' INT TERM
disk_full=
trap 'disk_full=1' USR1
# Runs one fuzzer. If it could not start, a restart would do the same, so the reason goes to
# <dir>/stop. The line "effect syntax" is the last one that the fuzzer prints before it generates
# programs. It exits with 1 when run.sh stops it, and with 128 or more when something else kills it.
# It exits with 3 if the disk is full. <dir>/stop can then only be created empty, so a signal tells
# run.sh why the run stops.
fuzz() { # WORKER-START TEST_CASES [OPTION]...
  local name=$1 test_cases=$2 code; shift 2
  $L/fuzz.exe --save $L/saved --database $L/db/w$name --defer-shrink "$@" $test_cases > $L/w$name.log 2>&1
  code=$?
  [ $code -ne 3 ] || { touch $L/stop; kill -USR1 $$; return }
  [ $code -eq 1 ] || [ $code -ge 128 ] || grep -q '^effect syntax: ' $L/w$name.log ||
    { echo "a fuzzer could not start, see $L/w$name.log:"; tail -n 5 $L/w$name.log } > $L/stop
}
exit_if_fuzzer_failed() {
  [ -s $L/stop ] || [ $disk_full ] || return 0
  pkill -f "$L/fuzz.exe"; wait
  if [ $disk_full ]; then
    echo "stopped the run because the disk is full, see the logs in $L" | tee -a $L/run.log >&2
  else
    tee -a $L/run.log < $L/stop >&2
  fi
  rm -f $L/run.pid; exit 1
}
for w in $(seq 1 $workers); do fuzz $w-0 60 "$@" & done
while pgrep -f "$L/fuzz.exe" > /dev/null && [ ! -e $L/stop ]; do sleep 2; done
[ -e $L/stop ] || wait
exit_if_fuzzer_failed
if grep -h '^ran ' $L/w*-0.log | grep -qv ' 0 rejected$'; then
  echo "programs were rejected, see $L/saved" | tee -a $L/run.log >&2
  rm -f $L/run.pid; exit 1
fi
# If only some workers found the forms, they are rare, and the other workers try again.
reason=$(grep -h 'runs in a row generated no program with ' $L/w*-0.log | head -n 1)
if [ ! -e $L/stop ] && [ $reason ] && ! grep -q '^ran [1-9]' $L/w*-0.log; then
  echo $reason | tee -a $L/run.log >&2
  rm -f $L/run.pid; exit 1
fi
end=$(( $(date +%s) + hours * 3600 ))
for w in $(seq 1 $workers); do
  ( i=0; while [ $(date +%s) -lt $end ] && [ ! -e $L/stop ]; do i=$((i+1))
      fuzz $w-$i 1000000 "$@"
    done ) &
done
while [ $(date +%s) -lt $end ] && [ ! -e $L/stop ]; do sleep 10; done
exit_if_fuzzer_failed
pkill -f "$L/fuzz.exe"; wait; rm -f $L/run.pid
