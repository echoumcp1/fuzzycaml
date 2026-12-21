#!/bin/zsh
# usage: ./run.sh <dir> <hours> <workers> [fuzzer args, e.g. --ox]
# Runs <workers> fuzzers for <hours>; each restarts after a failure until time is up
# or <dir>/stop exists. Failures are left unshrunk in each fuzzer's database, for --shrink.
set -e
L=${1:a}; hours=$2; workers=$3; shift 3
root=${0:a:h}
mkdir -p $L/saved
rm -f $L/stop
cd $root
dune build bin/fuzzycaml.exe
# a copy, so rebuilding doesn't disturb the run; replace it to update the workers as they restart
cp _build/default/bin/fuzzycaml.exe $L/fuzz.new && chmod +w $L/fuzz.new && mv -f $L/fuzz.new $L/fuzz.exe
set +e
echo $$ > $L/run.pid
# workers ignore SIGINT as background jobs, so an interrupt stops the run as the stop file does
trap 'touch $L/stop' INT TERM
end=$(( $(date +%s) + hours * 3600 ))
for w in $(seq 1 $workers); do
  ( i=0; while [ $(date +%s) -lt $end ] && [ ! -e $L/stop ]; do i=$((i+1))
      cd $root || exit 1
      FUZZYCAML_SAVE=$L/saved FUZZYCAML_DATABASE=$L/db/w$w-$i $L/fuzz.exe --defer-shrink "$@" 1000000 > $L/w$w-$i.log 2>&1
    done ) &
done
while [ $(date +%s) -lt $end ] && [ ! -e $L/stop ]; do sleep 10; done
pkill -f "$L/fuzz.exe"; wait; rm -f $L/run.pid
