#!/bin/bash
# usage: ./watch.sh [-m minutes] [-k known.txt] <dir>...
# Waits until a run started by run.sh <dir> finds a failure, rejects a program (a generator
# bug) or ends, and prints the failing logs and the rejected programs. Adds them to
# <dir>/seen.txt, so the next start only reports new ones.
#   -m minutes    collect failures for this long first; rejected programs are reported at once
#   -k known.txt  skip failures whose log contains a line of this file
# Stops the runs if the fuzzers of one run restart more than 40 times in 10 minutes (workers
# failing right away) or free disk drops below 10GB.
minutes=0 known=/dev/null
while getopts m:k: option; do
  case $option in m) minutes=$OPTARG ;; k) known=$OPTARG ;; *) exit 2 ;; esac
done
shift $((OPTIND - 1))
[ $# -gt 0 ] || { sed -n '2s/^# //p' "$0" >&2; exit 2; }
[ -r "$known" ] || { echo "cannot read $known" >&2; exit 2; }
runs=()
for dir in "$@"; do
  L=$(cd "$dir" && pwd) || exit 2
  touch "$L/seen.txt"; runs+=("$L")
done

# An empty line in known.txt would match every log.
is_known() { grep -qFf <(grep . "$known") "$1"; }
failed() { # RUN
  grep -l "^Exception:" "$1"/w*.log 2>/dev/null | while IFS= read -r log; do
    grep -qxF "${log##*/}" "$1/seen.txt" || is_known "$log" || echo "$log"
  done
}
rejected() { # RUN
  ls -tr "$1"/saved/rejected* 2>/dev/null | while IFS= read -r program; do
    grep -qxF "${program##*/}" "$1/seen.txt" || echo "$program"
  done
}
restarts() { # RUN
  echo $(( $(find "$1" -maxdepth 1 -name 'w*.log' -mmin -10 | wc -l) - $(ls "$1"/w*-0.log 2>/dev/null | wc -l) ))
}
report() {
  local L
  for L in "${runs[@]}"; do
    { failed "$L"; rejected "$L"; } > "$L/new.txt"
    cat "$L/new.txt"; sed 's/.*\///' "$L/new.txt" >> "$L/seen.txt"; rm "$L/new.txt"
  done
  date
}
stop() { # REASON
  local L
  for L in "${runs[@]}"; do touch "$L/stop"; pkill -f "$L/fuzz.exe"; done
  report; echo "$1, stopped the runs"; exit 1
}
while true; do
  for L in "${runs[@]}"; do
    [ -n "$(rejected "$L")" ] && { report; exit 0; }
    [ $SECONDS -ge $((minutes * 60)) ] && [ -n "$(failed "$L")" ] && { report; exit 0; }
    kill -0 "$(cat "$L/run.pid" 2>/dev/null)" 2>/dev/null || { report; echo "run ended: $L"; exit 0; }
    [ "$(restarts "$L")" -gt 40 ] && stop "too many restarts in $L"
    df -k "$L" | awk 'NR==2{exit !($4 < 10*1024*1024)}' && stop "low disk"
  done
  sleep 30
done
