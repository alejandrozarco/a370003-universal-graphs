#!/bin/sh
# usage: sh ls_race.sh k N seconds seed1 seed2 ...  — runs seeds in parallel; first success stops the rest.
cd "$(dirname "$0")"
k=$1; N=$2; T=$3; shift 3
pids=""
for s in "$@"; do
  ${BIN:-./ls} "$k" "$N" "$s" "$T" "ls_runs/${TAG:-}k${k}_N${N}_s$s.edges" > "ls_runs/${TAG:-}k${k}_N${N}_s$s.log" 2>&1 &
  pids="$pids $!"
done
while :; do
  for f in ls_runs/${TAG:-}k${k}_N${N}_s*.edges; do
    [ -f "$f" ] && { kill $pids 2>/dev/null; echo "FOUND $f"; python3 -I verify.py "$k" "$f" | tail -1; exit 0; }
  done
  alive=0; for p in $pids; do kill -0 "$p" 2>/dev/null && alive=1; done
  [ $alive -eq 0 ] && { echo "k=$k N=$N: none found in ${T}s"; grep -h best= ls_runs/${TAG:-}k${k}_N${N}_s*.log | tail -2; exit 1; }
  sleep 5
done
