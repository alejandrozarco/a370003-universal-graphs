#!/bin/sh
# usage: sh solve.sh n N [timeout_s] [extra encoder flags]
# Encodes, runs CaDiCaL, and on SAT decodes H and checks it with verify.py.
set -eu
n=$1; N=$2; T=${3:-600}; shift 2; [ $# -gt 0 ] && shift; FLAGS="$*"
here=$(cd "$(dirname "$0")" && pwd)
CADICAL=${CADICAL:-cadical}
out="$here/runs"; mkdir -p "$out"
base="$out/c${n}_N${N}"
python3 -B "$here/encode.py" "$n" "$N" "$base.cnf" $FLAGS
set +e
/usr/bin/time -p "$CADICAL" -q -t "$T" "$base.cnf" > "$base.out" 2> "$base.time"
rc=$?
set -e
secs=$(awk '/^real/{print $2}' "$base.time")
case $rc in
  10) python3 -I - "$base" "$N" <<'EOF'
import sys
base, N = sys.argv[1], int(sys.argv[2])
true = set()
for line in open(base + ".out"):
    if line.startswith("v"):
        true |= {int(x) for x in line.split()[1:] if int(x) > 0}
edges = []
for line in open(base + ".cnf.edges"):
    u, v, var = map(int, line.split())
    if var in true:
        edges.append((u, v))
with open(base + ".graph", "w") as f:
    f.write(f"{N} {len(edges)}\n")
    for u, v in edges:
        f.write(f"{u} {v}\n")
EOF
      echo "n=$n N=$N SAT in ${secs}s -> $base.graph"
      python3 -I "$here/verify.py" "$n" "$base.graph" ;;
  20) echo "n=$n N=$N UNSAT in ${secs}s" ;;
  *)  echo "n=$n N=$N UNKNOWN (rc=$rc) after ${secs}s" ;;
esac
