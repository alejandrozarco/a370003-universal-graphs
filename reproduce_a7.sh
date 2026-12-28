#!/bin/sh
# Reproduce the SAT side of a(7) >= 16 (see PROOF_a7.md). Needs Python 3.9+ only; under 1 minute.
# With CADICAL=/path/to/cadical (tested with 2.1.2) it also re-solves the four CNFs and re-derives a(5) = 9 and
# a(6) = 13 with the same encoder; about 1 to 2 minutes more.
# This script checks the four CNFs and the four LRAT proofs with Python programs. The Lean proof (lean7/build.sh)
# checks the same proof files against its own definition of the CNFs and does not depend on anything run here.
# Optional link between the two, after this script:  REFCNF="$PWD/code/runs/a7" sh lean7/build.sh /new/empty/dir
# compares the CNFs written here byte for byte with the ones printed by Lean.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
C=code/a7
R=code/runs/a7        # only *.cnf and *.lrat are written here (both ignored by git)
mkdir -p $R
rm -f $R/*.cnf $R/fresh/*.cnf $R/fresh/*.lrat

echo "== 1. CNFs: written by the Python encoder, compared with the sha256 of the CNFs printed by Lean (lean7/cnf.sha256)"
python3 $C/enc15.py proof $R
python3 -I - $R lean7/cnf.sha256 <<'PY'
import sys, hashlib
d, ref = sys.argv[1:3]; n = bad = 0
for line in open(ref):
    h, name = line.split(); n += 1
    got = hashlib.sha256(open(d + "/" + name, "rb").read()).hexdigest()
    print(f"{name}: {'OK' if got == h else 'MISMATCH (got ' + got + ')'}"); bad += got != h
sys.exit(1 if bad or n != 4 else 0)
PY

echo "== 2. shipped proofs lean7/proofs/X.lrat: checked against these CNFs by code/lrat_check.py (a few seconds)"
for x in A B C D; do
  printf '%s: ' $x
  python3 -I code/lrat_check.py $R/$x.cnf lean7/proofs/$x.lrat
done

if [ -n "${CADICAL:-}" ]; then
  echo "== 3. fresh proofs: CaDiCaL, trim, core re-solving (code/a7/prove.py; about 1 minute), then checked again"
  python3 $C/prove.py $R/fresh
  for x in A B C D; do
    cmp $R/$x.cnf $R/fresh/$x.cnf
    printf '%s (fresh proof): ' $x
    python3 -I code/lrat_check.py $R/$x.cnf $R/fresh/$x.lrat
  done
else
  echo "== 3. skipped: set CADICAL=/path/to/cadical to re-solve the four CNFs from scratch"
fi

echo "== 4. encoder self-test (code/a7/selftest.py)"
python3 $C/selftest.py

echo "reproduce_a7: all steps passed"
