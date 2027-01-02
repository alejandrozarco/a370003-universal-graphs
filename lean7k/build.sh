#!/bin/sh
# Kernel-only Lean proof of a(7) >= 16 (see README.md), from scratch.
#
#   sh lean7k/build.sh NEWDIR              Lean 4.34.1 on PATH (or LEAN=/path/to/bin/lean) and Python 3.9+
#
# NEWDIR must not exist; all output goes there. One process at a time; placement B takes most of the time.
# Steps (any failure stops with a non-zero exit status):
#   1. write the four CNFs (code/a7/enc15.py), compare them with lean7/cnf.sha256, convert lean7/proofs/X.lrat with gen.py
#      (nothing in this step is trusted: a wrong file can make the build fail, but cannot prove a false statement);
#   2. compile the eight modules of lean7/ that the proof needs, then the modules of this directory;
#   3. require the axiom report of a7_ge_16_kernel to be exactly propext, Classical.choice, Quot.sound;
#   4. leanchecker --fresh KMain: replay the theorem and everything imported, Lean's own library included, in the kernel.
#      (An axiom report alone does not show that every declaration went through the kernel; this step does.)
# REPLAY=no skips step 4.
set -eu
unset CDPATH
[ $# -eq 1 ] && [ ! -e "$1" ] || { echo "usage: sh lean7k/build.sh NEWDIR   (NEWDIR must not exist)"; exit 1; }
mkdir -p "$1/data"; OUT="$(cd "$1" && pwd)"
LEAN="${LEAN:-lean}"; case "$LEAN" in /*) ;; */*) LEAN="$PWD/$LEAN" ;; esac
cd "$(dirname "$0")"; HERE="$PWD"; L7="$HERE/../lean7"; A7="$HERE/../code/a7"
"$LEAN" --version | grep "version 4\.34\.1," || { echo "FAILED: Lean 4.34.1 is required (delete NEWDIR before running again)"; exit 1; }
BIN="$("$LEAN" --print-prefix)/bin"; LEAN="$BIN/lean"
[ -x "$BIN/lean" ] && [ -x "$BIN/leanchecker" ] || { echo "FAILED: lean / leanchecker not found in $BIN"; exit 1; }
if command -v shasum >/dev/null 2>&1; then SHA="shasum -a 256"; else SHA="sha256sum"; fi
export LEAN_PATH="$OUT" KDATA="$OUT/data" PYTHONDONTWRITEBYTECODE=1

echo "== proof data"
(cd "$L7/proofs" && $SHA -c SHA256SUMS)
python3 "$A7/enc15.py" proof "$OUT/data" > /dev/null
(cd "$OUT/data" && $SHA -c "$L7/cnf.sha256")
for x in A B C D; do python3 -I "$HERE/gen.py" "$OUT/data/$x.cnf" "$L7/proofs/$x.lrat" "$OUT/data/$x.txt"; done

compile() {     # compile DIR MODULE
  cd "$1"; s=$(date +%s)
  if "$LEAN" -o "$OUT/$2.olean" "$2.lean" > "$OUT/$2.log" 2>&1; then st=0; else st=$?; fi
  cat "$OUT/$2.log"
  if [ $st -ne 0 ] || grep -q "error\|warning" "$OUT/$2.log"; then echo "FAILED: $2 (exit $st)"; exit 1; fi
  [ -s "$OUT/$2.olean" ] || { echo "FAILED: $2 (no .olean written)"; exit 1; }
  echo "== $2 ok ($(( $(date +%s) - s )) s)"
}
for m in Basic Place Enc Sem Layout Faith HostSym TargetSym; do compile "$L7" $m; done
for m in KCheck KRun KA KC KD KB KMain; do compile "$HERE" $m; done

echo "== axioms"
tr '\n' ' ' < "$OUT/KMain.log" | tr -s ' ' > "$OUT/KMain.line"
grep -q "^'A370003.K.a7_ge_16_kernel' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/KMain.line" || { echo "FAILED: unexpected axiom report"; exit 1; }
grep -q "A370003.K.a7_ge_16_kernel : A370003.Claim7" "$OUT/KMain.line" || { echo "FAILED: unexpected statement"; exit 1; }
echo "a7_ge_16_kernel : Claim7, standard axioms only"

if [ "${REPLAY:-yes}" = no ]; then echo "build.sh: compiled; replay skipped"; exit 0; fi
echo "== leanchecker --fresh KMain"; s=$(date +%s)
PATH="$BIN:$PATH" "$BIN/leanchecker" --fresh KMain
echo "replayed without error ($(( $(date +%s) - s )) s)"
echo "build.sh: all steps passed"
