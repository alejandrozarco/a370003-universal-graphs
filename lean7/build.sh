#!/bin/sh
# Build and audit the Lean proof of a(7) >= 16 (OEIS A370003) from scratch. About 40 s.
#
#   sh lean7/build.sh [OUTDIR]                 Lean 4.34.1 on PATH   (or: LEAN=/path/to/bin/lean sh lean7/build.sh [OUTDIR])
#
# Needs Lean 4.34.1 (core + Std only; no Mathlib, no lake) and a POSIX shell with shasum or sha256sum. Nothing else:
# no SAT solver, no Python, no file outside this directory. OUTDIR (default: lean7/build) must not exist or must be
# empty: no .olean file is ever reused and no step can be switched off.
#
# Steps (any failure stops the build with a non-zero exit status):
#   1. check the four LRAT proof files against proofs/SHA256SUMS;
#   2. compile every module in dependency order; an error or a warning (in particular "declaration uses `sorry`")
#      fails the build; right after Enc, print the four CNFs from Lean (Export.lean) into OUTDIR/cnf and compare
#      them with cnf.sha256 (the hashes of the files written by the Python reference encoder); if REFCNF is set to
#      a directory, also compare them byte for byte with REFCNF/{A,B,C,D}.cnf;
#   3. Axioms.lean: `#print axioms`; the report for a7_ge_16 must be exactly the expected one (see below);
#   4. Audit.lean: environment-level audit of everything a7_ge_16 depends on, must end with AUDIT OK;
#   5. fail if the proof modules contain a forbidden keyword outside comments, other than the four native_decide
#      lines of Unsat.lean;
#   6. replay all modules with leanchecker, the stand-alone kernel checker shipped with Lean.
set -eu
# relative paths given by the caller refer to the caller's directory
case "${1:-}" in
  "") OUT="" ;;
  /*) OUT="$1" ;;
  *)  OUT="$PWD/$1" ;;
esac
LEAN="${LEAN:-lean}"
case "$LEAN" in /*) ;; */*) LEAN="$PWD/$LEAN" ;; esac
case "${REFCNF:-}" in ""|/*) ;; *) REFCNF="$PWD/$REFCNF" ;; esac
cd "$(dirname "$0")"
SRC="$PWD"
[ -n "$OUT" ] || OUT="$SRC/build"
if [ -e "$OUT" ]; then
  if [ ! -d "$OUT" ] || [ -n "$(ls -A "$OUT")" ]; then echo "FAILED: $OUT exists and is not an empty directory"; exit 1; fi
fi
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
export LEAN_PATH="$OUT"

# toolchain: lean and leanchecker from the same installation
"$LEAN" --version
"$LEAN" --version | grep -q "version 4\.34\.1," || { echo "FAILED: Lean 4.34.1 is required"; exit 1; }
BIN="$("$LEAN" --print-prefix)/bin"
[ -x "$BIN/lean" ] && [ -x "$BIN/leanchecker" ] || { echo "FAILED: lean / leanchecker not found in $BIN"; exit 1; }
LEAN="$BIN/lean"
if command -v shasum >/dev/null 2>&1; then SHA="shasum -a 256"; else SHA="sha256sum"; fi

MODS="Basic Place PlaceCheck Enc Sem Layout Unsat Faith HostSym TargetSym Main"
PROOFMODS="Basic Place Enc Sem Layout Unsat Faith HostSym TargetSym Main"

echo "== sources (sha256)"
$SHA Basic.lean Place.lean PlaceCheck.lean Enc.lean Export.lean Sem.lean Layout.lean Unsat.lean Faith.lean \
  HostSym.lean TargetSym.lean Main.lean Axioms.lean Audit.lean build.sh cnf.sha256 proofs/SHA256SUMS | tee "$OUT/sources.sha256"

echo "== proof files"
(cd "$SRC/proofs" && $SHA -c SHA256SUMS)

# run_lean LOGNAME ARGS...: run lean, all output to $OUT/LOGNAME.log, wall time to $OUT/LOGNAME.time
run_lean() {
  name=$1; shift
  if [ -x /usr/bin/time ]; then
    if /usr/bin/time -p -o "$OUT/$name.time" "$LEAN" "$@" > "$OUT/$name.log" 2>&1; then st=0; else st=$?; fi
    echo "   ($(awk '/^real/{print $2}' "$OUT/$name.time") s)"
  else
    if "$LEAN" "$@" > "$OUT/$name.log" 2>&1; then st=0; else st=$?; fi
  fi
  return $st
}

for m in $MODS; do
  echo "== $m"
  if run_lean "$m" -o "$OUT/$m.olean" "$SRC/$m.lean"; then st=0; else st=$?; fi
  if [ "$m" = PlaceCheck ]; then
    grep -c "depends on axioms\|does not depend on any axioms" "$OUT/$m.log" | sed 's/$/ axiom reports (see PlaceCheck.log)/'
  else cat "$OUT/$m.log"; fi
  if [ "$st" -ne 0 ]; then echo "FAILED: $m (exit $st)"; cat "$OUT/$m.log"; exit 1; fi
  if grep -q "error\|warning" "$OUT/$m.log"; then echo "FAILED: $m (error or warning in log)"; cat "$OUT/$m.log"; exit 1; fi
  if [ ! -s "$OUT/$m.olean" ]; then echo "FAILED: $m (no .olean written)"; exit 1; fi
  if [ "$m" = Enc ]; then
    echo "== Export (CNFs printed by Lean vs cnf.sha256)"
    mkdir "$OUT/cnf"
    "$LEAN" --run "$SRC/Export.lean" "$OUT/cnf"
    (cd "$OUT/cnf" && $SHA -c "$SRC/cnf.sha256")
    if [ -n "${REFCNF:-}" ]; then
      for x in A B C D; do
        cmp "$OUT/cnf/$x.cnf" "$REFCNF/$x.cnf" || { echo "FAILED: $x.cnf differs from $REFCNF/$x.cnf"; exit 1; }
      done
      echo "A B C D: exported CNFs are byte-identical to the files in $REFCNF"
    fi
  fi
done

echo "== Axioms"
run_lean Axioms "$SRC/Axioms.lean" || { cat "$OUT/Axioms.log"; echo "FAILED: Axioms"; exit 1; }
cat "$OUT/Axioms.log"
if grep -q "error\|warning" "$OUT/Axioms.log"; then echo "FAILED: Axioms (error or warning in log)"; exit 1; fi
# the last `depends on axioms` block is the one of a7_ge_16; it must be exactly this
awk '/A370003.a7_ge_16. depends on axioms/{p=1} p' "$OUT/Axioms.log" > "$OUT/a7_axioms.txt"
cat > "$OUT/a7_axioms.expected" <<'EOF'
'A370003.a7_ge_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 unsat_checkA._native.native_decide.ax_1_1,
 unsat_checkB._native.native_decide.ax_1_1,
 unsat_checkC._native.native_decide.ax_1_1,
 unsat_checkD._native.native_decide.ax_1_1]
EOF
cmp "$OUT/a7_axioms.txt" "$OUT/a7_axioms.expected" || { echo "FAILED: unexpected axiom report for a7_ge_16"; exit 1; }
grep -q "^a7_ge_16 : Claim7$" "$OUT/Axioms.log" || { echo "FAILED: a7_ge_16 : Claim7 not confirmed"; exit 1; }
echo "a7_ge_16 : Claim7, axioms as expected (3 standard + 4 native_decide), no sorryAx"

echo "== Audit (environment-level)"
run_lean Audit "$SRC/Audit.lean" || { cat "$OUT/Audit.log"; echo "FAILED: Audit"; exit 1; }
cat "$OUT/Audit.log"
if grep -q "error\|warning" "$OUT/Audit.log"; then echo "FAILED: Audit (error or warning in log)"; exit 1; fi
[ "$(tail -n 1 "$OUT/Audit.log")" = "AUDIT OK" ] || { echo "FAILED: Audit did not end with AUDIT OK"; exit 1; }

echo "== forbidden keywords"
# Source lines of the proof modules that mention a forbidden keyword; comment lines starting with `--` and lines
# quoting `sorry` / `native_decide` in backticks are left out. Must be exactly the four native_decide lines.
P=""; for m in $PROOFMODS; do P="$P $m.lean"; done
grep -n -E '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|opaque|partial|axiom)\b' $P \
  | grep -v -E '^[A-Za-z]+\.lean:[0-9]+:(\s*--|.*`sorry`|.*`native_decide`)' > "$OUT/keywords.txt" || true
cat "$OUT/keywords.txt"
cat > "$OUT/keywords.expected" <<'EOF'
Unsat.lean:44:theorem unsat_checkA : unsatCheckA = true := by native_decide
Unsat.lean:45:theorem unsat_checkB : unsatCheckB = true := by native_decide
Unsat.lean:46:theorem unsat_checkC : unsatCheckC = true := by native_decide
Unsat.lean:47:theorem unsat_checkD : unsatCheckD = true := by native_decide
EOF
cmp "$OUT/keywords.txt" "$OUT/keywords.expected" || { echo "FAILED: forbidden keyword in a proof module"; exit 1; }
echo "forbidden keywords: only the four native_decide lines of Unsat.lean"

echo "== leanchecker"
# leanchecker starts `lean` itself, so the toolchain directory must be on PATH; it takes module names
PATH="$BIN:$PATH" "$BIN/leanchecker" $MODS
echo "leanchecker: $MODS replayed without error"
echo "build.sh: done ($OUT)"
