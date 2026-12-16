#!/bin/sh
# Build the Lean certificate for a(6) = 13. Needs Lean 4.34.1 (core + Std only) on PATH and CADICAL.
# Prints #print axioms for upper, claim_of_unsat and claim at the end.
# On Darwin the definitions used by the native_decide in Unsat.lean are compiled to C by Lean and
# loaded with --load-dynlib (acceleration only; no handwritten code). Use --plain to skip it.
set -eu
cd "$(dirname "$0")"
: "${CADICAL:?set CADICAL to a cadical binary}"
lean --version
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d"
# Lean's exit status decides: any error stops the build (output filtered only for display).
mk() {
  m=$1; shift; echo "Checking $m"
  if /usr/bin/time -p lean "$@" -o "$d/$m.olean" "$PWD/$m.lean" > "$d/$m.log" 2>&1; then st=0; else st=$?; fi
  grep -v -E '^(user|sys) ' "$d/$m.log" || true
  if [ "$st" -ne 0 ]; then echo "FAILED: $m (exit $st)"; exit 1; fi
}
for m in Statement Codes RepsData Relabel Encoding; do mk $m -c "$d/$m.c"; done
echo "Exporting the CNF from Lean"
lean --run Export.lean theCNF.cnf
shasum -a 256 theCNF.cnf
"$CADICAL" -q --lrat --binary=false theCNF.cnf theCNF.lrat >/dev/null || [ $? -eq 20 ]
shasum -a 256 theCNF.lrat
if [ "$(uname -s)" = Darwin ] && [ "${1:-}" != "--plain" ]; then
  /usr/bin/clang -O3 -dynamiclib -undefined dynamic_lookup -I"$(lean --print-prefix)/include" \
    "$d"/Statement.c "$d"/Codes.c "$d"/RepsData.c "$d"/Relabel.c "$d"/Encoding.c -o "$d/libcnf.dylib"
  mk Unsat --load-dynlib="$d/libcnf.dylib"
else
  mk Unsat
fi
for m in UpperData Upper Main; do mk $m; done
echo "Lean certificate built"
