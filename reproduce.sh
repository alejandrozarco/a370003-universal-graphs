#!/bin/sh
# Reproduce the computational claims of README.md other than a(7) >= 16 (for that one see reproduce_a7.sh
# and lean7/build.sh). Needs Python 3.9+, a C compiler and CaDiCaL
# (set CADICAL=/path/to/cadical; tested with 2.1.2). About 3 minutes plus the a(7) >= 14 and a(7) >= 15 proof checks.
set -eu
cd "$(dirname "$0")"
: "${CADICAL:?set CADICAL to a cadical binary}"
export CADICAL
C=code
echo "== witnesses (independent checker)"
python3 -I $C/verify.py 6 witnesses/a6_universal_13.edges
python3 -I $C/verify.py 7 witnesses/a7_universal_17.edges

echo "== encoder validation on known terms a(3..5), then a(6)"
for c in 3:3 3:4 4:6 4:7 5:8 5:9 6:12 6:13; do
  sh $C/solve.sh "${c%:*}" "${c#*:}" 3600 | grep -E 'SAT|UNSAT|UNKNOWN|UNIVERSAL'
done

echo "== a(6) > 12: LRAT proof checked independently"
"$CADICAL" -q --lrat --binary=false $C/runs/c6_N12.cnf $C/runs/c6_N12.lrat >/dev/null || [ $? -eq 20 ]
python3 -I $C/lrat_check.py $C/runs/c6_N12.cnf $C/runs/c6_N12.lrat

echo "== a(7) > 13: LRAT proof checked independently (several minutes)"
python3 -B $C/encode.py 7 13 $C/runs/c7_N13.cnf
"$CADICAL" -q --lrat --binary=false $C/runs/c7_N13.cnf $C/runs/c7_N13.lrat >/dev/null || [ $? -eq 20 ]
python3 -I $C/lrat_check.py $C/runs/c7_N13.cnf $C/runs/c7_N13.lrat

echo "== a(7) > 14: the 12 frozen targets alone admit no 14-vertex host; LRAT proof checked independently"
python3 -B $C/encode.py 7 14 $C/runs/c7_N14_sub.cnf --targets witnesses/a7_N14_unsat_targets.txt
echo "9a8ea94f976cd99a143e9f925a1b0b9a76df8a75864053c7f1c2394219a1ad88  $C/runs/c7_N14_sub.cnf" | shasum -a 256 -c
"$CADICAL" -q --lrat --binary=false $C/runs/c7_N14_sub.cnf $C/runs/c7_N14_sub.lrat >/dev/null || [ $? -eq 20 ]
python3 -I $C/lrat_check.py $C/runs/c7_N14_sub.cnf $C/runs/c7_N14_sub.lrat
