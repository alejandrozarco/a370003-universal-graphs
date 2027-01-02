#!/bin/sh
# port.sh NEWDIR DATADIR: write a copy of the kernel-only proof that uses MiniCNF.lean (plain lists) in place of Std's
# formula type, which changed after Lean 4.34. The copy is for Lean 4.35.0-rc3 and the external checkers; what was
# checked with it is recorded in CHECKS.txt. DATADIR = the data directory written by build.sh. Compile order in NEWDIR:
# Basic MiniCNF Place Enc Sem Layout Faith HostSym TargetSym KCheck KRun KA KC KD KB KMain
set -eu
unset CDPATH
[ $# -eq 2 ] && [ ! -e "$1" ] || { echo "usage: sh lean7k/port.sh NEWDIR DATADIR   (NEWDIR must not exist)"; exit 1; }
H="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$1/data"; cp "$2"/[ABCD].txt "$1/data/"
for m in Basic Place Enc Sem Layout Faith HostSym TargetSym; do F="$H/../lean7/$m.lean"; G="$1/$m.lean"
  sed -e 's/^import Std\.Sat\.CNF$/import MiniCNF/' -e 's/^open Std\.Sat$/open KSat/' "$F" > "$G"; done
cp "$H/MiniCNF.lean" "$1/"
for m in KCheck KRun KA KB KC KD KMain; do
  sed -e 's/^open Std\.Sat$/open KSat/' -e 's/``Std\.Sat\./``KSat./g' "$H/$m.lean" > "$1/$m.lean"; done
