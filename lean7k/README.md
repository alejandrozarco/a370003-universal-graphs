# a(7) ≥ 16 checked by the Lean kernel alone (OEIS A370003)

`KMain.lean` proves

```lean
theorem a7_ge_16_kernel : Claim7
```

`Claim7` is the statement in `../lean7/Basic.lean`; that file is used here, not copied. The axioms are `propext`,
`Classical.choice` and `Quot.sound`.

`../lean7/` proves the same statement in under a minute, but runs four large checks as compiled code (`native_decide`), so
it also trusts the Lean compiler and runtime. Here the kernel (the small part of Lean that checks every proof step)
evaluates those checks itself. Everything else (the four placements, the symmetry arguments, the formulas and their
faithfulness) is taken from `../lean7/`.

Status: written by an AI assistant on the depositor's instructions (see `../AI_DISCLOSURE.md`), reviewed by AI agents.
No human has reviewed it line by line.

## How it works

A clause is a number whose binary digits mark its literals. To check a derivation step, start from "all literals of the
new clause are false", go through the hinted clauses in order, and record the literal each one forces; the last one must
have no literal left. Each move is a few operations on natural numbers, which the kernel does fast.

| file | role |
|---|---|
| `KCheck.lean` | the checker (`rup`, `run`, `inp`) and the proof that it is correct |
| `KRun.lean` | the command `kernel_refute`: reads a proof file and gives it to the kernel in segments. Not trusted |
| `KA.lean` … `KD.lean` | the four placements |
| `KMain.lean` | the theorem |
| `gen.py` | converts `../lean7/proofs/X.lrat` to the format `KRun.lean` reads. Not trusted |
| `build.sh` | builds everything from scratch and replays it |
| `mutation_test.py` | damages the data of placement C in five ways; the kernel must refuse each |
| `port.sh`, `MiniCNF.lean` | `port.sh` writes a copy of the proof that uses `MiniCNF.lean` in place of Std's formula type, for Lean 4.35.0-rc3 and the external checkers in `../CHECKS.txt` |

Why a wrong proof file cannot do harm: the theorems in `KCheck.lean` hold for every table of clauses and every list of
hints. A hint is stored as a distance back from the current step, so it can only name a clause already established. The
input clauses are compared with the Lean definition `cnf X`, not with a file. And every declaration `KRun.lean` adds goes
through the kernel.

## What is trusted

- The Lean kernel, including its built-in arithmetic on large natural numbers.
- The Lean 4.34.1 program files, which contain the kernel. They were not compared with the official hashes.
- The definitions in `../lean7/Basic.lean`, which have to say what is meant.

Not trusted: the SAT solver, the proof files, `gen.py`, `KRun.lean` and the Python encoder. No check is accepted because
compiled code returned true (there is no `native_decide`).

## Build

```
sh lean7k/build.sh NEWDIR                    # Lean 4.34.1 on PATH (or LEAN=/path/to/bin/lean) and Python 3.9+
REPLAY=no sh lean7k/build.sh NEWDIR          # without the final replay
python3 lean7k/mutation_test.py NEWDIR /path/to/bin/lean
```

`build.sh` reads `../lean7/` and `../code/a7/`. NEWDIR must be a directory that does not exist yet. `mutation_test.py`
needs the real 4.34.1 program, not an elan shim: `$(lean --print-prefix)/bin/lean`, run inside `lean7k/`.

Times on a 12-core Apple Silicon Mac that was busy with other work: placement A 28 s, C 21 s, D 215 s, B 2785 s
(46 min), the other modules together under 20 s, the final replay 3333 s (56 min). `REPLAY=no` leaves the replay out.

The last step replays the theorem and everything it imports with `leanchecker --fresh`. The axiom report alone would not
show that every declaration went through the kernel. Results of the runs are in `../CHECKS.txt`.
