# Induced-universal graphs for connected graphs: OEIS A370003

A370003(n) is the least number of vertices of a graph containing every connected n-vertex graph as an
induced subgraph. Known terms before this work: 1, 2, 4, 7, 9 (n = 1..5).

Status: **computation records, not peer reviewed.** Produced with an AI assistant (Claude) under the
direction of the depositor; see [AI_DISCLOSURE.md](AI_DISCLOSURE.md).

| claim | evidence | status |
|---|---|---|
| a(6) ≤ 13 | `witnesses/a6_universal_13.g6` (`L~~wPLESanZJxb`): all 112 classes found by `verify.py`; kernel-checked in `lean/Upper.lean` | checked |
| a(6) ≥ 13 | no 12-vertex graph works: SAT refutation, LRAT proof accepted by `code/lrat_check.py` | checked |
| a(7) ≤ 17 | `witnesses/a7_universal_17.g6` (`PWx^hoyAzlRRFbviaz~HRBfS`): all 853 classes found by `verify.py` | checked |
| a(7) ≥ 14 | no 13-vertex graph works: SAT refutation (3.5M clauses), LRAT proof (1.4M steps) accepted by `code/lrat_check.py` | checked |
| a(7) ≥ 15 | no 14-vertex graph contains even the 12 targets in `witnesses/a7_N14_unsat_targets.txt` (found by `code/cegar.py`): SAT refutation, LRAT proof (971,542 steps) accepted by `code/lrat_check.py` | checked |

Prior bounds: 10 ≤ a(6) ≤ 14 and 12 ≤ a(7) ≤ 18. The upper bounds come from Trimble's universal graphs for
*all* graphs (arXiv:2109.00075, f(6) = 14, f(7) ≤ 18). The lower bounds hold because K_n and the star
K_{1,n−1} must both appear and share at most two vertices. No earlier work on the connected case for
n ≥ 6 was found (OEIS, Trimble's paper and repository, Math.SE question 75209).

## Method

**Encoding** (`code/encode.py`). Edge variables for a host graph H on N vertices. Every connected target
graph gets one-hot variables for an injective map, with clauses forcing adjacency and non-adjacency to
be preserved. Two symmetry-breaking steps, both valid because any universal H can be relabelled:
1. A copy of K_n is placed on vertices 0..n−1.
2. The remaining vertices are sorted lexicographically by adjacency to that copy.

The a(6) refutation also holds without step 2. The encoder reproduces a(3)=4, a(4)=7 and a(5)=9:
SAT at a(n), UNSAT at a(n)−1.

**Checking.**
- `code/verify.py` is a brute-force checker that shares no code with the encoder. It canonicalises every
  connected induced n-subgraph and compares the class count with OEIS A001349. It rejects graphs with
  one edge removed.
- `code/lrat_check.py` is a small LRAT checker written independently of the solver. It accepts only
  unit-propagation (RUP) steps, and it rejects a corrupted proof.

**Search for upper bounds** (`code/ls_w.c`). Simulated annealing over edge flips. The score counts the
classes present, and the weights of missing classes grow whenever the search stalls.

**Lean 4 certificate for a(6) = 13** (`lean/`, Lean 4.34.1, core and Std only, no Mathlib).
- `Statement.lean` states the claim with plain definitions; read this file to audit it.
- `Upper.lean` checks the witness in the kernel. Each of the 2^15 graphs on six vertices gets either
  a disconnecting cut or an explicit embedding. The table is checked in 32 chunks of 1,024 entries,
  one kernel term per chunk (a single term for the whole table did not finish in 15 hours).
- `Relabel.lean` proves the padding and the K_6 relabelling.
- `Encoding.lean` defines the CNF in Lean and proves faithfulness (`lower_of_unsat`).
- `Export.lean` prints that exact CNF, so the refuted formula is the one in the theorem.
- `Unsat.lean` checks the LRAT proof with Std's verified checker (`LRAT.check_sound`) via
  `native_decide`, which adds one native-evaluation axiom.
- `claim_of_unsat` uses only the standard axioms. See CHECKS.txt for the build status and
  `#print axioms` output.

## Reproduce
```
CADICAL=/path/to/cadical sh reproduce.sh          # witnesses, validation, all three LRAT checks
CADICAL=/path/to/cadical sh lean/build.sh         # Lean certificate (about 20 min, mostly the kernel check of 32,768 cases)
```
Tested on macOS (Apple Silicon), Python 3.9.6, CaDiCaL 2.1.2.

## Limits
- One SAT solver and one encoder were used. The Python encoder is unverified; the Lean CNF closes that gap
  for a(6) only.
- The Lean `claim` depends on one `native_decide` evaluation. A kernel-only check of the
  212,327-step proof was not attempted.
- a(7) is open (15 ≤ a(7) ≤ 17): the 15- and 16-vertex searches had not found a graph when this was written.

## References for the SAT tools

The lower bounds are refutations found by CaDiCaL [1], with proofs in the LRAT format [2].

1. A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks, F. Pollitt. CaDiCaL 2.0.
   *Computer Aided Verification* (CAV 2024), 133–152, 2024.
   [doi:10.1007/978-3-031-65627-9_7](https://doi.org/10.1007/978-3-031-65627-9_7)
2. L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, M. Kaufmann, P. Schneider-Kamp. Efficient Certified RAT Verification.
   *Automated Deduction – CADE 26*, 220–236, 2017.
   [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14)
