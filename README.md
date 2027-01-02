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
| a(7) ≥ 16 | no graph on fewer than 16 vertices works: Lean 4 theorem `a7_ge_16` (`lean7/`), which uses only K_7, K_{1,6} and the 15 targets in `code/a7/targets15.txt`; four SAT refutations, LRAT proofs (97,185 steps) checked inside Lean by Std's verified checker and again by `code/lrat_check.py`. A second version, `a7_ge_16_kernel` (`lean7k/`), checks the same proofs in the Lean kernel, with the standard axioms only | checked |

So a(6) = 13 and 16 ≤ a(7) ≤ 17. The a(7) ≥ 14 and a(7) ≥ 15 rows are kept as independent, weaker checks with
a different encoder.

Prior bounds: 10 ≤ a(6) ≤ 14 and 12 ≤ a(7) ≤ 18. The upper bounds come from Trimble's universal graphs for
*all* graphs (arXiv:2109.00075, f(6) = 14, f(7) ≤ 18). The lower bounds hold because K_n and the star
K_{1,n−1} must both appear and share at most two vertices. No earlier work on the connected case for
n ≥ 6 was found (OEIS, Trimble's paper and repository, Math.SE question 75209).

Zhang and Szeider (CP 2023, [doi:10.4230/LIPIcs.CP.2023.39](https://doi.org/10.4230/LIPIcs.CP.2023.39)) show
with SAT that a graph containing *all* 7-vertex graphs has more than 16 vertices, so 17 ≤ f(7) ≤ 18 with
Trimble's upper bound. That is a different sequence (OEIS A097911). A graph containing the connected graphs
need not contain the others, so their lower bound does not imply the one proved here.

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

**Encoding for a(7) ≥ 16** (`code/a7/enc15.py`; the argument is written out in [PROOF_a7.md](PROOF_a7.md)).
Every universal graph contains K_7 and an induced star K_{1,6}. The six leaves are pairwise non-adjacent, so
at most one of them lies in the K_7. After relabelling, the K_7 is on vertices 0..6 and the star is in one of
four placements: A (centre in the K_7, leaves outside), B (centre and one leaf in the K_7), C (centre and
leaves outside), D (centre outside, one leaf in the K_7). For each placement, a CNF with edge variables for a
15-vertex host and embedding variables for 15 further target graphs is unsatisfiable. A and C need only the
placement. B and D also use two symmetry arguments:
1. In a host that minimises the 7 × 8 adjacency matrix between the K_7 and the other vertices, neighbouring
   interchangeable columns are in lexicographic order, and so are neighbouring interchangeable rows. Two
   outside vertices are interchangeable if both are leaves or neither belongs to the star; two K_7 vertices
   are interchangeable if neither belongs to the star.
2. For every target, the lexicographically least embedding satisfies one order constraint for each
   automorphism in a stabiliser chain.

Fewer than 15 vertices are handled by adding isolated vertices. The four refutations were found by CaDiCaL and
shortened by `code/a7/prove.py` to 97,185 LRAT steps (27 MB).

**Lean 4 certificate for a(7) ≥ 16** (`lean7/`, Lean 4.34.1, core and Std only, no Mathlib; details in
[lean7/README.md](lean7/README.md)).
- `Basic.lean` states the claim (`Claim7`) with the same definitions as `lean/Statement.lean`; read this
  file to audit it. `Main.lean` ends with `theorem a7_ge_16 : Claim7`.
- `Place.lean` proves the padding, the relabelling and the four placements.
- `HostSym.lean` and `TargetSym.lean` prove the two symmetry arguments.
- `Enc.lean` defines the four CNFs in Lean and `Faith.lean` proves faithfulness: the assignment read off
  a 15-vertex host that has the placement, the embeddings and (for B and D) the two orderings satisfies the
  CNF of that placement. The Python encoder is not trusted; `Export.lean` prints the same
  four files, byte for byte.
- `Unsat.lean` embeds the four LRAT proofs and checks them against those definitions with Std's verified
  checker via `native_decide`, which adds four native-evaluation axioms. Everything else is checked by the
  kernel with the standard axioms.
- `build.sh` also runs `Audit.lean`, which inspects the compiled environment (statement, axioms, no
  `implemented_by` or similar in the project), and replays the modules with `leanchecker`. See CHECKS.txt
  for the build status and `#print axioms` output.

**The same theorem without compiled code** (`lean7k/`, Lean 4.34.1; details in [lean7k/README.md](lean7k/README.md)).
`a7_ge_16_kernel : Claim7` uses eight modules of `lean7/` (`Basic`, `Place`, `Enc`, `Sem`, `Layout`, `Faith`, `HostSym`,
`TargetSym`), but not `Unsat.lean` and `Main.lean`, which depend on `native_decide`. The four LRAT proofs are
checked by a small checker that the Lean kernel evaluates itself, so the axioms are
`propext`, `Classical.choice` and `Quot.sound`. It takes much longer to build than `lean7/`.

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
CADICAL=/path/to/cadical sh reproduce.sh          # witnesses, validation, all three LRAT checks (about 4 min; writes about 0.7 GB to code/runs)
CADICAL=/path/to/cadical sh lean/build.sh         # Lean certificate for a(6) = 13 (about 20 min, mostly the kernel check of 32,768 cases)
sh reproduce_a7.sh                                # a(7) >= 16 outside Lean: the four CNFs and LRAT checks in Python (about 10 s)
CADICAL=/path/to/cadical sh reproduce_a7.sh       # the same, plus fresh refutations and encoder tests on a(5), a(6) (about 1.5 min)
sh lean7/build.sh                                 # Lean certificate for a(7) >= 16 (about 40 s; needs only Lean 4.34.1 on PATH)
sh lean7k/build.sh /new/dir                       # the same theorem checked by the kernel alone (about 50 min, then an hour of replay; Lean 4.34.1 and Python)
```
`lean7/build.sh` needs nothing outside `lean7/`. It writes to `lean7/build` and stops if that directory exists
and is not empty: delete it before a second run, or name a new directory (`sh lean7/build.sh /new/empty/dir`).
[reproduce_a7.sh](reproduce_a7.sh) reads the proof files and CNF hashes in `lean7/` and does not run Lean.
Neither needs `reproduce.sh`. `lean7k/build.sh` reads `lean7/` and `code/a7/`; its argument must be a directory that
does not exist yet.

Tested on macOS (Apple Silicon), Python 3.9.6, CaDiCaL 2.1.2. `lean7/build.sh` was also run on Linux x86_64.

`SHA256SUMS` lists the sha256 of every other file of the repository (`shasum -a 256 -c SHA256SUMS`).

## Limits
- One SAT solver was used. The Python encoders are unverified; the Lean CNFs close that gap for a(6) = 13
  and for a(7) ≥ 16, not for the a(7) ≥ 14 and a(7) ≥ 15 rows.
- The Lean `claim` (a(6) = 13) depends on one `native_decide` evaluation and `a7_ge_16` on four. For these the Lean
  compiler and runtime are trusted as well as the kernel. `a7_ge_16_kernel` needs no such
  evaluation for a(7) ≥ 16; it relies on the kernel, including its arithmetic on large numbers. A
  kernel-only check of the a(6) ≥ 13 proof was not attempted.
- The Lean 4.34.1 program files used were not compared with the hashes of the official release.
- No human has reviewed the proofs line by line. The a(7) ≥ 16 proofs were audited by AI agents only.
- a(7) is 16 or 17; work in progress.

## References for the SAT tools

The lower bounds are refutations found by CaDiCaL [1], with proofs in the LRAT format [2].

1. A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks, F. Pollitt. CaDiCaL 2.0.
   *Computer Aided Verification* (CAV 2024), 133–152, 2024.
   [doi:10.1007/978-3-031-65627-9_7](https://doi.org/10.1007/978-3-031-65627-9_7)
2. L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, M. Kaufmann, P. Schneider-Kamp. Efficient Certified RAT Verification.
   *Automated Deduction – CADE 26*, 220–236, 2017.
   [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14)
