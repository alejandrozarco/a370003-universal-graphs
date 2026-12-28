# code/a7: the SAT side of a(7) ≥ 16

The argument is in `../../PROOF_a7.md`; the Lean proof is in `../../lean7/`. Nothing in this directory is
trusted by the Lean proof. Run everything with `sh reproduce_a7.sh` from the repository root.

| file | purpose |
|---|---|
| `enc15.py` | Reference encoder. Its docstring is the specification of the four CNFs (variables, layouts, clause order) with the soundness argument. `python3 enc15.py proof DIR` writes `DIR/{A,B,C,D}.cnf`; their sha256 is in `../../lean7/cnf.sha256`. |
| `targets15.txt` | K_7, K_{1,6} and the 15 target graphs, one per line as an edge list on vertices 0..6. |
| `prove.py` | How the proofs `../../lean7/proofs/*.lrat` were made: CaDiCaL with LRAT output, then `lrat_trim.py` and up to four rounds of `lrat_core.py`, then a check with `../lrat_check.py`. Needs `CADICAL`. |
| `lrat_trim.py` | Removes the proof steps the empty clause does not depend on. |
| `lrat_core.py` | Re-solves the input clauses a proof uses and maps the shorter proof back to the full formula. |
| `selftest.py` | Tests of the encoder: witness automorphisms of all chain pairs, known universal graphs satisfy the clauses, and (with `CADICAL`) a(5) = 9 and a(6) = 13 with the same flags. |

Python 3.9 or later, standard library only. CaDiCaL 2.1.2 was used.
