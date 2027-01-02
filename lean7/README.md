# Lean 4 proof of a(7) ≥ 16 (OEIS A370003)

A370003(n) is the least number of vertices of a graph that contains every connected n-vertex graph as an
induced subgraph. This directory proves in Lean 4 that no graph on fewer than 16 vertices contains every
connected 7-vertex graph. It is a lower bound only: nothing here constructs a universal graph.

Lean 4.34.1, core and Std only (no Mathlib, no lake). No `sorry`. 14 source files (2,189 lines) and four LRAT
proof files (27 MB).

Status: written by an AI assistant on the depositor's instructions (see `../AI_DISCLOSURE.md`) and checked by
Lean as described below. The proof was also audited by AI agents. No human has reviewed it line by line.

## Statement

`Main.lean` ends with

```lean
theorem a7_ge_16 : Claim7
```

All definitions of the statement are in `Basic.lean` (38 lines, no proofs). Read that file to audit the claim.

```lean
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop
  | refl (a : Fin n) : Reach G a a
  | step {a b c : Fin n} : Reach G a b → G.adj b c = true → Reach G a c

def Connected {n : Nat} (G : Graph n) : Prop := ∀ a b, Reach G a b

def InducedIn {n N : Nat} (G : Graph n) (H : Graph N) : Prop :=
  ∃ f : Fin n → Fin N, (∀ i j, f i = f j → i = j) ∧ ∀ i j, H.adj (f i) (f j) = G.adj i j

def Universal (n : Nat) {N : Nat} (H : Graph N) : Prop :=
  ∀ G : Graph n, Connected G → InducedIn G H

def Claim7 : Prop := ∀ N, N < 16 → ∀ H : Graph N, ¬ Universal 7 H
```

`Graph`, `Reach`, `Connected`, `InducedIn` and `Universal` are the same, character for character, as in
`../lean/Statement.lean` (the a(6) = 13 certificate).

## Method

Every universal graph contains K_7 and an induced star K_{1,6}. The six leaves are pairwise non-adjacent, so at
most one of them lies in the K_7. After relabelling, the K_7 is on vertices 0..6 and the star is in one of four
placements: A (centre in the K_7, leaves outside), B (centre and one leaf in the K_7), C (centre and leaves
outside), D (centre outside, one leaf in the K_7). For each placement a CNF with edge variables for a 15-vertex
host and embedding variables for 15 further target graphs is unsatisfiable. Placements A and C need only the
placement. B and D also use two symmetry arguments. First, in a host that minimises the 7 × 8 adjacency matrix
between the K_7 and the other vertices, neighbouring interchangeable columns are in lexicographic order, and so
are neighbouring interchangeable rows. Two outside vertices are interchangeable if both are leaves or neither
belongs to the star; two K_7 vertices are interchangeable if neither belongs to the star (`colSwaps` and
`rowSwaps` in `Enc.lean`). Second, for every target the lexicographically least embedding satisfies one order
constraint for each automorphism in a stabiliser chain.

Universality is used for 17 graphs only: K_7, K_{1,6} and the 15 targets listed in `Enc.lean`.
The argument is written out in words in `../PROOF_a7.md`.

## Modules

Everything is in the namespace `A370003`.

| file | lines | content |
|---|---|---|
| `Basic.lean` | 38 | The statement. |
| `Place.lean` | 594 | Padding to exactly 15 vertices, relabelling by a permutation, and the placement theorem. Result: `claim7_of_casesN`, which reduces `Claim7` to refuting the placements A, B, C, D on 15 vertices. |
| `PlaceCheck.lean` | 63 | Not part of the proof. Each placement holds in an explicit graph, so none is contradictory. Axiom reports for `Place.lean`. |
| `Enc.lean` | 182 | Data and computable definitions, no theorems: the 15 targets, their chain pairs with witness automorphisms, the four layouts, the variables, the clause families and `cnf : Case → CNF Nat`. |
| `Export.lean` | 12 | Not part of the proof. Prints the four CNFs in DIMACS. |
| `Sem.lean` | 172 | Shared definitions: the targets as graphs, the assignment `asg H F` read off a host `H` and embeddings `F`, the placement facts `Units X H`, the lexicographic conditions `ColLex`, `RowLex`, and `ChainOK`. |
| `Layout.lean` | 57 | `units_A` … `units_D`: a cyclic shift of the vertices 7..14 takes the layouts of `Place.lean` to those of the encoding. |
| `Unsat.lean` | 61 | `cnf_unsat : ∀ X, (cnf X).Unsat`. The LRAT files are embedded with `include_str`, parsed, and checked against `cnf X` by Std's verified checker. The four checks are evaluated by `native_decide`. |
| `Faith.lean` | 287 | `faith`: if `H` has the placement facts, `F t` embeds target `t` for every `t < 15`, and (for B and D) the chain and lexicographic conditions hold, then `asg H F` satisfies `cnf X`. One lemma per clause family. |
| `HostSym.lean` | 235 | `exists_lex`: among the universal hosts with the placement facts of `X`, one that minimises the 7 × 8 matrix satisfies `ColLex X` and `RowLex X`. |
| `TargetSym.lean` | 217 | `tgt_conn`: the 15 targets are connected. `chainW_ok`: each of the 122 listed permutations is an automorphism of its target that fixes 0..i−1 and maps i to j (kernel `decide`). `exists_chain_emb`: the lexicographically least embedding respects every chain pair. |
| `Main.lean` | 64 | `a7_ge_16`, put together from the modules above. |
| `Axioms.lean` | 36 | `#print axioms` for the main theorems. |
| `Audit.lean` | 171 | Audit of the compiled environment (see below). |

How `a7_ge_16` is put together:

1. `claim7_of_casesN`: it is enough to refute the four placements on exactly 15 vertices.
2. `units_X`: relabel into the layout of the encoding.
3. B and D only: `exists_lex` replaces the host by one that also satisfies the lexicographic conditions.
4. `exists_embeddings`: universality, `tgt_conn` and `exists_chain_emb` give an embedding of each target that
   respects its chain pairs.
5. `faith`: the resulting assignment satisfies `cnf X`.
6. `cnf_unsat X`: contradiction.

## What is trusted

- The Lean 4.34.1 kernel. `leanchecker`, the stand-alone kernel checker shipped with Lean, replays the eleven
  compiled modules as a second run. `build.sh` does not replay the library modules they import. That was done
  once separately, with `leanchecker --fresh Main`, which replays `Main` and every module it imports from Init and Std
  (see `../CHECKS.txt`, 2 January 2027).
- The axioms of `a7_ge_16`, as printed by `#print axioms`:

  ```
  'A370003.a7_ge_16' depends on axioms: [propext,
   Classical.choice,
   Quot.sound,
   unsat_checkA._native.native_decide.ax_1_1,
   unsat_checkB._native.native_decide.ax_1_1,
   unsat_checkC._native.native_decide.ax_1_1,
   unsat_checkD._native.native_decide.ax_1_1]
  ```

  The first three are the standard axioms. Each of the other four comes from one `native_decide` in `Unsat.lean`
  (lines 44–47) and states `decide (unsatCheckX = true) = true`.
- What `native_decide` evaluates: `unsatCheckX` parses the embedded text of `proofs/X.lrat` with Std's LRAT
  parser and runs Std's LRAT checker on `cnf X` as defined in `Enc.lean`. This is run as compiled code, not by
  the kernel. So for these four evaluations the Lean compiler and runtime are trusted to run `cnf`, the parser
  and the checker as their definitions say. The checker's soundness theorem (`LRAT.check_sound`) is part of Std.
  The parser needs no correctness property: `checkWith_sound` holds for any byte string, so a wrong parse can
  only make the check fail.
- `../lean7k/` proves the same `Claim7` without these four evaluations; there the kernel checks the LRAT proofs itself.
- These are the only uses of `native_decide`. All other finite checks (for example `chainW_ok`) are done by the
  kernel.
- Not trusted: the SAT solver, the Python encoder, the proof trimmer, the proof files and the checksums. The
  checker runs inside Lean on the CNF that Lean defines, and `faith` is proved about that same definition.
- The Lean toolchain. The macOS builds used a local copy of the 4.34.1 release, the Linux build an installed 4.34.1
  toolchain with the same commit id. Neither was compared with the hashes of the official release.
- As always, the definitions in `Basic.lean` have to say what is meant.

## Build

```
sh lean7/build.sh                                         # Lean 4.34.1 on PATH; output in lean7/build
LEAN=/path/to/bin/lean sh lean7/build.sh /new/empty/dir   # other toolchain location, other output directory
```

Nothing else is needed: no SAT solver, no Python, no file outside this directory. The output directory must be
empty or absent, no compiled file is reused, and no step can be switched off. The script

1. checks the four proof files against `proofs/SHA256SUMS`;
2. compiles the eleven modules in dependency order and fails on any error or warning (a `sorry` is a
   warning); after `Enc` it prints the four CNFs from Lean into `OUTDIR/cnf` and checks them against `cnf.sha256`;
3. runs `Axioms.lean` and requires the report for `a7_ge_16` to be exactly the one shown above;
4. runs `Audit.lean` and requires `AUDIT OK`;
5. fails on any forbidden keyword in the source of the proof modules other than the four `native_decide` lines;
6. replays the eleven modules with `leanchecker`.

It exits with status 0 and the last line `build.sh: done (...)` only if every step succeeded.

Time: about 40 s on an Apple Silicon Mac. In one build of 37 s: `Audit` 12.5 s, `TargetSym` 3.7 s, `Unsat`
(all four LRAT checks) 3.1 s, every other module about 1 s or less; the rest is the CNF export and
`leanchecker`. Toolchain:
`Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`.
The script was also run on Linux x86_64 (see `../CHECKS.txt`, 2 January 2027).

Tested on copies: a proof file with one digit changed in a derivation step makes the build fail at step 1. If
`proofs/SHA256SUMS` is changed to match, the build fails in `Unsat.lean`, where `native_decide` evaluates the
check to `false`. (An edit that leaves the file a valid proof, for example in a deletion line, still passes
that check, as it should.) A changed target
fails at `cnf.sha256`. A proof replaced by `sorry` fails at step 2. An `implemented_by` attribute on a
definition of the encoding fails at step 4.

`cnf.sha256` also holds for the CNFs written by the Python reference encoder in `../code/a7/`: the two programs
print the same files, byte for byte. With `REFCNF=/dir/with/A.cnf..D.cnf` the script compares the Lean output
with those files directly. This comparison is a consistency check, not a premise of the theorem.

## What the audit checks

Source text can hide things, so `Audit.lean` inspects the compiled environment. It fails unless

1. `A370003.a7_ge_16` is a theorem whose type is exactly the constant `A370003.Claim7` of `Basic.lean`;
2. the axioms among everything `a7_ge_16` depends on (7,387 constants, through types and values) are exactly
   the seven above, each native one declared in `Unsat` with type `decide (unsatCheckX = true) = true`, and
   `sorryAx` is absent;
3. none of the 537 constants declared in the ten proof modules, used or not, is `unsafe`, `partial`, `opaque`,
   or carries `implemented_by`, `extern` or `csimp`, and the only axioms declared there are the four native ones.
   So the code that `native_decide` runs is the code the kernel sees.

One exception to item 3 is listed in the output. For the structurally recursive definitions `pairs`, `hsVal`
and `tsKeyN` the Lean compiler itself adds an auxiliary `_unsafe_rec` constant with the same equations. These
are accepted only if they are not among the dependencies of `a7_ge_16`. No source file declares a `partial def`;
the word occurs only in `Audit.lean`, which tests for it.

For information the audit prints the size of the code below the four native checks: 6,568 constants, 52 from
this project, the rest from Init and Std, including 85 `extern` and 9 `implemented_by` runtime primitives.

## Proof files

`proofs/X.lrat` is an LRAT proof in text form for the CNF of placement X. The refutations were found by
CaDiCaL 2.1.2 and shortened by `../code/a7/prove.py`: unused steps are removed, then the input clauses that the
proof uses are solved again and the shorter proof is mapped back to the full CNF. Every CNF has 1,800 variable
indices: 225 for the edges, of which 105 occur, and 1,575 for the embeddings.

| placement | symmetry breaking | clauses | CNF bytes | proof bytes | proof lines | RUP steps |
|---|---|---|---|---|---|---|
| A | none | 82,047 | 1,309,496 | 213,742 | 2,883 | 2,245 |
| B | host and target | 96,639 | 1,562,755 | 24,882,476 | 123,936 | 80,443 |
| C | none | 82,047 | 1,309,502 | 125,890 | 1,970 | 1,642 |
| D | host and target | 96,767 | 1,570,248 | 1,897,480 | 18,995 | 12,855 |

Total: 27,119,588 proof bytes, 97,185 RUP steps.

```
proofs/SHA256SUMS
8ca655a7d07d90ab176f2862d61769bd764b9440c624553dd1652584d0013b8f  A.lrat
9587cb8fbe9bb1d3533f11af4c50ecb941ed542be1f7499891a66dc0f94aab30  B.lrat
ec6474639cc542028b4b201b12ef9398efcd816d7685fba856eb4eb82218a7f6  C.lrat
7ca9d9f730f34ff12cd18c8f77e596028989d7012b7e47f2db828e0b6557a57a  D.lrat

cnf.sha256 (the CNFs printed by Lean)
a933c5ddabd5423257b40941122dd095f0139578fc93d206f1d591f89de6e9ef  A.cnf
e4808b20a1369dce3f3c62e648d32022bf7c510a371f10e0181a9110f75086fc  B.cnf
788066b10e789afb0eadd0ecd6f4cd6b4233537ab768d6e1e5ed743ababbb88e  C.cnf
2b5585105b0539a231a965def5f34c45ff7e21cfdf61b37d01b4b72812e870cd  D.cnf
```

A new solver run need not give the same files (with CaDiCaL 2.1.2 on the test machine, `prove.py` reproduced
them byte for byte). Any LRAT proof that the checker accepts will do, but `proofs/SHA256SUMS` then has to be
regenerated.
