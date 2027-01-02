# Proof that A370003(7) ≥ 16

This is the argument behind the Lean theorem `a7_ge_16` (`lean7/Main.lean`), written for a reader who does not
want to start from the Lean files. The Lean development is the proof; this text is a guide to it. Like
everything in this repository it was written by an AI assistant on the depositor's instructions, and no human
has reviewed the proof line by line (see `AI_DISCLOSURE.md`).

## 1. Statement

Graphs are finite, simple and undirected. H *contains* G if some injective map f from the vertices of G to the
vertices of H satisfies: f(i) and f(j) are adjacent in H exactly when i and j are adjacent in G (an induced
embedding). H is *universal* if it contains every connected graph on 7 vertices; there are 853 of these up to
isomorphism. a(7) is the least number of vertices of a universal graph.

**Theorem.** No graph with fewer than 16 vertices is universal.
(In Lean: `Claim7 := ∀ N, N < 16 → ∀ H : Graph N, ¬ Universal 7 H`, `lean7/Basic.lean`.)

With the 17-vertex universal graph in `witnesses/` this gives 16 ≤ a(7) ≤ 17.

The proof uses only 17 of the 853 graphs: K_7, the star K_{1,6}, and the 15 graphs T_0, …, T_14 in lines 3–17
of `code/a7/targets15.txt` (lines 1 and 2 are K_7 and K_{1,6}). The argument below would work for any graph
on at most 15 vertices that contains these 17 graphs; only the statement for universal graphs is checked in Lean.

| t | graph | edges | automorphisms | chain pairs |
|---|---|---|---|---|
| 0 | K_7 minus an edge | 20 | 240 | 11 |
| 1 | complement of K_2 + C_5 | 15 | 20 | 6 |
| 2 | K_7 minus three disjoint edges | 18 | 48 | 9 |
| 3 | K_{2,5} | 10 | 240 | 11 |
| 4 | K_{3,4} | 12 | 144 | 9 |
| 5 | C_7 | 7 | 14 | 7 |
| 6 | K_7 minus two disjoint edges | 19 | 48 | 7 |
| 7 | complement of C_7 | 14 | 14 | 7 |
| 8 | three triangles sharing one vertex | 9 | 48 | 9 |
| 9 | K_7 minus a triangle | 18 | 144 | 9 |
| 10 | K_7 minus a 4-cycle | 17 | 48 | 7 |
| 11 | two K_4 sharing one vertex | 12 | 72 | 9 |
| 12 | complement of C_4 + C_3 | 14 | 48 | 7 |
| 13 | complement of P_3 + C_4 | 15 | 16 | 5 |
| 14 | K_{1,3,3} | 15 | 72 | 9 |

The targets came out of a counterexample-guided search (as in `code/cegar.py`). How they were found plays no
role in the proof. The labelling of each T_t in the file matters, because the chain pairs of section 4 depend on it.

## 2. Reduction to 15 vertices and four placements

*Padding.* Adding isolated vertices keeps a graph universal, so it is enough to show that no graph on exactly
15 vertices is universal. *Relabelling.* Renaming the vertices keeps a graph universal.

*Placement lemma.* Let H be universal on 15 vertices. H contains K_7, on a vertex set K, and K_{1,6}, with
centre c and leaf set L. The leaves are pairwise non-adjacent and K is a clique, so at most one leaf lies in K.
This leaves four cases, and in each one H can be relabelled so that K = {0, …, 6} and the star is here:

| placement | centre | leaves | vertices in neither ("others") |
|---|---|---|---|
| A: c in K, no leaf in K | 0 | 9, …, 14 | 7, 8 |
| B: c in K, one leaf in K | 0 | 1, 10, …, 14 | 7, 8, 9 |
| C: c not in K, no leaf in K | 8 | 9, …, 14 | 7 |
| D: c not in K, one leaf in K | 9 | 0, 10, …, 14 | 7, 8 |

Call a graph on 15 vertices with K_7 on 0..6 and the star in the position of placement X an *X-graph*. It
remains to show, for each X, that no X-graph is universal.

## 3. Symmetry of the host (used for B and D only)

Fix X and suppose a universal X-graph exists. Let M(H) be the 7 × 8 matrix of adjacencies between the clique
vertices r = 0..6 (rows) and the other vertices v = 7..14 (columns), and let Φ(H) be M(H) read row by row as a
56-digit binary number, first entry most significant. Choose a universal X-graph H with Φ(H) minimal.

Two outside vertices v, v+1 are *interchangeable* if both are others or both are leaves (B: within 7, 8, 9 and
within 10, …, 14; D: 7, 8 and within 10, …, 14). Two clique vertices a, a+1 are interchangeable if neither
belongs to the star (B: within 2, …, 6; D: within 1, …, 6). Exchanging two interchangeable vertices gives
again a universal X-graph, and it exchanges the two columns, or the two rows, of M.

*Columns.* For interchangeable v, v+1, column v is lexicographically at most column v+1 (rows read from 0 to 6,
0 < 1). Otherwise the columns agree in rows < k and row k has 1 in column v and 0 in column v+1. After the
exchange, the first entry of M in reading order that changed is (k, v), and it went from 1 to 0, so Φ decreased:
contradiction.

*Rows.* For interchangeable a, a+1, row a is lexicographically at most row a+1 (columns read from 7 to 14).
Otherwise the rows agree in columns before 7+k, with 1 at (a, 7+k) and 0 at (a+1, 7+k); after the exchange the
first changed entry is (a, 7+k), from 1 to 0: contradiction.

Both families of conditions hold for the same H.

## 4. Symmetry of the targets (used for B and D only)

Let H contain T = T_t, and let F be the embedding of T into H for which (F(0), …, F(6)) is lexicographically
least. Call (i, j), i ≠ j, a *chain pair* of T if some automorphism s of T fixes 0, …, i−1 and maps i to j.
Then F∘s is an embedding that agrees with F at 0, …, i−1 and has value F(j) at i, so F(i) ≤ F(j) by the choice
of F (and F(i) ≠ F(j)). This holds for every host, so it can be combined with section 3. The 15 targets have
122 chain pairs in all; a witness automorphism for each is listed in `lean7/Enc.lean` (`chainW`).

## 5. The four formulas

For each placement X a CNF formula is defined (specification: the docstring of `code/a7/enc15.py`; Lean
definition: `cnf` in `lean7/Enc.lean`). Variables: e(u,v) for each pair u < v of host vertices ("u and v are
adjacent") and m(t,i,u) for t < 15, i < 7, u < 15 ("vertex i of T_t is mapped to host vertex u"). Clauses:

- e(u,v) for u < v ≤ 6; e(c,l) for every leaf l; ¬e(l,l') for leaves l ≠ l' (K_7 and the star of placement X);
- for every t: each i has at least one and at most one image; distinct i, j have distinct images; if i ↦ u and
  j ↦ v then e(u,v) holds exactly when ij is an edge of T_t;
- B and D only: for every chain pair (i, j) of T_t, not (i ↦ u and j ↦ w) whenever w < u;
- B and D only: the column and row conditions of section 3, written out as clauses without new variables.

Placements A and C use no symmetry breaking at all: their formulas consist of the first two groups only.

**Lemma (faithfulness).** If a universal X-graph exists, the formula of X is satisfiable. Proof: for A and C
take any universal X-graph H and any embeddings F_t of the T_t. For B and D take H as in section 3 and F_t as
in section 4. Set e(u,v) true iff u and v are adjacent in H, and m(t,i,u) true iff F_t(i) = u. Every clause
holds: the first group because H is an X-graph, the second because F_t is an induced embedding, the third by
section 4, the fourth by section 3.

## 6. The four formulas are unsatisfiable

| placement | symmetry breaking | variables | clauses | LRAT proof | bytes | steps |
|---|---|---|---|---|---|---|
| A | none | 1,800 | 82,047 | `lean7/proofs/A.lrat` | 213,742 | 2,245 |
| B | columns, rows, chain pairs | 1,800 | 96,639 | `lean7/proofs/B.lrat` | 24,882,476 | 80,443 |
| C | none | 1,800 | 82,047 | `lean7/proofs/C.lrat` | 125,890 | 1,642 |
| D | columns, rows, chain pairs | 1,800 | 96,767 | `lean7/proofs/D.lrat` | 1,897,480 | 12,855 |

The 1,800 variable indices are 225 slots 15u + v for the pairs, of which the 105 with u < v occur, and 1,575
map variables. The refutations were found by CaDiCaL 2.1.2 and shortened by `code/a7/prove.py`. Each step of
these proofs adds a clause that follows from earlier ones by unit propagation, with the clauses to use listed;
the last step is the empty clause. Checking such a proof needs no search.

With the lemma of section 5 this contradicts the existence of a universal X-graph, for each X, and the theorem
follows from section 2.

## 7. Where each step is proved in Lean

| step | Lean (`lean7/`) |
|---|---|
| statement | `Basic.lean`: `Graph`, `Connected`, `InducedIn`, `Universal`, `Claim7` |
| padding, relabelling | `Place.lean`: `pad_universal`, `relabel_universal` |
| placement lemma | `Place.lean`: `placement`; packaged with the padding as `claim7_of_casesN` |
| the positions used by the formulas (a cyclic shift of 7..14) | `Layout.lean`: `units_A`, `units_B`, `units_C`, `units_D` |
| section 3 | `HostSym.lean`: `exists_lex` (minimal host: `hs_exists_min`; columns: `hs_col`; rows: `hs_row`) |
| the T_t are connected | `TargetSym.lean`: `tgt_conn` |
| the 122 witnesses are automorphisms of the right kind | `TargetSym.lean`: `chainW_ok` (kernel computation) |
| section 4 | `TargetSym.lean`: `exists_chain_emb` |
| the formulas | `Enc.lean`: `cnf` (definitions only) |
| faithfulness lemma | `Faith.lean`: `faith` |
| section 6 | `Unsat.lean`: `cnfA_unsat`, …, `cnfD_unsat`, `cnf_unsat` |
| conclusion | `Main.lean`: `exists_embeddings`, `refute`, `no_host` (B, D), `no_host_plain` (A, C), `a7_ge_16` |

In `lean7k/`, section 6 is `KCheck.lean` with `KA.lean` … `KD.lean`, and the conclusion is `KMain.lean`. `KMain.lean` applies
the host step of section 3 to A and C too, where it is valid but not needed.

## 8. What is checked by what, and what is trusted

- Sections 2–5 are proved in Lean and checked by its kernel, with the standard axioms `propext`,
  `Classical.choice`, `Quot.sound`.
- Section 6: the four proof files are read by Lean and checked against the Lean definition `cnf X` by the
  LRAT checker of Lean's standard library, which has a soundness proof in Lean (`LRAT.check_sound`). The
  checker is run as compiled code (`native_decide`), which adds one axiom per placement. So the theorem
  depends on the Lean kernel and, for these four computations, on Lean's compiler and runtime.
- A second Lean version, `lean7k/` (`a7_ge_16_kernel`), replaces these four compiled computations by a checker that the
  kernel evaluates itself. This version trusts the kernel
  (the small part of Lean that checks every proof step), including its arithmetic on large numbers, but not the compiler.
  Its axioms are the three standard ones.
- Not trusted by the Lean proof: CaDiCaL, the proof-shortening scripts, and the Python encoder
  `code/a7/enc15.py`. The encoder is only the reference for the formulas: the files it writes have the same
  sha256 as the files printed from the Lean definition (`lean7/cnf.sha256`).
- Independent of Lean, `reproduce_a7.sh` writes the four formulas with the Python encoder, compares the
  hashes, and checks the four proof files with `code/lrat_check.py`. With `CADICAL` set it also finds fresh
  refutations and re-derives a(5) = 9 and a(6) = 13 with the same encoder and the same symmetry breaking.
  This is a consistency check, not a second proof: it re-checks section 6 and tests the encoder on known
  cases, and it proves nothing about sections 2–5.
- The proof was audited by AI agents. No human has reviewed it line by line.
