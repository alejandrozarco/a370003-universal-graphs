import Std.Sat.CNF
/-!
# The four CNFs for a(7) ≥ 16 (host size 15), clause for clause those of the reference encoder (`code/a7/`)

Host `H` on vertices 0..14, targets `T_0..T_14` (the 15 target graphs other than K_7 and K_{1,6}; `tcodes` below),
one CNF per placement `A, B, C, D` of the star relative to the clique on 0..6.

Variables (0-based as in `Std.Sat.CNF`; DIMACS adds 1):
* `eVar u v = 15*min(u,v) + max(u,v)`           edge uv of `H`;
* `mVar t i u = 225 + (7*t + i)*15 + u`         vertex `i` of `T_t` is mapped to host vertex `u`.

Clause order (identical to the reference encoder, so that `Export.lean` prints files byte-identical to
its `{A,B,C,D}.cnf` and LRAT proofs found for those files apply):
`anchorCl ++ starCl X ++ [targetCl t : t = 0..14] ++ colLexCl X ++ rowLexCl X`,
where `targetCl = aloCl ++ amoCl ++ injCl ++ indCl ++ chainCl`; the families `chainCl`, `colLexCl`, `rowLexCl`
are present only for the placements with `X.sym = true` (B and D).

This file contains data and computable definitions only: no theorems, and no imports besides `Std.Sat.CNF`.
-/
open Std.Sat

namespace A370003

/-! ## Data (as listed by the reference encoder; the witnesses are checked in `TargetSym.lean`) -/

/-- The 15 targets as 21-bit codes: bit `pos7 i j` is set iff `ij` (i < j) is an edge. -/
def tcodes : List Nat := [1048575, 1765151, 1015743, 1721375, 1009167, 1642627, 1015807, 2050895, 42047, 262143, 425983, 377983, 2056655, 1762271, 259903]

/-- For each target `t`: the chain entries `(i, j, s)`. `s` (the list of images of 0..6) is an automorphism of
`T_t` fixing `0..i-1` pointwise with `s(i) = j`. Only the pairs `(i, j)` enter the CNF; the witnesses `s` are used
by `TargetSym.lean`. -/
def chainW : List (List (Nat × Nat × List Nat)) := [
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (0, 2, [2, 0, 1, 3, 4, 5, 6]), (0, 3, [3, 0, 1, 2, 4, 5, 6]), (0, 4, [4, 0, 1, 2, 3, 5, 6]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 1, 2, 4, 5, 6]), (1, 4, [0, 4, 1, 2, 3, 5, 6]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (2, 4, [0, 1, 4, 2, 3, 5, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 6, [6, 1, 2, 3, 4, 5, 0]), (1, 2, [0, 2, 1, 4, 3, 5, 6]), (1, 3, [0, 3, 1, 5, 2, 4, 6]), (1, 4, [0, 4, 2, 5, 1, 3, 6]), (1, 5, [0, 5, 3, 4, 1, 2, 6]), (2, 3, [0, 1, 3, 2, 5, 4, 6])],
  [(1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 4, 1, 2, 5, 6]), (1, 4, [0, 4, 3, 1, 2, 5, 6]), (1, 5, [0, 5, 6, 1, 2, 3, 4]), (1, 6, [0, 6, 5, 1, 2, 3, 4]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (3, 5, [0, 1, 2, 5, 6, 3, 4]), (3, 6, [0, 1, 2, 6, 5, 3, 4]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 6, [6, 1, 2, 3, 4, 5, 0]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 1, 2, 4, 5, 6]), (1, 4, [0, 4, 1, 2, 3, 5, 6]), (1, 5, [0, 5, 1, 2, 3, 4, 6]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (2, 4, [0, 1, 4, 2, 3, 5, 6]), (2, 5, [0, 1, 5, 2, 3, 4, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (3, 5, [0, 1, 2, 5, 3, 4, 6]), (4, 5, [0, 1, 2, 3, 5, 4, 6])],
  [(0, 5, [5, 1, 2, 3, 4, 0, 6]), (0, 6, [6, 1, 2, 3, 4, 0, 5]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 1, 2, 4, 5, 6]), (1, 4, [0, 4, 1, 2, 3, 5, 6]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (2, 4, [0, 1, 4, 2, 3, 5, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 1, [1, 0, 3, 2, 5, 4, 6]), (0, 2, [2, 0, 4, 1, 6, 3, 5]), (0, 3, [3, 1, 5, 0, 6, 2, 4]), (0, 4, [4, 2, 6, 0, 5, 1, 3]), (0, 5, [5, 3, 6, 1, 4, 0, 2]), (0, 6, [6, 4, 5, 2, 3, 0, 1]), (1, 2, [0, 2, 1, 4, 3, 6, 5])],
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (0, 2, [2, 0, 1, 3, 4, 5, 6]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (3, 5, [0, 1, 2, 5, 6, 3, 4]), (3, 6, [0, 1, 2, 6, 5, 3, 4]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 1, [1, 0, 4, 5, 2, 3, 6]), (0, 2, [2, 0, 3, 6, 1, 4, 5]), (0, 3, [3, 2, 6, 5, 0, 1, 4]), (0, 4, [4, 1, 5, 6, 0, 2, 3]), (0, 5, [5, 4, 6, 3, 1, 0, 2]), (0, 6, [6, 3, 5, 4, 2, 0, 1]), (1, 2, [0, 2, 1, 4, 3, 6, 5])],
  [(1, 2, [0, 2, 1, 3, 4, 6, 5]), (1, 3, [0, 3, 1, 2, 5, 6, 4]), (1, 4, [0, 4, 1, 2, 5, 6, 3]), (1, 5, [0, 5, 1, 3, 4, 6, 2]), (1, 6, [0, 6, 2, 3, 4, 5, 1]), (2, 3, [0, 1, 3, 2, 5, 4, 6]), (2, 4, [0, 1, 4, 2, 5, 3, 6]), (2, 5, [0, 1, 5, 3, 4, 2, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6])],
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (0, 2, [2, 0, 1, 3, 4, 5, 6]), (0, 3, [3, 0, 1, 2, 4, 5, 6]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 1, 2, 4, 5, 6]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (4, 5, [0, 1, 2, 3, 5, 4, 6]), (4, 6, [0, 1, 2, 3, 6, 4, 5]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (0, 2, [2, 0, 1, 3, 4, 5, 6]), (1, 2, [0, 2, 1, 3, 4, 5, 6]), (3, 4, [0, 1, 2, 4, 3, 6, 5]), (3, 5, [0, 1, 2, 5, 3, 6, 4]), (3, 6, [0, 1, 2, 6, 4, 5, 3]), (4, 5, [0, 1, 2, 3, 5, 4, 6])],
  [(1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 4, 1, 2, 6, 5]), (1, 4, [0, 4, 3, 1, 2, 6, 5]), (1, 5, [0, 5, 3, 1, 2, 6, 4]), (1, 6, [0, 6, 1, 3, 4, 5, 2]), (2, 6, [0, 1, 6, 3, 4, 5, 2]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (3, 5, [0, 1, 2, 5, 3, 4, 6]), (4, 5, [0, 1, 2, 3, 5, 4, 6])],
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (0, 5, [5, 6, 2, 3, 4, 0, 1]), (0, 6, [6, 5, 2, 3, 4, 0, 1]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (2, 4, [0, 1, 4, 2, 3, 5, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6]), (5, 6, [0, 1, 2, 3, 4, 6, 5])],
  [(0, 1, [1, 0, 2, 3, 4, 5, 6]), (2, 3, [0, 1, 3, 2, 5, 4, 6]), (2, 4, [0, 1, 4, 2, 5, 3, 6]), (2, 5, [0, 1, 5, 3, 4, 2, 6]), (3, 4, [0, 1, 2, 4, 3, 5, 6])],
  [(1, 2, [0, 2, 1, 3, 4, 5, 6]), (1, 3, [0, 3, 1, 2, 4, 5, 6]), (1, 4, [0, 4, 5, 6, 1, 2, 3]), (1, 5, [0, 5, 4, 6, 1, 2, 3]), (1, 6, [0, 6, 4, 5, 1, 2, 3]), (2, 3, [0, 1, 3, 2, 4, 5, 6]), (4, 5, [0, 1, 2, 3, 5, 4, 6]), (4, 6, [0, 1, 2, 3, 6, 4, 5]), (5, 6, [0, 1, 2, 3, 4, 6, 5])]
]

/-! ## Targets -/

/-- Code of target `t` (0 for `t ≥ 15`). -/
def tcode (t : Nat) : Nat := tcodes.getD t 0

/-- The chain pairs `(i, j)` of target `t`, in the order of `chainW` (sorted). -/
def chainPairs (t : Nat) : List (Nat × Nat) := (chainW.getD t []).map fun x => (x.1, x.2.1)

/-- Bit position of the pair `i < j` in a 7-vertex code (`itertools.combinations(range(7), 2)` order). -/
def pos7 (i j : Nat) : Nat := i * (13 - i) / 2 + (j - i - 1)

/-- Adjacency of the 7-vertex graph with code `c`. -/
def eA (c i j : Nat) : Bool :=
  if i < j then c.testBit (pos7 i j) else if j < i then c.testBit (pos7 j i) else false

/-! ## Placements and their layouts ("others first") -/

/-- The four placements of the star K_{1,6} relative to the clique K_7 on 0..6. -/
inductive Case where
  | A | B | C | D
  deriving DecidableEq, Repr

/-- Host and target symmetry breaking (the options `lc lr sc` of the reference encoder) is used for B and D only. -/
def Case.sym : Case → Bool
  | .A => false | .B => true | .C => false | .D => true

/-- Centre of the star. -/
def Case.centre : Case → Nat
  | .A => 0 | .B => 0 | .C => 8 | .D => 9

/-- Leaves of the star, in the order of the reference encoder. -/
def Case.leaves : Case → List Nat
  | .A => [9, 10, 11, 12, 13, 14]
  | .B => [1, 10, 11, 12, 13, 14]
  | .C => [9, 10, 11, 12, 13, 14]
  | .D => [0, 10, 11, 12, 13, 14]

/-- The columns `v` such that `v, v+1` are neighbouring columns of one block
(blocks: A `[7,8] [9..14]`, B `[7,8,9] [10..14]`, C `[7] [8] [9..14]`, D `[7,8] [9] [10..14]`). -/
def Case.colSwaps : Case → List Nat
  | .A => [7, 9, 10, 11, 12, 13]
  | .B => [7, 8, 10, 11, 12, 13]
  | .C => [9, 10, 11, 12, 13]
  | .D => [7, 10, 11, 12, 13]

/-- The rows `a` such that `a, a+1` are neighbouring free rows
(free rows: A `1..6`, B `2..6`, C `0..6`, D `1..6`). -/
def Case.rowSwaps : Case → List Nat
  | .A => [1, 2, 3, 4, 5]
  | .B => [2, 3, 4, 5]
  | .C => [0, 1, 2, 3, 4, 5]
  | .D => [1, 2, 3, 4, 5]

/-! ## Variables -/

def eVar (u v : Nat) : Nat := if u < v then u * 15 + v else v * 15 + u
def mVar (t i u : Nat) : Nat := 225 + (t * 7 + i) * 15 + u

/-! ## Clause families -/

/-- K_7 on 0..6. -/
def anchorCl : List (CNF.Clause Nat) :=
  (List.range 7).flatMap fun u => (List.range 7).filterMap fun v =>
    if u < v then some [(eVar u v, true)] else none

/-- All pairs `(l[a], l[b])`, `a < b`, in lexicographic order of `(a, b)`. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

/-- The induced star: centre adjacent to all leaves, leaves pairwise non-adjacent. -/
def starCl (X : Case) : List (CNF.Clause Nat) :=
  X.leaves.map (fun l => [(eVar X.centre l, true)]) ++
  (pairs X.leaves).map (fun p => [(eVar p.1 p.2, false)])

/-- Every target vertex has at least one image. -/
def aloCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 7).map fun i => (List.range 15).map fun u => (mVar t i u, true)

/-- Every target vertex has at most one image. -/
def amoCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 7).flatMap fun i => (List.range 15).flatMap fun u => (List.range 15).filterMap fun w =>
    if u < w then some [(mVar t i u, false), (mVar t i w, false)] else none

/-- Distinct target vertices have distinct images. -/
def injCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 15).flatMap fun u => (List.range 7).flatMap fun i => (List.range 7).filterMap fun j =>
    if i < j then some [(mVar t i u, false), (mVar t j u, false)] else none

/-- The images induce the target with code `c`. -/
def indCl (t c : Nat) : List (CNF.Clause Nat) :=
  (List.range 7).flatMap fun i => (List.range 7).flatMap fun j =>
    (List.range 15).flatMap fun u => (List.range 15).filterMap fun v =>
      if i < j ∧ u ≠ v then some [(mVar t i u, false), (mVar t j v, false), (eVar u v, eA c i j)]
      else none

/-- Target symmetry breaking: for a chain pair `(i, j)` the image of `i` is not above the image of `j`. -/
def chainCl (t : Nat) : List (CNF.Clause Nat) :=
  (chainPairs t).flatMap fun p => (List.range 15).flatMap fun u => (List.range 15).filterMap fun w =>
    if w < u then some [(mVar t p.1 u, false), (mVar t p.2 w, false)] else none

def targetCl (sym : Bool) (t : Nat) : List (CNF.Clause Nat) :=
  aloCl t ++ amoCl t ++ injCl t ++ indCl t (tcode t) ++ (if sym then chainCl t else [])

/-- Clause `(k, p)` of `lexle`: if `x_i = y_i = bit i of p` for all `i < k`, then `x_k ≤ y_k`. -/
def lexClause (x y : Nat → Nat) (k p : Nat) : CNF.Clause Nat :=
  ((List.range k).flatMap fun i =>
    if p.testBit i then [(x i, false), (y i, false)] else [(x i, true), (y i, true)])
  ++ [(x k, false), (y k, true)]

/-- `(x 0, …, x (n-1)) ≤ (y 0, …, y (n-1))` lexicographically (false < true), without auxiliary variables. -/
def lexle (n : Nat) (x y : Nat → Nat) : List (CNF.Clause Nat) :=
  (List.range n).flatMap fun k => (List.range (2 ^ k)).map fun p => lexClause x y k p

/-- Neighbouring columns `v, v+1` of a block: column `v` ≤ column `v+1`, reading rows 0..6. -/
def colLexCl (X : Case) : List (CNF.Clause Nat) :=
  X.colSwaps.flatMap fun v => lexle 7 (fun r => eVar r v) (fun r => eVar r (v + 1))

/-- Neighbouring free rows `a, a+1`: row `a` ≤ row `a+1`, reading columns 7..14. -/
def rowLexCl (X : Case) : List (CNF.Clause Nat) :=
  X.rowSwaps.flatMap fun a => lexle 8 (fun k => eVar a (7 + k)) (fun k => eVar (a + 1) (7 + k))

/-! ## The CNF of a placement -/

def cnfList (X : Case) : List (CNF.Clause Nat) :=
  anchorCl ++ starCl X ++ ((List.range 15).flatMap fun t => targetCl X.sym t) ++
  (if X.sym then colLexCl X ++ rowLexCl X else [])

/-- The CNF of placement `X`: satisfiable if some 15-vertex graph with K_7 on 0..6 and the star in position `X`
contains the 15 targets as induced subgraphs (for B, D: with the symmetry-breaking conditions). -/
def cnf (X : Case) : CNF Nat := ⟨(cnfList X).toArray⟩

end A370003
