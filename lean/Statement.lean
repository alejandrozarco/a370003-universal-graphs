/-!
# OEIS A370003, n = 6: statement

A370003(n) is the least number of vertices of a graph containing every connected n-vertex graph
as an induced subgraph. This file states a(6) = 13 using only core Lean definitions (no Mathlib).
Read this file to audit the claim; nothing here depends on the proof.
-/
namespace A370003

/-- A simple graph on `Fin n`: symmetric, loopless Boolean adjacency. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

/-- `b` is reachable from `a` by a walk along edges. -/
inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop
  | refl (a : Fin n) : Reach G a a
  | step {a b c : Fin n} : Reach G a b → G.adj b c = true → Reach G a c

/-- Every vertex is reachable from every other. -/
def Connected {n : Nat} (G : Graph n) : Prop := ∀ a b, Reach G a b

/-- `G` is isomorphic to an induced subgraph of `H`: an injective map preserving
adjacency and non-adjacency. -/
def InducedIn {n N : Nat} (G : Graph n) (H : Graph N) : Prop :=
  ∃ f : Fin n → Fin N, (∀ i j, f i = f j → i = j) ∧ ∀ i j, H.adj (f i) (f j) = G.adj i j

/-- `H` contains every connected `n`-vertex graph as an induced subgraph. -/
def Universal (n : Nat) {N : Nat} (H : Graph N) : Prop :=
  ∀ G : Graph n, Connected G → InducedIn G H

/-- The claim a(6) = 13: some 13-vertex graph is universal for connected 6-vertex graphs,
and no graph with fewer vertices is. -/
def Claim : Prop :=
  (∃ H : Graph 13, Universal 6 H) ∧ ∀ N, N < 13 → ∀ H : Graph N, ¬ Universal 6 H

end A370003
