import Place
import Enc
/-!
# Semantics shared by the proof files

Everything that `Faith`, `HostSym`, `TargetSym` and `Main` have in common:

* `g7 c`, `tgt t`        the 7-vertex graph with code `c`; the `t`-th target;
* `adjN H u v`           adjacency of a 15-vertex host with natural-number arguments;
* `asg H F`              the assignment `e(u,v) := H.adj u v`, `m(t,i,u) := (F t i = u)`, with `asg_e`, `asg_m`;
* `Units X H`            K_7 on 0..6 and the induced star in the layout of placement `X` (number-list form of `Place.lean`);
* `ColLe`, `RowLe`, `ColLex X H`, `RowLex X H`   the lexicographic conditions on the 7 × 8 matrix `adjN H r v` (r < 7 ≤ v);
* `ChainOK t f`          the embedding `f` of target `t` respects all chain pairs of `t`;
* small data facts: `chainPairs_lt`, `mem_pairs`, `Case.centre_lt`, `Case.leaves_lt`, `Case.colSwaps_bd`, `Case.rowSwaps_bd`.

No `sorry`, no `native_decide`.
-/
open Std.Sat

namespace A370003

/-! ## Targets as graphs -/

theorem eA_symm (c i j : Nat) : eA c i j = eA c j i := by
  unfold eA
  by_cases h1 : i < j
  · simp [h1, Nat.lt_asymm h1]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · have : i = j := by omega
      subst this; rfl

theorem eA_self (c i : Nat) : eA c i i = false := by simp [eA]

/-- The graph on `Fin 7` with code `c`. -/
def g7 (c : Nat) : Graph 7 where
  adj i j := eA c i.val j.val
  symm _ _ := eA_symm _ _ _
  loopless _ := eA_self _ _

/-- The `t`-th target, `t = 0..14` (the edgeless graph for `t ≥ 15`). -/
def tgt (t : Nat) : Graph 7 := g7 (tcode t)

theorem tgt_adj (t : Nat) (i j : Fin 7) : (tgt t).adj i j = eA (tcode t) i.val j.val := rfl

/-! ## Host adjacency with natural-number arguments -/

/-- `H.adj u v` for `u, v < 15`, and `false` otherwise. -/
def adjN (H : Graph 15) (u v : Nat) : Bool :=
  if h : u < 15 ∧ v < 15 then H.adj ⟨u, h.1⟩ ⟨v, h.2⟩ else false

theorem adjN_fin (H : Graph 15) (u v : Fin 15) : adjN H u.val v.val = H.adj u v := by
  unfold adjN; rw [dite_eq_left ⟨u.isLt, v.isLt⟩]

theorem adjN_lt (H : Graph 15) {u v : Nat} (hu : u < 15) (hv : v < 15) :
    adjN H u v = H.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold adjN; rw [dite_eq_left ⟨hu, hv⟩]

theorem adjN_symm (H : Graph 15) (u v : Nat) : adjN H u v = adjN H v u := by
  unfold adjN
  by_cases h : u < 15 ∧ v < 15
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩, H.symm]
  · rw [dite_eq_right h, dite_eq_right (fun g => h ⟨g.2, g.1⟩)]

/-! ## The assignment built from a host and embeddings -/

/-- `e(u,v) := H.adj u v`, `m(t,i,u) := (F t i = u)`. -/
def asg (H : Graph 15) (F : Nat → Fin 7 → Fin 15) (x : Nat) : Bool :=
  if x < 225 then adjN H (x / 15) (x % 15)
  else
    if h : (x - 225) / 15 % 7 < 7 then
      (F ((x - 225) / 15 / 7) ⟨(x - 225) / 15 % 7, h⟩).val == (x - 225) % 15
    else false

theorem asg_eN (H : Graph 15) (F : Nat → Fin 7 → Fin 15) {u v : Nat} (hu : u < 15) (hv : v < 15) :
    asg H F (eVar u v) = adjN H u v := by
  by_cases h : u < v
  · have e : eVar u v = u * 15 + v := by simp [eVar, h]
    have h1 : (u * 15 + v) / 15 = u := by omega
    have h2 : (u * 15 + v) % 15 = v := by omega
    rw [e, asg, ite_eq_left (by omega), h1, h2]
  · have e : eVar u v = v * 15 + u := by simp [eVar, h]
    have h1 : (v * 15 + u) / 15 = v := by omega
    have h2 : (v * 15 + u) % 15 = u := by omega
    rw [e, asg, ite_eq_left (by omega), h1, h2, adjN_symm]

theorem asg_e (H : Graph 15) (F : Nat → Fin 7 → Fin 15) (u v : Fin 15) :
    asg H F (eVar u.val v.val) = H.adj u v := by
  rw [asg_eN H F u.isLt v.isLt, adjN_fin]

theorem asg_m (H : Graph 15) (F : Nat → Fin 7 → Fin 15) (t : Nat) (i : Fin 7) (u : Nat) (hu : u < 15) :
    asg H F (mVar t i.val u) = ((F t i).val == u) := by
  have hi := i.isLt
  have h0 : ¬ mVar t i.val u < 225 := by unfold mVar; omega
  have h1 : (mVar t i.val u - 225) / 15 / 7 = t := by unfold mVar; omega
  have h2 : (mVar t i.val u - 225) / 15 % 7 = i.val := by unfold mVar; omega
  have h3 : (mVar t i.val u - 225) % 15 = u := by unfold mVar; omega
  rw [asg, ite_eq_right h0, dite_eq_left (by omega)]
  have : (⟨(mVar t i.val u - 225) / 15 % 7, by omega⟩ : Fin 7) = i := Fin.ext h2
  rw [this, h1, h3]

/-! ## The placement units -/

/-- K_7 on 0..6 and the induced star K_{1,6} in the layout of placement `X`
(centre `X.centre`, leaves `X.leaves`). `CliqueN`, `StarN` are from `Place.lean`. -/
def Units (X : Case) (H : Graph 15) : Prop := CliqueN H 7 ∧ StarN H X.centre X.leaves

theorem Case.centre_lt (X : Case) : X.centre < 15 := by cases X <;> decide

theorem Case.leaves_lt (X : Case) : ∀ l ∈ X.leaves, l < 15 := by cases X <;> decide

/-- Columns `v, v+1` of one block: both outside the clique, neither is the centre, and both or neither are leaves. -/
theorem Case.colSwaps_bd (X : Case) : ∀ v ∈ X.colSwaps,
    7 ≤ v ∧ v + 1 < 15 ∧ v ≠ X.centre ∧ v + 1 ≠ X.centre ∧ (v ∈ X.leaves ↔ v + 1 ∈ X.leaves) := by
  cases X <;> decide

/-- Free rows `a, a+1`: both in the clique, neither is the centre, neither is a leaf. -/
theorem Case.rowSwaps_bd (X : Case) : ∀ a ∈ X.rowSwaps,
    a + 1 < 7 ∧ a ≠ X.centre ∧ a + 1 ≠ X.centre ∧ a ∉ X.leaves ∧ a + 1 ∉ X.leaves := by
  cases X <;> decide

theorem mem_pairs {l : List Nat} {p : Nat × Nat} (h : p ∈ pairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-! ## Host symmetry: the lexicographic conditions

The matrix is `adjN H r v` for rows `r = 0..6` (the clique) and columns `v = 7..14`. -/

/-- Column `v` ≤ column `w` lexicographically (rows 0..6 from the top, `false < true`):
at the first row where they differ, column `v` has `false`. -/
def ColLe (H : Graph 15) (v w : Nat) : Prop :=
  ∀ k, k < 7 → (∀ i, i < k → adjN H i v = adjN H i w) → adjN H k v = true → adjN H k w = true

/-- Row `a` ≤ row `b` lexicographically (columns 7..14 from the left, `false < true`). -/
def RowLe (H : Graph 15) (a b : Nat) : Prop :=
  ∀ k, k < 8 → (∀ i, i < k → adjN H a (7 + i) = adjN H b (7 + i)) →
    adjN H a (7 + k) = true → adjN H b (7 + k) = true

/-- Neighbouring columns of every block are in lexicographic order. -/
def ColLex (X : Case) (H : Graph 15) : Prop := ∀ v ∈ X.colSwaps, ColLe H v (v + 1)

/-- Neighbouring free rows are in lexicographic order. -/
def RowLex (X : Case) (H : Graph 15) : Prop := ∀ a ∈ X.rowSwaps, RowLe H a (a + 1)

/-! ## Target symmetry: chain pairs -/

/-- The embedding `f` of target `t` respects the chain pairs: `f i ≤ f j` for every `(i, j) ∈ chainPairs t`. -/
def ChainOK (t : Nat) (f : Fin 7 → Fin 15) : Prop :=
  ∀ i j : Fin 7, (i.val, j.val) ∈ chainPairs t → (f i).val ≤ (f j).val

theorem chainW_lt : ∀ l ∈ chainW, ∀ x ∈ l, x.1 < 7 ∧ x.2.1 < 7 := by decide

/-- All chain pairs are pairs of target vertices. -/
theorem chainPairs_lt {t : Nat} {p : Nat × Nat} (h : p ∈ chainPairs t) : p.1 < 7 ∧ p.2 < 7 := by
  simp only [chainPairs, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD] at hx
  cases e : chainW[t]? with
  | none => rw [e] at hx; simp at hx
  | some l =>
    rw [e] at hx
    exact chainW_lt l (List.mem_of_getElem? e) x hx

theorem tcodes_length : tcodes.length = 15 := by decide

end A370003
