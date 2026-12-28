import Sem
/-!
# Host symmetry

`exists_lex`: if some universal 15-vertex graph has the placement units of `X`, then some universal graph has the
units of `X` and in addition satisfies the lexicographic conditions `ColLex X` and `RowLex X`.
(`Main.lean` uses it for `X = .B` and `X = .D` only; the statement is true for all four placements.)

Paper proof. Let `S` = the set of graphs `H` on 15 vertices with `Universal 7 H ∧ Units X H`; it is non-empty by
hypothesis. Let `Phi H` = the 7 × 8 matrix `adjN H r v` (r = 0..6, v = 7..14) read row by row as a binary number,
first bit most significant. Take `H ∈ S` with `Phi H` minimal (strong induction on `Phi`).

* Columns. Let `v ∈ X.colSwaps` and `τ` = the transposition of `v` and `v+1` (`Perm.swap`). `relabel H τ ∈ S`:
  universality by `relabel_universal`; the clique by `cliqueN_relabel` (`τ` fixes 0..6 since `7 ≤ v`); the star by
  `starN_relabel` (`τ` fixes the centre, and `v`, `v+1` are both leaves or both non-leaves): `Case.colSwaps_bd`.
  The matrix of `relabel H τ` is that of `H` with columns `v`, `v+1` exchanged. If `ColLe H v (v+1)` failed, there
  would be `k < 7` with the two columns equal in rows `< k`, and `adjN H k v = true`, `adjN H k (v+1) = false`.
  Then the first bit (in reading order) where the two matrices differ is `(k, v)`, which goes `1 → 0`, so
  `Phi (relabel H τ) < Phi H`: contradiction.
* Rows. Let `a ∈ X.rowSwaps` and `τ` = the transposition of `a` and `a+1`. `relabel H τ ∈ S` by the same lemmas
  (`τ` maps 0..6 to itself, fixes the centre and every leaf): `Case.rowSwaps_bd`. Its matrix is that of `H` with
  rows `a`, `a+1` exchanged. If `RowLe H a (a+1)` failed there would be `k < 8` with the two rows equal in columns
  `7..7+k-1` and `adjN H a (7+k) = true`, `adjN H (a+1) (7+k) = false`; the first differing bit is `(a, 7+k)`,
  going `1 → 0`: contradiction.

Both families hold for the same minimal `H`.

No `sorry`, no `native_decide`. All helper names in this file start with `hs`.

Formalisation. `hsVal b n` is the number with binary digits `b 0 … b (n-1)`, `b 0` most significant;
`hsBit H q := adjN H (q / 8) (7 + q % 8)` is the `q`-th matrix bit in reading order and `hsPhi H := hsVal (hsBit H) 56`.
`hsVal_lt` is "the first difference decides"; `hs_exists_min` is the minimal-element lemma (strong induction on the
value of `hsPhi`); `hs_swap_lt` packs the whole relabelling argument for one transposition; `hs_col` and `hs_row`
are the two families.
-/
namespace A370003

/-! ## Positional numbers: the first difference decides -/

/-- The number with binary digits `b 0, …, b (n-1)`, where `b 0` is the most significant digit. -/
def hsVal (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * hsVal b n + (if b n then 1 else 0)

theorem hsVal_succ (b : Nat → Bool) (n : Nat) :
    hsVal b (n + 1) = 2 * hsVal b n + (if b n then 1 else 0) := rfl

theorem hsVal_congr {b c : Nat → Bool} (n : Nat) (h : ∀ i, i < n → b i = c i) : hsVal b n = hsVal c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hsVal_succ, hsVal_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- If two digit strings agree before position `q` and have `true` / `false` at `q`, the second number is smaller. -/
theorem hsVal_lt {b c : Nat → Bool} {q : Nat} (hpre : ∀ i, i < q → b i = c i)
    (hb : b q = true) (hc : c q = false) (n : Nat) (hn : q < n) : hsVal c n < hsVal b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hsVal_succ, hsVal_succ]
    by_cases e : q = n
    · subst e
      rw [hsVal_congr q hpre, hb, hc]
      simp
    · have h0 : hsVal c n < hsVal b n := ih (by omega)
      have h1 : (if c n = true then 1 else 0) ≤ 1 := by split <;> omega
      omega

/-! ## The potential `Phi` -/

/-- The `q`-th bit (reading order: row by row) of the 7 × 8 matrix `adjN H r v`, `r = 0..6`, `v = 7..14`. -/
def hsBit (H : Graph 15) (q : Nat) : Bool := adjN H (q / 8) (7 + q % 8)

/-- `Phi H`: the matrix read row by row as a binary number, first bit most significant. -/
def hsPhi (H : Graph 15) : Nat := hsVal (hsBit H) 56

/-- A non-empty class of graphs has a member of least `Phi`. -/
theorem hs_exists_min (P : Graph 15 → Prop) (m : Nat) :
    ∀ H : Graph 15, P H → hsPhi H = m → ∃ H0 : Graph 15, P H0 ∧ ∀ H', P H' → hsPhi H0 ≤ hsPhi H' := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro H hP hm
    by_cases h : ∃ H', P H' ∧ hsPhi H' < m
    · obtain ⟨H', hP', hlt⟩ := h
      exact ih _ hlt H' hP' rfl
    · refine ⟨H, hP, fun H' hP' => ?_⟩
      rw [hm]
      exact Nat.le_of_not_lt (fun hlt => h ⟨H', hP', hlt⟩)

/-! ## Transpositions on vertex numbers -/

/-- The transposition of `a` and `b` on natural numbers. -/
def hsSw (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem hsSw_left (a b : Nat) : hsSw a b a = b := by simp [hsSw]

theorem hsSw_right (a b : Nat) : hsSw a b b = a := by
  unfold hsSw
  by_cases h : b = a <;> simp [h]

theorem hsSw_ne {a b x : Nat} (h1 : x ≠ a) (h2 : x ≠ b) : hsSw a b x = x := by simp [hsSw, h1, h2]

theorem hsSw_val (a b x : Fin 15) : (swapF a b x).val = hsSw a.val b.val x.val := by
  by_cases h1 : x = a
  · subst h1; rw [swapF_left, hsSw_left]
  · by_cases h2 : x = b
    · subst h2; rw [swapF_right, hsSw_right]
    · rw [swapF_of_ne h1 h2, hsSw_ne (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))]

/-- Adjacency of the host relabelled by a transposition. -/
theorem hs_adjN_swap (H : Graph 15) {a b : Nat} (ha : a < 15) (hb : b < 15) {u v : Nat}
    (hu : u < 15) (hv : v < 15) :
    adjN (relabel H (Perm.swap ⟨a, ha⟩ ⟨b, hb⟩)) u v = adjN H (hsSw a b u) (hsSw a b v) := by
  rw [adjN_lt _ hu hv, relabel_adj, Perm.swap_to, Perm.swap_to, ← adjN_fin, hsSw_val, hsSw_val]

/-- A transposition that maps 0..6 into itself, fixes the centre and maps leaves to leaves keeps the units. -/
theorem hs_units_swap {X : Case} {H : Graph 15} (hU : Units X H) {a b : Nat} (ha : a < 15) (hb : b < 15)
    (h7 : ∀ u, u < 7 → hsSw a b u < 7) (hc : hsSw a b X.centre = X.centre)
    (hL : ∀ u, u ∈ X.leaves → hsSw a b u ∈ X.leaves) :
    Units X (relabel H (Perm.swap ⟨a, ha⟩ ⟨b, hb⟩)) := by
  refine ⟨cliqueN_relabel hU.1 _ ?_, starN_relabel hU.2 _ ?_ ?_⟩
  · intro u hu
    rw [Perm.swap_to, hsSw_val]
    exact h7 _ hu
  · intro u hu
    rw [Perm.swap_to, hsSw_val, hu]
    exact hc
  · intro u hu
    rw [Perm.swap_to, hsSw_val]
    exact hL _ hu

/-- The swap argument: in a `Phi`-minimal universal host with the units of `X`, no admissible transposition can
have its first changed matrix bit go from `true` to `false`. -/
theorem hs_swap_lt {X : Case} {H : Graph 15} (hu : Universal 7 H) (hU : Units X H)
    (hmin : ∀ H' : Graph 15, Universal 7 H' ∧ Units X H' → hsPhi H ≤ hsPhi H')
    {a b : Nat} (ha : a < 15) (hb : b < 15)
    (h7 : ∀ u, u < 7 → hsSw a b u < 7) (hc : hsSw a b X.centre = X.centre)
    (hL : ∀ u, u ∈ X.leaves → hsSw a b u ∈ X.leaves)
    (q : Nat) (hq : q < 56)
    (hpre : ∀ i, i < q → hsBit H i = adjN H (hsSw a b (i / 8)) (hsSw a b (7 + i % 8)))
    (hbq : hsBit H q = true)
    (hcq : adjN H (hsSw a b (q / 8)) (hsSw a b (7 + q % 8)) = false) : False := by
  have hbit : ∀ i, i < 56 → hsBit (relabel H (Perm.swap ⟨a, ha⟩ ⟨b, hb⟩)) i =
      adjN H (hsSw a b (i / 8)) (hsSw a b (7 + i % 8)) :=
    fun i hi => hs_adjN_swap H ha hb (by omega) (by omega)
  have hlt : hsPhi (relabel H (Perm.swap ⟨a, ha⟩ ⟨b, hb⟩)) < hsPhi H :=
    hsVal_lt (q := q) (fun i hi => by rw [hbit i (by omega)]; exact hpre i hi) hbq
      (by rw [hbit q hq]; exact hcq) 56 hq
  exact Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le hlt (hmin _ ⟨relabel_universal _ hu, hs_units_swap hU ha hb h7 hc hL⟩))

/-! ## The two families -/

/-- Columns: neighbouring columns of one block are in lexicographic order in a `Phi`-minimal host. -/
theorem hs_col {X : Case} {H : Graph 15} (hu : Universal 7 H) (hU : Units X H)
    (hmin : ∀ H' : Graph 15, Universal 7 H' ∧ Units X H' → hsPhi H ≤ hsPhi H') : ColLex X H := by
  intro v hv k hk hpre hkv
  obtain ⟨h7, h15, hc1, hc2, hl⟩ := X.colSwaps_bd v hv
  cases hkw : adjN H k (v + 1) with
  | true => rfl
  | false =>
    exfalso
    have e1 : (8 * k + (v - 7)) / 8 = k := by omega
    have e2 : 7 + (8 * k + (v - 7)) % 8 = v := by omega
    refine hs_swap_lt hu hU hmin (a := v) (b := v + 1) (by omega) h15 ?_ ?_ ?_ (8 * k + (v - 7)) (by omega) ?_ ?_ ?_
    · intro u hu7
      rw [hsSw_ne (by omega) (by omega)]
      exact hu7
    · exact hsSw_ne (Ne.symm hc1) (Ne.symm hc2)
    · intro u hul
      by_cases f1 : u = v
      · subst f1; rw [hsSw_left]; exact hl.1 hul
      · by_cases f2 : u = v + 1
        · subst f2; rw [hsSw_right]; exact hl.2 hul
        · rw [hsSw_ne f1 f2]; exact hul
    · intro i hi
      show adjN H (i / 8) (7 + i % 8) = _
      rw [hsSw_ne (x := i / 8) (by omega) (by omega)]
      by_cases f1 : 7 + i % 8 = v
      · rw [f1, hsSw_left]
        exact hpre _ (by omega)
      · by_cases f2 : 7 + i % 8 = v + 1
        · rw [f2, hsSw_right]
          exact (hpre _ (by omega)).symm
        · rw [hsSw_ne f1 f2]
    · show adjN H ((8 * k + (v - 7)) / 8) (7 + (8 * k + (v - 7)) % 8) = true
      rw [e1, e2]
      exact hkv
    · rw [e1, e2, hsSw_ne (x := k) (by omega) (by omega), hsSw_left]
      exact hkw

/-- Rows: neighbouring free rows are in lexicographic order in a `Phi`-minimal host. -/
theorem hs_row {X : Case} {H : Graph 15} (hu : Universal 7 H) (hU : Units X H)
    (hmin : ∀ H' : Graph 15, Universal 7 H' ∧ Units X H' → hsPhi H ≤ hsPhi H') : RowLex X H := by
  intro a ha k hk hpre hka
  obtain ⟨h7, hc1, hc2, hl1, hl2⟩ := X.rowSwaps_bd a ha
  cases hkw : adjN H (a + 1) (7 + k) with
  | true => rfl
  | false =>
    exfalso
    have e1 : (8 * a + k) / 8 = a := by omega
    have e2 : (8 * a + k) % 8 = k := by omega
    refine hs_swap_lt hu hU hmin (a := a) (b := a + 1) (by omega) (by omega) ?_ ?_ ?_ (8 * a + k) (by omega) ?_ ?_ ?_
    · intro u hu7
      unfold hsSw
      split
      · omega
      · split <;> omega
    · exact hsSw_ne (Ne.symm hc1) (Ne.symm hc2)
    · intro u hul
      have f1 : u ≠ a := fun e => hl1 (by rw [← e]; exact hul)
      have f2 : u ≠ a + 1 := fun e => hl2 (by rw [← e]; exact hul)
      rw [hsSw_ne f1 f2]
      exact hul
    · intro i hi
      show adjN H (i / 8) (7 + i % 8) = _
      rw [hsSw_ne (x := 7 + i % 8) (by omega) (by omega)]
      by_cases f1 : i / 8 = a
      · rw [f1, hsSw_left]
        exact hpre _ (by omega)
      · rw [hsSw_ne f1 (by omega)]
    · show adjN H ((8 * a + k) / 8) (7 + (8 * a + k) % 8) = true
      rw [e1, e2]
      exact hka
    · rw [e1, e2, hsSw_left, hsSw_ne (x := 7 + k) (by omega) (by omega)]
      exact hkw

/-- **Host symmetry.** A universal host with the units of `X` can be chosen lexicographically normalised. -/
theorem exists_lex (X : Case) {H : Graph 15} (hu : Universal 7 H) (hU : Units X H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ Units X H' ∧ ColLex X H' ∧ RowLex X H' := by
  obtain ⟨H0, ⟨hu0, hU0⟩, hmin⟩ :=
    hs_exists_min (fun H => Universal 7 H ∧ Units X H) (hsPhi H) H ⟨hu, hU⟩ rfl
  exact ⟨H0, hu0, hU0, hs_col hu0 hU0 hmin, hs_row hu0 hU0 hmin⟩

end A370003
