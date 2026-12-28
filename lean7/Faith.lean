import Sem
/-!
# Faithfulness of the encoding

`faith`: if `H` has the placement units of `X`, `F t` embeds target `t` in `H` for `t = 0..14`, and (for the
placements with symmetry breaking, B and D) the embeddings respect the chain pairs and `H` satisfies the
lexicographic conditions, then the assignment `asg H F` satisfies every clause of `cnf X`.

The theorem `faith` is assembled from one lemma per clause family:

* `anchor_sat`  K_7 on 0..6
* `star_sat`    the induced star
* `base_sat`    alo / amo / inj / ind of one target            (ported from the a(6) proof)
* `chain_sat`   chain clauses of one target
* `colLex_sat`, `rowLex_sat`   the `lexle` families, both through `faith_lexle_sat`, a lemma about `lexle n x y`
                under an arbitrary assignment (`faith_lexClause_sat` handles a single clause)

All of them are proved here; the file contains no unproved declaration and uses no compiled evaluation.

Paper proofs.
anchor: clause `[e(u,v)]`, `u < v < 7`; `asg_e` turns it into `H.adj u v`, true by `hU.1`.
star:   `[e(c,l)]`, `l ∈ X.leaves`: true by `hU.2.1` (`Case.centre_lt`, `Case.leaves_lt` give the bounds);
        `[-e(l,l')]` with `(l,l') ∈ pairs X.leaves`: `mem_pairs` gives `l, l' ∈ X.leaves`, false edge by `hU.2.2`.
chain:  `[-m(t,i,u), -m(t,j,w)]` with `(i,j) ∈ chainPairs t`, `w < u`: `chainPairs_lt` gives `i, j < 7`; if both
        literals were false then `F t i = u`, `F t j = w`, so `F t j < F t i`, against `ChainOK`.
lexle:  clause `(k, p)` is `[±x_i, ±y_i : i < k] ++ [-x_k, y_k]`. If for some `i < k` the values `a(x_i)`, `a(y_i)`
        are not both equal to bit `i` of `p`, one of the two literals at `i` is true. Otherwise `a(x_i) = a(y_i)`
        for all `i < k`, and `ColLe` / `RowLe` gives `a(x_k) = true → a(y_k) = true`, so `-x_k` or `y_k` is true.
        Here `a(x_i) = adjN H i v` resp. `adjN H a (7+i)` by `asg_eN` (bounds from `Case.colSwaps_bd`, `Case.rowSwaps_bd`).
-/
open Std.Sat

namespace A370003

variable {X : Case} {H : Graph 15} {F : Nat → Fin 7 → Fin 15}

theorem anchor_sat (hU : Units X H) :
    ∀ cl ∈ anchorCl, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [anchorCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq] at hm
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := hm
  have hu' : u < 15 := by omega
  have hv' : v < 15 := by omega
  have a := asg_e H F ⟨u, hu'⟩ ⟨v, hv'⟩
  have c : H.adj ⟨u, hu'⟩ ⟨v, hv'⟩ = true :=
    hU.1 ⟨u, hu'⟩ ⟨v, hv'⟩ hu hv (fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega)
  simp only at a
  simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
  rw [a, c]
  rfl

theorem star_sat (hU : Units X H) :
    ∀ cl ∈ starCl X, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [starCl, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨l, hl, rfl⟩ | ⟨p, hp, rfl⟩
  · -- centre - leaf edge
    have hl' : l < 15 := X.leaves_lt l hl
    have c : H.adj ⟨X.centre, X.centre_lt⟩ ⟨l, hl'⟩ = true :=
      hU.2.1 ⟨X.centre, X.centre_lt⟩ ⟨l, hl'⟩ rfl hl
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    rw [asg_eN H F X.centre_lt hl', adjN_lt H X.centre_lt hl', c]
    rfl
  · -- leaf - leaf non-edge
    obtain ⟨h1, h2⟩ := mem_pairs hp
    have b1 : p.1 < 15 := X.leaves_lt _ h1
    have b2 : p.2 < 15 := X.leaves_lt _ h2
    have c : H.adj ⟨p.1, b1⟩ ⟨p.2, b2⟩ = false := hU.2.2 ⟨p.1, b1⟩ ⟨p.2, b2⟩ h1 h2
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    rw [asg_eN H F b1 b2, adjN_lt H b1 b2, c]
    rfl

/-- alo, amo, inj, ind for one target. -/
theorem base_sat {t : Nat} (g : Emb (tgt t) H (F t)) :
    ∀ cl ∈ aloCl t ++ amoCl t ++ injCl t ++ indCl t (tcode t), CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · -- at least one image
    simp only [aloCl, List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    simp only [CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range]
    refine ⟨(F t ⟨i, hi⟩).val, (F t ⟨i, hi⟩).isLt, ?_⟩
    have := asg_m H F t ⟨i, hi⟩ _ (F t ⟨i, hi⟩).isLt
    simp only [Function.comp_apply]; rw [this]; simp
  · -- at most one image
    simp only [amoCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨i, hi, u, hu, w, hw, huw, rfl⟩ := hm
    have a1 := asg_m H F t ⟨i, hi⟩ u hu
    have a2 := asg_m H F t ⟨i, hi⟩ w hw
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    simp only at a1 a2
    rw [a1, a2]
    by_cases e : (F t ⟨i, hi⟩).val = u
    · have : (F t ⟨i, hi⟩).val ≠ w := by omega
      simp [this]
    · simp [e]
  · -- injective
    simp only [injCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨u, hu, i, hi, j, hj, hij, rfl⟩ := hm
    have a1 := asg_m H F t ⟨i, hi⟩ u hu
    have a2 := asg_m H F t ⟨j, hj⟩ u hu
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    simp only at a1 a2
    rw [a1, a2]
    by_cases e : (F t ⟨i, hi⟩).val = u
    · have : (F t ⟨j, hj⟩).val ≠ u := by
        intro e2
        have := g.1 ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext (by rw [e, e2]))
        simp at this; omega
      simp [this]
    · simp [e]
  · -- induced adjacency
    simp only [indCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨i, hi, j, hj, u, hu, v, hv, ⟨_, huv⟩, rfl⟩ := hm
    have a1 := asg_m H F t ⟨i, hi⟩ u hu
    have a2 := asg_m H F t ⟨j, hj⟩ v hv
    have a3 := asg_e H F ⟨u, hu⟩ ⟨v, hv⟩
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    simp only at a1 a2 a3
    rw [a1, a2, a3]
    by_cases e1 : (F t ⟨i, hi⟩).val = u
    · by_cases e2 : (F t ⟨j, hj⟩).val = v
      · have := g.2 ⟨i, hi⟩ ⟨j, hj⟩
        have x1 : F t ⟨i, hi⟩ = ⟨u, hu⟩ := Fin.ext e1
        have x2 : F t ⟨j, hj⟩ = ⟨v, hv⟩ := Fin.ext e2
        rw [x1, x2, tgt_adj] at this
        simp [this]
      · simp [e2]
    · simp [e1]

theorem chain_sat {t : Nat} (hc : ChainOK t (F t)) :
    ∀ cl ∈ chainCl t, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [chainCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq] at hm
  obtain ⟨p, hp, u, hu, w, hw, hwu, rfl⟩ := hm
  obtain ⟨hi, hj⟩ := chainPairs_lt hp
  have a1 := asg_m H F t ⟨p.1, hi⟩ u hu
  have a2 := asg_m H F t ⟨p.2, hj⟩ w hw
  have le : (F t ⟨p.1, hi⟩).val ≤ (F t ⟨p.2, hj⟩).val := hc ⟨p.1, hi⟩ ⟨p.2, hj⟩ hp
  simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
  simp only at a1 a2
  rw [a1, a2]
  by_cases e : (F t ⟨p.1, hi⟩).val = u
  · have : (F t ⟨p.2, hj⟩).val ≠ w := by omega
    simp [this]
  · simp [e]

/-- One clause of `lexle` under an arbitrary assignment `a`: clause `(k, p)` is true as soon as
"`a (x i) = a (y i)` for all `i < k`" implies `a (x k) ≤ a (y k)`. (No assumption on `p`.) -/
theorem faith_lexClause_sat (a : Nat → Bool) (x y : Nat → Nat) (k p : Nat)
    (h : (∀ i, i < k → a (x i) = a (y i)) → a (x k) = true → a (y k) = true) :
    CNF.Clause.eval a (lexClause x y k p) = true := by
  simp only [CNF.Clause.eval, lexClause, List.any_append, Bool.or_eq_true]
  by_cases hq : ∀ i, i < k → a (x i) = a (y i)
  · -- all earlier positions agree: the last two literals decide
    right
    have hk := h hq
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases e : a (x k) with
    | false => rfl
    | true => rw [hk e]; rfl
  · -- some earlier position differs: one of its two literals is true, whatever bit `i` of `p` is
    left
    have ⟨i, hi, hne⟩ : ∃ i, i < k ∧ a (x i) ≠ a (y i) :=
      Classical.byContradiction fun hn => hq fun i hi =>
        Classical.byContradiction fun hne => hn ⟨i, hi, hne⟩
    rw [List.any_eq_true]
    by_cases hb : p.testBit i = true
    · cases ex : a (x i) with
      | false =>
        refine ⟨(x i, false), ?_, by simp [ex]⟩
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_range.2 hi, by rw [ite_eq_left hb]; exact List.mem_cons_self⟩
      | true =>
        have ey : a (y i) = false := by
          cases ey : a (y i) with
          | false => rfl
          | true => exact absurd (ex.trans ey.symm) hne
        refine ⟨(y i, false), ?_, by simp [ey]⟩
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_range.2 hi, by
          rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    · cases ex : a (x i) with
      | true =>
        refine ⟨(x i, true), ?_, by simp [ex]⟩
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_range.2 hi, by rw [ite_eq_right hb]; exact List.mem_cons_self⟩
      | false =>
        have ey : a (y i) = true := by
          cases ey : a (y i) with
          | true => rfl
          | false => exact absurd (ex.trans ey.symm) hne
        refine ⟨(y i, true), ?_, by simp [ey]⟩
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_range.2 hi, by
          rw [ite_eq_right hb]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- All clauses of `lexle n x y` are true under `a` if `(a (x 0), …, a (x (n-1)))` is lexicographically at most
`(a (y 0), …, a (y (n-1)))`, stated as: at the first position where they differ, `x` has `false`. -/
theorem faith_lexle_sat (a : Nat → Bool) (n : Nat) (x y : Nat → Nat)
    (h : ∀ k, k < n → (∀ i, i < k → a (x i) = a (y i)) → a (x k) = true → a (y k) = true) :
    ∀ cl ∈ lexle n x y, CNF.Clause.eval a cl = true := by
  intro cl hm
  simp only [lexle, List.mem_flatMap, List.mem_map, List.mem_range] at hm
  obtain ⟨k, hk, p, _, rfl⟩ := hm
  exact faith_lexClause_sat a x y k p (h k hk)

theorem colLex_sat (h : ColLex X H) :
    ∀ cl ∈ colLexCl X, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [colLexCl, List.mem_flatMap] at hm
  obtain ⟨v, hv, hm⟩ := hm
  obtain ⟨_, hv1, _⟩ := X.colSwaps_bd v hv
  have hv0 : v < 15 := by omega
  have ex : ∀ r, r < 7 → asg H F (eVar r v) = adjN H r v :=
    fun r hr => asg_eN H F (by omega) hv0
  have ey : ∀ r, r < 7 → asg H F (eVar r (v + 1)) = adjN H r (v + 1) :=
    fun r hr => asg_eN H F (by omega) hv1
  refine faith_lexle_sat (asg H F) 7 _ _ ?_ cl hm
  intro k hk hpre hx
  rw [ex k hk] at hx
  rw [ey k hk]
  refine h v hv k hk (fun i hi => ?_) hx
  have := hpre i hi
  rw [ex i (by omega), ey i (by omega)] at this
  exact this

theorem rowLex_sat (h : RowLex X H) :
    ∀ cl ∈ rowLexCl X, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [rowLexCl, List.mem_flatMap] at hm
  obtain ⟨r, hr, hm⟩ := hm
  obtain ⟨hr1, _⟩ := X.rowSwaps_bd r hr
  have ex : ∀ k, k < 8 → asg H F (eVar r (7 + k)) = adjN H r (7 + k) :=
    fun k hk => asg_eN H F (by omega) (by omega)
  have ey : ∀ k, k < 8 → asg H F (eVar (r + 1) (7 + k)) = adjN H (r + 1) (7 + k) :=
    fun k hk => asg_eN H F (by omega) (by omega)
  refine faith_lexle_sat (asg H F) 8 _ _ ?_ cl hm
  intro k hk hpre hx
  rw [ex k hk] at hx
  rw [ey k hk]
  refine h r hr k hk (fun i hi => ?_) hx
  have := hpre i hi
  rw [ex i (by omega), ey i (by omega)] at this
  exact this

/-- **Faithfulness.** The assignment built from `H` and the embeddings `F` satisfies `cnf X`. -/
theorem faith (X : Case) (H : Graph 15) (F : Nat → Fin 7 → Fin 15)
    (hU : Units X H)
    (hF : ∀ t, t < 15 → Emb (tgt t) H (F t))
    (hC : X.sym = true → ∀ t, t < 15 → ChainOK t (F t))
    (hL : X.sym = true → ColLex X H ∧ RowLex X H) :
    (cnf X).eval (asg H F) = true := by
  simp only [CNF.eval, cnf, List.all_toArray, List.all_eq_true]
  intro cl hm
  simp only [cnfList, List.mem_append, List.mem_flatMap, List.mem_range] at hm
  rcases hm with ((hm | hm) | ⟨t, ht, hm⟩) | hm
  · exact anchor_sat hU cl hm
  · exact star_sat hU cl hm
  · rw [targetCl, List.mem_append] at hm
    rcases hm with hm | hm
    · exact base_sat (hF t ht) cl hm
    · by_cases hs : X.sym = true
      · rw [hs, ite_eq_left rfl] at hm
        exact chain_sat (hC hs t ht) cl hm
      · rw [Bool.not_eq_true] at hs
        rw [hs] at hm
        exact absurd hm (by simp)
  · by_cases hs : X.sym = true
    · rw [hs, ite_eq_left rfl, List.mem_append] at hm
      rcases hm with hm | hm
      · exact colLex_sat (hL hs).1 cl hm
      · exact rowLex_sat (hL hs).2 cl hm
    · rw [Bool.not_eq_true] at hs
      rw [hs] at hm
      exact absurd hm (by simp)

end A370003
