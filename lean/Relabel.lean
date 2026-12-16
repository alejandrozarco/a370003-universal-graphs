import Codes
/-!
# Reductions for the lower bound

* A universal graph with fewer than 12 vertices pads to a universal graph on 12 vertices.
* A universal graph on 12 vertices can be relabelled so that a copy of K_6 sits on vertices 0..5.
* Graphs certified by `treeOK` are connected.
-/
namespace A370003

variable {n : Nat}

theorem reach_trans {G : Graph n} {a b c : Fin n} (h1 : Reach G a b) (h2 : Reach G b c) :
    Reach G a c := by
  induction h2 with
  | refl => exact h1
  | step _ e ih => exact .step ih e

theorem reach_symm {G : Graph n} {a b : Fin n} (h : Reach G a b) : Reach G b a := by
  induction h with
  | refl => exact .refl _
  | @step y z _ e ih =>
    have back : Reach G z y := .step (.refl z) (by rw [G.symm]; exact e)
    exact reach_trans back ih

/-- Every vertex v ≥ 1 has a neighbour u < v. -/
def treeOK (c : Nat) : Bool :=
  (List.range 6).all fun v => v == 0 || (List.range v).any fun u => eA c u v

theorem conn_of_tree {c : Nat} (h : treeOK c = true) : Connected (gOf c) := by
  simp only [treeOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true] at h
  have root : ∀ v (hv : v < 6), Reach (gOf c) ⟨0, by decide⟩ ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv
      rcases h v hv with h0 | ⟨u, hu, e⟩
      · subst h0; exact .refl _
      · exact .step (ih u hu (by omega)) e
  intro a b
  exact reach_trans (reach_symm (root a.val a.isLt)) (root b.val b.isLt)

/-! ## Padding -/

def pad {N : Nat} (H : Graph N) : Graph 12 where
  adj u v := if h : u.val < N ∧ v.val < N then H.adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else false
  symm u v := by
    by_cases h : u.val < N ∧ v.val < N
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, H.symm]
    · rw [dif_neg h, dif_neg (fun g => h ⟨g.2, g.1⟩)]
  loopless u := by
    by_cases h : u.val < N ∧ u.val < N
    · rw [dif_pos h, H.loopless]
    · rw [dif_neg h]

theorem pad_universal {N : Nat} (hN : N ≤ 12) {H : Graph N} (hu : Universal 6 H) :
    Universal 6 (pad H) := by
  intro G hG
  obtain ⟨f, inj, hf⟩ := hu G hG
  refine ⟨fun i => ⟨(f i).val, by have := (f i).isLt; omega⟩, ?_, ?_⟩
  · intro i j e
    exact inj i j (Fin.ext (by simpa using congrArg Fin.val e))
  · intro i j
    show (if h : _ then _ else _) = _
    rw [dif_pos ⟨(f i).isLt, (f j).isLt⟩]
    exact hf i j

/-! ## Relabelling by a transposition -/

def swapF {N : Nat} (a b x : Fin N) : Fin N := if x = a then b else if x = b then a else x

theorem swapF_swapF {N : Nat} (a b x : Fin N) : swapF a b (swapF a b x) = x := by
  unfold swapF
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : b = x
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

def relab {N : Nat} (H : Graph N) (a b : Fin N) : Graph N where
  adj u v := H.adj (swapF a b u) (swapF a b v)
  symm u v := H.symm _ _
  loopless u := H.loopless _

theorem relab_embed {N m : Nat} {H : Graph N} {G : Graph m} (a b : Fin N) {f : Fin m → Fin N}
    (inj : ∀ i j, f i = f j → i = j) (hf : ∀ i j, H.adj (f i) (f j) = G.adj i j) :
    (∀ i j, swapF a b (f i) = swapF a b (f j) → i = j) ∧
    ∀ i j, (relab H a b).adj (swapF a b (f i)) (swapF a b (f j)) = G.adj i j := by
  constructor
  · intro i j e
    apply inj
    have := congrArg (swapF a b) e
    rwa [swapF_swapF, swapF_swapF] at this
  · intro i j
    show H.adj (swapF a b (swapF a b (f i))) (swapF a b (swapF a b (f j))) = _
    rw [swapF_swapF, swapF_swapF]; exact hf i j

theorem relab_universal {N : Nat} {H : Graph N} (a b : Fin N) (hu : Universal 6 H) :
    Universal 6 (relab H a b) := by
  intro G hG
  obtain ⟨f, inj, hf⟩ := hu G hG
  exact ⟨_, relab_embed a b inj hf⟩

/-! ## Anchoring K_6 on vertices 0..5 -/

/-- The complete graph on six vertices. -/
def K6 : Graph 6 := gOf 32767

theorem K6_adj (i j : Fin 6) (h : i ≠ j) : K6.adj i j = true := by
  revert i j; decide

theorem K6_conn : Connected K6 := conn_of_tree (by decide)

/-- After `k` swaps the K_6 copy fixes 0..k-1. -/
theorem anchor_step (k : Nat) (hk : k ≤ 6) {H : Graph 12} (hu : Universal 6 H) :
    ∃ H' : Graph 12, Universal 6 H' ∧ ∃ f : Fin 6 → Fin 12, (∀ i j, f i = f j → i = j) ∧
      (∀ i j, H'.adj (f i) (f j) = K6.adj i j) ∧ ∀ i : Fin 6, i.val < k → (f i).val = i.val := by
  induction k with
  | zero =>
    obtain ⟨f, inj, hf⟩ := hu K6 K6_conn
    exact ⟨H, hu, f, inj, hf, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨H', hu', f, inj, hf, fix⟩ := ih (by omega)
    let a : Fin 12 := ⟨k, by omega⟩
    let ki : Fin 6 := ⟨k, by omega⟩
    obtain ⟨inj', hf'⟩ := relab_embed a (f ki) inj hf
    refine ⟨relab H' a (f ki), relab_universal _ _ hu', _, inj', hf', ?_⟩
    intro i hi
    by_cases e : i.val = k
    · have : i = ki := Fin.ext e
      subst this
      show (swapF a (f ki) (f ki)).val = k
      unfold swapF
      by_cases g : f ki = a
      · simp [g, a]
      · simp [g, a]
    · have fi := fix i (by omega)
      have n1 : f i ≠ a := by intro g; apply e; rw [← fi, g]
      have n2 : f i ≠ f ki := by
        intro g; apply e; have := inj _ _ g; rw [this]
      show (swapF a (f ki) (f i)).val = i.val
      unfold swapF
      simp [n1, n2, fi]

theorem anchor {H : Graph 12} (hu : Universal 6 H) :
    ∃ H' : Graph 12, Universal 6 H' ∧
      ∀ u v : Fin 12, u.val < 6 → v.val < 6 → u ≠ v → H'.adj u v = true := by
  obtain ⟨H', hu', f, _, hf, fix⟩ := anchor_step 6 (by decide) hu
  refine ⟨H', hu', ?_⟩
  intro u v hu6 hv6 ne
  have eu : f ⟨u.val, hu6⟩ = u := Fin.ext (fix _ hu6)
  have ev : f ⟨v.val, hv6⟩ = v := Fin.ext (fix _ hv6)
  have := hf ⟨u.val, hu6⟩ ⟨v.val, hv6⟩
  rw [eu, ev] at this
  rw [this]
  apply K6_adj
  intro g; apply ne; exact Fin.ext (by simpa using congrArg Fin.val g)

end A370003
