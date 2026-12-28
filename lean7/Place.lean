import Basic
/-!
# Reductions for the lower bound a(7) ≥ 16: padding, relabelling, placement of K_7 and K_{1,6}

* `pad_universal`      a universal graph on `N ≤ M` vertices pads to one on exactly `M` vertices.
* `Perm`, `relabel`, `relabel_universal`   relabelling by an arbitrary permutation keeps universality.
* `exists_perm_move`, `exists_perm_prefix`, `exists_perm_list`   a permutation carrying any distinct
  vertices to any prescribed distinct positions.
* `K7`, `star7`, `K7_conn`, `star7_conn`   the complete graph and the star K_{1,6}, both connected.
* `placement`          THE PLACEMENT THEOREM for any host size `N ≥ 14`: a universal graph can be
  relabelled so that K_7 sits on 0..6 and the star sits in one of four positions A, B, C, D.
* `placement15`, `placement16`, `claim7_of_cases`   the same with `Fin` literals, and the reduction
  of `Claim7` to four statements about 15-vertex graphs.

Why four cases: the six leaves of the star are pairwise non-adjacent, so at most one of them lies
in the clique (`leaf_unique`); the centre lies in the clique or not.
-/
namespace A370003

variable {N : Nat}

/-! ## Reachability -/

theorem reach_trans {n : Nat} {G : Graph n} {a b c : Fin n} (h1 : Reach G a b) (h2 : Reach G b c) :
    Reach G a c := by
  induction h2 with
  | refl => exact h1
  | step _ e ih => exact .step ih e

theorem reach_symm {n : Nat} {G : Graph n} {a b : Fin n} (h : Reach G a b) : Reach G b a := by
  induction h with
  | refl => exact .refl _
  | @step y z _ e ih =>
    have back : Reach G z y := .step (.refl z) (by rw [G.symm]; exact e)
    exact reach_trans back ih

/-! ## Padding -/

/-- `H` with isolated vertices added (or, if `M < N`, restricted) to live on `M` vertices. -/
def pad (M : Nat) {N : Nat} (H : Graph N) : Graph M where
  adj u v := if h : u.val < N ∧ v.val < N then H.adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else false
  symm u v := by
    by_cases h : u.val < N ∧ v.val < N
    · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩, H.symm]
    · rw [dite_eq_right h, dite_eq_right (fun g => h ⟨g.2, g.1⟩)]
  loopless u := by
    by_cases h : u.val < N ∧ u.val < N
    · rw [dite_eq_left h, H.loopless]
    · rw [dite_eq_right h]

theorem pad_universal {n N M : Nat} (hN : N ≤ M) {H : Graph N} (hu : Universal n H) :
    Universal n (pad M H) := by
  intro G hG
  obtain ⟨f, inj, hf⟩ := hu G hG
  refine ⟨fun i => ⟨(f i).val, Nat.lt_of_lt_of_le (f i).isLt hN⟩, ?_, ?_⟩
  · intro i j e
    exact inj i j (Fin.ext (by simpa using congrArg Fin.val e))
  · intro i j
    show (if h : _ then _ else _) = _
    rw [dite_eq_left ⟨(f i).isLt, (f j).isLt⟩]
    exact hf i j

/-! ## Permutations and relabelling -/

/-- A permutation of `Fin N`, given with its inverse. -/
structure Perm (N : Nat) where
  to : Fin N → Fin N
  inv : Fin N → Fin N
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ x, to (inv x) = x

theorem Perm.to_inj (σ : Perm N) {x y : Fin N} (h : σ.to x = σ.to y) : x = y := by
  have := congrArg σ.inv h
  rwa [σ.inv_to, σ.inv_to] at this

theorem Perm.inv_inj (σ : Perm N) {x y : Fin N} (h : σ.inv x = σ.inv y) : x = y := by
  have := congrArg σ.to h
  rwa [σ.to_inv, σ.to_inv] at this

def Perm.one (N : Nat) : Perm N := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Perm.symm (σ : Perm N) : Perm N := ⟨σ.inv, σ.to, σ.to_inv, σ.inv_to⟩

/-- Composition: `(σ.mul τ).to x = σ.to (τ.to x)`. -/
def Perm.mul (σ τ : Perm N) : Perm N where
  to x := σ.to (τ.to x)
  inv x := τ.inv (σ.inv x)
  inv_to x := by rw [σ.inv_to, τ.inv_to]
  to_inv x := by rw [τ.to_inv, σ.to_inv]

def swapF (a b x : Fin N) : Fin N := if x = a then b else if x = b then a else x

theorem swapF_swapF (a b x : Fin N) : swapF a b (swapF a b x) = x := by
  unfold swapF
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : b = x
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapF_left (a b : Fin N) : swapF a b a = b := by simp [swapF]

theorem swapF_right (a b : Fin N) : swapF a b b = a := by
  unfold swapF
  by_cases h : b = a <;> simp [h]

theorem swapF_of_ne {a b x : Fin N} (h1 : x ≠ a) (h2 : x ≠ b) : swapF a b x = x := by
  simp [swapF, h1, h2]

/-- The transposition of `a` and `b`. -/
def Perm.swap (a b : Fin N) : Perm N := ⟨swapF a b, swapF a b, swapF_swapF a b, swapF_swapF a b⟩

theorem Perm.swap_to (a b x : Fin N) : (Perm.swap a b).to x = swapF a b x := rfl

/-- `H` relabelled by `σ`: vertex `u` of the new graph is vertex `σ.to u` of `H`. -/
def relabel (H : Graph N) (σ : Perm N) : Graph N where
  adj u v := H.adj (σ.to u) (σ.to v)
  symm _ _ := H.symm _ _
  loopless _ := H.loopless _

theorem relabel_adj (H : Graph N) (σ : Perm N) (u v : Fin N) :
    (relabel H σ).adj u v = H.adj (σ.to u) (σ.to v) := rfl

theorem relabel_induced {m : Nat} {H : Graph N} {G : Graph m} (σ : Perm N) (h : InducedIn G H) :
    InducedIn G (relabel H σ) := by
  obtain ⟨f, inj, hf⟩ := h
  refine ⟨fun i => σ.inv (f i), ?_, ?_⟩
  · intro i j e
    exact inj i j (σ.inv_inj e)
  · intro i j
    show H.adj (σ.to (σ.inv (f i))) (σ.to (σ.inv (f j))) = _
    rw [σ.to_inv, σ.to_inv]; exact hf i j

/-- Relabelling by an arbitrary permutation keeps universality. -/
theorem relabel_universal {n : Nat} {H : Graph N} (σ : Perm N) (hu : Universal n H) :
    Universal n (relabel H σ) :=
  fun G hG => relabel_induced σ (hu G hG)

/-- Distinct vertices `x 0, …, x (k-1)` can be carried to distinct positions `p 0, …, p (k-1)`:
there is a permutation `σ` with `σ.to (p i) = x i`, so that in `relabel H σ` the vertex at
position `p i` is the old vertex `x i`. -/
theorem exists_perm_move {k : Nat} (x p : Fin k → Fin N)
    (xinj : ∀ i j, x i = x j → i = j) (pinj : ∀ i j, p i = p j → i = j) :
    ∃ σ : Perm N, ∀ i, σ.to (p i) = x i := by
  have aux : ∀ j, j ≤ k → ∃ σ : Perm N, ∀ i : Fin k, i.val < j → σ.to (p i) = x i := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨Perm.one N, fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨σ, hσ⟩ := ih (by omega)
      refine ⟨σ.mul (Perm.swap (p ⟨j, by omega⟩) (σ.inv (x ⟨j, by omega⟩))), ?_⟩
      intro i hi
      show σ.to (swapF (p ⟨j, _⟩) (σ.inv (x ⟨j, _⟩)) (p i)) = x i
      by_cases e : i.val = j
      · have ei : i = ⟨j, by omega⟩ := Fin.ext e
        rw [ei, swapF_left, σ.to_inv]
      · have h1 : p i ≠ p ⟨j, by omega⟩ := fun g => e (congrArg Fin.val (pinj _ _ g))
        have h2 : p i ≠ σ.inv (x ⟨j, by omega⟩) := by
          intro g
          have := hσ i (by omega)
          rw [g, σ.to_inv] at this
          exact e (congrArg Fin.val (xinj _ _ this.symm))
        rw [swapF_of_ne h1 h2]; exact hσ i (by omega)
  obtain ⟨σ, hσ⟩ := aux k (Nat.le_refl k)
  exact ⟨σ, fun i => hσ i i.isLt⟩

/-- Distinct vertices `x 0, …, x (k-1)` can be carried to positions `0, …, k-1`. -/
theorem exists_perm_prefix {k : Nat} (hk : k ≤ N) (x : Fin k → Fin N)
    (xinj : ∀ i j, x i = x j → i = j) :
    ∃ σ : Perm N, ∀ (u : Fin N) (i : Fin k), u.val = i.val → σ.to u = x i := by
  obtain ⟨σ, hσ⟩ := exists_perm_move x (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) xinj
    (fun i j e => Fin.ext (by simpa using congrArg Fin.val e))
  refine ⟨σ, fun u i e => ?_⟩
  have : u = ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := Fin.ext e
  rw [this]; exact hσ i

/-- List form: if `xs` and `ys` are duplicate-free lists of vertices of the same length, some
permutation `σ` has `σ.to ys[i] = xs[i]` for all `i`; in `relabel H σ` the vertex at position
`ys[i]` is the old vertex `xs[i]`. -/
theorem exists_perm_list (xs ys : List (Fin N)) (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : xs.length = ys.length) :
    ∃ σ : Perm N, ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), σ.to ys[i] = xs[i] := by
  obtain ⟨σ, hσ⟩ := exists_perm_move (k := xs.length) (fun i => xs[i.val])
    (fun i => ys[i.val]'(hl ▸ i.isLt))
    (fun i j e => Fin.ext (hx.getElem_inj.mp e)) (fun i j e => Fin.ext (hy.getElem_inj.mp e))
  exact ⟨σ, fun i h1 _ => hσ ⟨i, h1⟩⟩

/-! ## The two anchor graphs -/

/-- The complete graph on seven vertices. -/
def K7 : Graph 7 where
  adj i j := i != j
  symm := by decide
  loopless := by decide

/-- The star K_{1,6}: centre 0, leaves 1..6. -/
def star7 : Graph 7 where
  adj i j := (i == 0) != (j == 0)
  symm := by decide
  loopless := by decide

theorem K7_adj {i j : Fin 7} (h : i ≠ j) : K7.adj i j = true := by
  revert i j; decide

theorem star7_centre {t : Fin 7} (h : t ≠ 0) : star7.adj 0 t = true := by
  revert t; decide

theorem star7_leaves {t t' : Fin 7} (h : t ≠ 0) (h' : t' ≠ 0) : star7.adj t t' = false := by
  revert t t'; decide

theorem K7_conn : Connected K7 := by
  intro a b
  by_cases h : a = b
  · subst h; exact .refl _
  · exact .step (.refl a) (K7_adj h)

theorem star7_conn : Connected star7 := by
  have root : ∀ v : Fin 7, Reach star7 0 v := by
    intro v
    by_cases h : v = 0
    · subst h; exact .refl _
    · exact .step (.refl 0) (star7_centre h)
  intro a b
  exact reach_trans (reach_symm (root a)) (root b)

/-! ## Embeddings of the anchors and their reindexing -/

/-- `f` embeds `G` in `H` as an induced subgraph. (`InducedIn G H` is `∃ f, Emb G H f`.) -/
def Emb {n N : Nat} (G : Graph n) (H : Graph N) (f : Fin n → Fin N) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ ∀ i j, H.adj (f i) (f j) = G.adj i j

theorem Emb.K7_perm {H : Graph N} {f : Fin 7 → Fin N} (h : Emb K7 H f) (τ : Perm 7) :
    Emb K7 H (fun i => f (τ.to i)) := by
  refine ⟨fun i j e => τ.to_inj (h.1 _ _ e), fun i j => ?_⟩
  show H.adj (f (τ.to i)) (f (τ.to j)) = _
  rw [h.2]
  by_cases e : i = j
  · subst e; rw [K7.loopless, K7.loopless]
  · rw [K7_adj e, K7_adj (fun g => e (τ.to_inj g))]

theorem Emb.star_perm {H : Graph N} {g : Fin 7 → Fin N} (h : Emb star7 H g) (ρ : Perm 7)
    (h0 : ρ.to 0 = 0) : Emb star7 H (fun i => g (ρ.to i)) := by
  refine ⟨fun i j e => ρ.to_inj (h.1 _ _ e), fun i j => ?_⟩
  show H.adj (g (ρ.to i)) (g (ρ.to j)) = _
  rw [h.2]
  have key : ∀ i, (ρ.to i == 0) = (i == 0) := by
    intro i
    by_cases e : i = 0
    · subst e; rw [h0]
    · have : ρ.to i ≠ 0 := fun q => e (ρ.to_inj (q.trans h0.symm))
      rw [beq_false_of_ne this, beq_false_of_ne e]
  show ((ρ.to i == 0) != (ρ.to j == 0)) = ((i == 0) != (j == 0))
  rw [key, key]

/-- The leaves of the star are independent, so at most one of them lies in the clique. -/
theorem leaf_unique {H : Graph N} {f g : Fin 7 → Fin N} (hf : Emb K7 H f) (hg : Emb star7 H g)
    {a a' t t' : Fin 7} (ht : t ≠ 0) (ht' : t' ≠ 0) (e : f a = g t) (e' : f a' = g t') :
    t = t' := by
  by_cases h : t = t'
  · exact h
  · have ne : a ≠ a' := by
      intro q; subst q; exact h (hg.1 _ _ (e.symm.trans e'))
    have h1 := hf.2 a a'
    rw [K7_adj ne, e, e', hg.2, star7_leaves ht ht'] at h1
    exact absurd h1 (by decide)

/-! ## Placing the clique on 0..6 and part of the star behind it -/

/-- Put `f 0, …, f 6` on positions `0..6` and `g d, …, g (d+m-1)` on positions `7..7+m-1`. -/
theorem glue {f g : Fin 7 → Fin N} (finj : ∀ i j, f i = f j → i = j)
    (ginj : ∀ i j, g i = g j → i = j) (d m : Nat) (hd : d + m ≤ 7) (hN : 7 + m ≤ N)
    (disj : ∀ a t : Fin 7, d ≤ t.val → t.val < d + m → f a ≠ g t) :
    ∃ σ : Perm N, (∀ (u : Fin N) (i : Fin 7), u.val = i.val → σ.to u = f i) ∧
      ∀ (u : Fin N) (t : Fin 7), d ≤ t.val → t.val < d + m → u.val + d = 7 + t.val →
        σ.to u = g t := by
  let F : Fin (7 + m) → Fin N := fun i =>
    if h : i.val < 7 then f ⟨i.val, h⟩ else g ⟨i.val - 7 + d, by have := i.isLt; omega⟩
  have Fpos : ∀ (i : Fin (7 + m)) (h : i.val < 7), F i = f ⟨i.val, h⟩ := fun i h => dite_eq_left h
  have Fneg : ∀ (i : Fin (7 + m)) (h : ¬ i.val < 7),
      F i = g ⟨i.val - 7 + d, by have := i.isLt; omega⟩ := fun i h => dite_eq_right h
  have Finj : ∀ i j, F i = F j → i = j := by
    intro i j e
    have hi' := i.isLt; have hj' := j.isLt
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · rw [Fpos i hi, Fpos j hj] at e
      exact Fin.ext (by simpa using congrArg Fin.val (finj _ _ e))
    · rw [Fpos i hi, Fneg j hj] at e
      exact absurd e (disj _ _ (by show d ≤ j.val - 7 + d; omega)
        (by show j.val - 7 + d < d + m; omega))
    · rw [Fneg i hi, Fpos j hj] at e
      exact absurd e.symm (disj _ _ (by show d ≤ i.val - 7 + d; omega)
        (by show i.val - 7 + d < d + m; omega))
    · rw [Fneg i hi, Fneg j hj] at e
      have q : i.val - 7 + d = j.val - 7 + d := by simpa using congrArg Fin.val (ginj _ _ e)
      exact Fin.ext (by omega)
  obtain ⟨σ, hσ⟩ := exists_perm_prefix hN F Finj
  refine ⟨σ, ?_, ?_⟩
  · intro u i e
    have hi := i.isLt
    rw [hσ u ⟨i.val, by omega⟩ e, Fpos _ hi]
  · intro u t h1 h2 e
    have ht := t.isLt
    have hu7 : ¬ u.val < 7 := by omega
    rw [hσ u ⟨u.val, by omega⟩ rfl, Fneg _ hu7]
    congr 1
    exact Fin.ext (by show u.val - 7 + d = t.val; omega)

/-! ## The placement predicates -/

/-- Vertices `0..m-1` of `H` are pairwise adjacent. -/
def CliqueN (H : Graph N) (m : Nat) : Prop :=
  ∀ u v : Fin N, u.val < m → v.val < m → u ≠ v → H.adj u v = true

/-- The vertex numbered `c` is adjacent to every vertex whose number is in `L`, and the vertices
numbered in `L` are pairwise non-adjacent. (Meaningful when `c` and all of `L` are below `N`.) -/
def StarN (H : Graph N) (c : Nat) (L : List Nat) : Prop :=
  (∀ u v : Fin N, u.val = c → v.val ∈ L → H.adj u v = true) ∧
  (∀ u v : Fin N, u.val ∈ L → v.val ∈ L → H.adj u v = false)

/-- Placement A: K_7 on 0..6, star centre 0 (in the clique), leaves 7..12 (outside). -/
def PlaceA (H : Graph N) : Prop := CliqueN H 7 ∧ StarN H 0 [7, 8, 9, 10, 11, 12]
/-- Placement B: K_7 on 0..6, star centre 0 and leaf 1 in the clique, leaves 7..11 outside. -/
def PlaceB (H : Graph N) : Prop := CliqueN H 7 ∧ StarN H 0 [1, 7, 8, 9, 10, 11]
/-- Placement C: K_7 on 0..6, star centre 7 and leaves 8..13, all outside the clique. -/
def PlaceC (H : Graph N) : Prop := CliqueN H 7 ∧ StarN H 7 [8, 9, 10, 11, 12, 13]
/-- Placement D: K_7 on 0..6, star centre 7 outside, leaf 0 in the clique, leaves 8..12 outside. -/
def PlaceD (H : Graph N) : Prop := CliqueN H 7 ∧ StarN H 7 [0, 8, 9, 10, 11, 12]

theorem cliqueN_of {H : Graph N} {f : Fin 7 → Fin N} (hf : Emb K7 H f) (σ : Perm N)
    (hσ : ∀ (u : Fin N) (i : Fin 7), u.val = i.val → σ.to u = f i) : CliqueN (relabel H σ) 7 := by
  intro u v hu hv ne
  show H.adj (σ.to u) (σ.to v) = true
  rw [hσ u ⟨u.val, hu⟩ rfl, hσ v ⟨v.val, hv⟩ rfl, hf.2]
  exact K7_adj (fun q => ne (Fin.ext (by simpa using congrArg Fin.val q)))

theorem starN_of {H : Graph N} {g : Fin 7 → Fin N} (hg : Emb star7 H g) (σ : Perm N)
    (c : Nat) (L : List Nat) (hc : ∀ u : Fin N, u.val = c → σ.to u = g 0)
    (hL : ∀ u : Fin N, u.val ∈ L → ∃ t : Fin 7, t ≠ 0 ∧ σ.to u = g t) :
    StarN (relabel H σ) c L := by
  constructor
  · intro u v hu hv
    obtain ⟨t, ht, e⟩ := hL v hv
    show H.adj (σ.to u) (σ.to v) = true
    rw [hc u hu, e, hg.2]; exact star7_centre ht
  · intro u v hu hv
    obtain ⟨t, ht, e⟩ := hL u hu
    obtain ⟨t', ht', e'⟩ := hL v hv
    show H.adj (σ.to u) (σ.to v) = false
    rw [e, e', hg.2]; exact star7_leaves ht ht'

/-- A relabelling that maps positions `0..m-1` into themselves keeps the clique there. -/
theorem cliqueN_relabel {H : Graph N} {m : Nat} (h : CliqueN H m) (σ : Perm N)
    (hσ : ∀ u : Fin N, u.val < m → (σ.to u).val < m) : CliqueN (relabel H σ) m :=
  fun u v hu hv ne => h _ _ (hσ u hu) (hσ v hv) (fun q => ne (σ.to_inj q))

/-- A relabelling that fixes the centre position and maps leaf positions to leaf positions
keeps the star there. -/
theorem starN_relabel {H : Graph N} {c : Nat} {L : List Nat} (h : StarN H c L) (σ : Perm N)
    (hc : ∀ u : Fin N, u.val = c → (σ.to u).val = c)
    (hL : ∀ u : Fin N, u.val ∈ L → (σ.to u).val ∈ L) : StarN (relabel H σ) c L :=
  ⟨fun u v hu hv => h.1 _ _ (hc u hu) (hL v hv), fun u v hu hv => h.2 _ _ (hL u hu) (hL v hv)⟩

theorem fin7_ne_zero {t : Fin 7} (h : t.val ≠ 0) : t ≠ 0 := fun q => h (by rw [q]; rfl)

/-! ## The four cases, for normalised embeddings -/

/-- Centre in the clique, no leaf in the clique. -/
theorem caseA (hN : 13 ≤ N) {H : Graph N} (hu : Universal 7 H) {f g : Fin 7 → Fin N}
    (hf : Emb K7 H f) (hg : Emb star7 H g) (h0 : f 0 = g 0)
    (hno : ∀ a t : Fin 7, t ≠ 0 → f a ≠ g t) : ∃ H' : Graph N, Universal 7 H' ∧ PlaceA H' := by
  obtain ⟨σ, s1, s2⟩ := glue hf.1 hg.1 1 6 (by decide) (by omega)
    (fun a t h1 _ => hno a t (fin7_ne_zero (by omega)))
  refine ⟨relabel H σ, relabel_universal σ hu, cliqueN_of hf σ s1, starN_of hg σ _ _ ?_ ?_⟩
  · intro u e; rw [s1 u 0 e, h0]
  · intro u hm
    have hb : 7 ≤ u.val ∧ u.val ≤ 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    exact ⟨⟨u.val - 6, by omega⟩, fin7_ne_zero (by show u.val - 6 ≠ 0; omega),
      s2 u _ (by show 1 ≤ u.val - 6; omega) (by show u.val - 6 < 1 + 6; omega)
        (by show u.val + 1 = 7 + (u.val - 6); omega)⟩

/-- Centre in the clique, one leaf in the clique. -/
theorem caseB (hN : 12 ≤ N) {H : Graph N} (hu : Universal 7 H) {f g : Fin 7 → Fin N}
    (hf : Emb K7 H f) (hg : Emb star7 H g) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∃ H' : Graph N, Universal 7 H' ∧ PlaceB H' := by
  obtain ⟨σ, s1, s2⟩ := glue hf.1 hg.1 2 5 (by decide) (by omega)
    (fun a t ht _ e => by
      have := leaf_unique hf hg (by decide) (fin7_ne_zero (by omega)) h1 e
      rw [← this] at ht; exact absurd ht (by decide))
  refine ⟨relabel H σ, relabel_universal σ hu, cliqueN_of hf σ s1, starN_of hg σ _ _ ?_ ?_⟩
  · intro u e; rw [s1 u 0 e, h0]
  · intro u hm
    by_cases e1 : u.val = 1
    · exact ⟨1, by decide, by rw [s1 u 1 e1, h1]⟩
    · have hb : 7 ≤ u.val ∧ u.val ≤ 11 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      exact ⟨⟨u.val - 5, by omega⟩, fin7_ne_zero (by show u.val - 5 ≠ 0; omega),
        s2 u _ (by show 2 ≤ u.val - 5; omega) (by show u.val - 5 < 2 + 5; omega)
          (by show u.val + 2 = 7 + (u.val - 5); omega)⟩

/-- Centre and all leaves outside the clique. -/
theorem caseC (hN : 14 ≤ N) {H : Graph N} (hu : Universal 7 H) {f g : Fin 7 → Fin N}
    (hf : Emb K7 H f) (hg : Emb star7 H g) (hno : ∀ a t : Fin 7, f a ≠ g t) :
    ∃ H' : Graph N, Universal 7 H' ∧ PlaceC H' := by
  obtain ⟨σ, s1, s2⟩ := glue hf.1 hg.1 0 7 (by decide) (by omega) (fun a t _ _ => hno a t)
  refine ⟨relabel H σ, relabel_universal σ hu, cliqueN_of hf σ s1, starN_of hg σ _ _ ?_ ?_⟩
  · intro u e
    exact s2 u 0 (Nat.le_refl 0) (by decide) (by show u.val + 0 = 7 + 0; omega)
  · intro u hm
    have hb : 8 ≤ u.val ∧ u.val ≤ 13 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    exact ⟨⟨u.val - 7, by omega⟩, fin7_ne_zero (by show u.val - 7 ≠ 0; omega),
      s2 u _ (Nat.zero_le _) (by show u.val - 7 < 0 + 7; omega)
        (by show u.val + 0 = 7 + (u.val - 7); omega)⟩

/-- Centre outside the clique, one leaf (the last, `g 6`) in the clique at `f 0`. -/
theorem caseD (hN : 13 ≤ N) {H : Graph N} (hu : Universal 7 H) {f g : Fin 7 → Fin N}
    (hf : Emb K7 H f) (hg : Emb star7 H g) (h6 : f 0 = g 6) (hno : ∀ a : Fin 7, f a ≠ g 0) :
    ∃ H' : Graph N, Universal 7 H' ∧ PlaceD H' := by
  obtain ⟨σ, s1, s2⟩ := glue hf.1 hg.1 0 6 (by decide) (by omega)
    (fun a t _ ht e => by
      by_cases t0 : t = 0
      · subst t0; exact hno a e
      · have := leaf_unique hf hg (by decide) t0 h6 e
        rw [← this] at ht; exact absurd ht (by decide))
  refine ⟨relabel H σ, relabel_universal σ hu, cliqueN_of hf σ s1, starN_of hg σ _ _ ?_ ?_⟩
  · intro u e
    exact s2 u 0 (Nat.le_refl 0) (by decide) (by show u.val + 0 = 7 + 0; omega)
  · intro u hm
    by_cases e0 : u.val = 0
    · exact ⟨6, by decide, by rw [s1 u 0 e0, h6]⟩
    · have hb : 8 ≤ u.val ∧ u.val ≤ 12 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      exact ⟨⟨u.val - 7, by omega⟩, fin7_ne_zero (by show u.val - 7 ≠ 0; omega),
        s2 u _ (Nat.zero_le _) (by show u.val - 7 < 0 + 6; omega)
          (by show u.val + 0 = 7 + (u.val - 7); omega)⟩

/-! ## The placement theorem -/

/-- **Placement theorem** (any host size `N ≥ 14`). A graph universal for connected 7-vertex
graphs can be relabelled so that K_7 sits on vertices 0..6 and the star K_{1,6} sits in one of
the four positions A, B, C, D. -/
theorem placement (hN : 14 ≤ N) {H : Graph N} (hu : Universal 7 H) :
    ∃ H' : Graph N, Universal 7 H' ∧ (PlaceA H' ∨ PlaceB H' ∨ PlaceC H' ∨ PlaceD H') := by
  obtain ⟨f, hf⟩ := hu K7 K7_conn
  obtain ⟨g, hg⟩ := hu star7 star7_conn
  have hf : Emb K7 H f := hf
  have hg : Emb star7 H g := hg
  by_cases hc : ∃ a, f a = g 0
  · -- the centre is the clique vertex `f a`; move it to index 0 of the clique
    obtain ⟨a, ha⟩ := hc
    have hf1 := hf.K7_perm (Perm.swap 0 a)
    have h0 : f (swapF 0 a 0) = g 0 := by rw [swapF_left]; exact ha
    by_cases hl : ∃ a' t, t ≠ 0 ∧ f (swapF 0 a a') = g t
    · -- a leaf `g t` is the clique vertex with (new) index a'; move a' to 1 and t to 1
      obtain ⟨a', t, ht, e⟩ := hl
      have a'0 : a' ≠ 0 := by
        intro q; rw [q, h0] at e; exact ht (hg.1 _ _ e).symm
      have hf2 := hf1.K7_perm (Perm.swap 1 a')
      have hg2 := hg.star_perm (Perm.swap 1 t)
        (swapF_of_ne (a := 1) (by decide) (Ne.symm ht))
      obtain ⟨H', hu', hp⟩ := caseB (by omega) hu hf2 hg2
        (by
          show f (swapF 0 a (swapF 1 a' 0)) = g (swapF 1 t 0)
          rw [swapF_of_ne (by decide) (Ne.symm a'0), swapF_of_ne (by decide) (Ne.symm ht)]
          exact h0)
        (by
          show f (swapF 0 a (swapF 1 a' 1)) = g (swapF 1 t 1)
          rw [swapF_left, swapF_left]; exact e)
      exact ⟨H', hu', .inr (.inl hp)⟩
    · obtain ⟨H', hu', hp⟩ := caseA (by omega) hu hf1 hg h0
        (fun a' t ht e => hl ⟨a', t, ht, e⟩)
      exact ⟨H', hu', .inl hp⟩
  · have hc' : ∀ a, f a ≠ g 0 := fun a e => hc ⟨a, e⟩
    by_cases hl : ∃ a t, t ≠ 0 ∧ f a = g t
    · -- a leaf `g t` is the clique vertex `f a`; move a to 0 and t to 6
      obtain ⟨a, t, ht, e⟩ := hl
      have hf1 := hf.K7_perm (Perm.swap 0 a)
      have hg1 := hg.star_perm (Perm.swap 6 t)
        (swapF_of_ne (a := 6) (by decide) (Ne.symm ht))
      obtain ⟨H', hu', hp⟩ := caseD (by omega) hu hf1 hg1
        (by
          show f (swapF 0 a 0) = g (swapF 6 t 6)
          rw [swapF_left, swapF_left]; exact e)
        (by
          intro a' q
          have q' : f (swapF 0 a a') = g (swapF 6 t 0) := q
          rw [swapF_of_ne (by decide) (Ne.symm ht)] at q'
          exact hc' _ q')
      exact ⟨H', hu', .inr (.inr (.inr hp))⟩
    · obtain ⟨H', hu', hp⟩ := caseC hN hu hf hg (by
        intro a t e
        by_cases t0 : t = 0
        · subst t0; exact hc' a e
        · exact hl ⟨a, t, t0, e⟩)
      exact ⟨H', hu', .inr (.inr (.inl hp))⟩

/-- Lower-bound reduction for any host size `M ≥ 14`: if no graph on exactly `M` vertices in
placement A, B, C or D is universal, then no graph on at most `M` vertices is universal. -/
theorem lower_of_cases {M : Nat} (hM : 14 ≤ M)
    (hA : ∀ H : Graph M, PlaceA H → ¬ Universal 7 H)
    (hB : ∀ H : Graph M, PlaceB H → ¬ Universal 7 H)
    (hC : ∀ H : Graph M, PlaceC H → ¬ Universal 7 H)
    (hD : ∀ H : Graph M, PlaceD H → ¬ Universal 7 H) :
    ∀ N, N ≤ M → ∀ H : Graph N, ¬ Universal 7 H := by
  intro N hN H hu
  obtain ⟨H', hu', h⟩ := placement hM (pad_universal (M := M) hN hu)
  rcases h with h | h | h | h
  · exact hA H' h hu'
  · exact hB H' h hu'
  · exact hC H' h hu'
  · exact hD H' h hu'

/-- `Claim7` from the four placements on 15 vertices (number-list form of the placements). -/
theorem claim7_of_casesN
    (hA : ∀ H : Graph 15, PlaceA H → ¬ Universal 7 H)
    (hB : ∀ H : Graph 15, PlaceB H → ¬ Universal 7 H)
    (hC : ∀ H : Graph 15, PlaceC H → ¬ Universal 7 H)
    (hD : ∀ H : Graph 15, PlaceD H → ¬ Universal 7 H) : Claim7 :=
  fun N hN => lower_of_cases (by decide) hA hB hC hD N (by omega)

/-! ## The same with `Fin` literals, for 15 and 16 vertices -/

/-- `c` is adjacent to every vertex of `L`, and the vertices of `L` are pairwise non-adjacent. -/
def StarAt (H : Graph N) (c : Fin N) (L : List (Fin N)) : Prop :=
  (∀ l ∈ L, H.adj c l = true) ∧ ∀ l ∈ L, ∀ l' ∈ L, H.adj l l' = false

theorem StarAt_of_StarN {H : Graph N} {c : Fin N} {L : List (Fin N)}
    (h : StarN H c.val (L.map Fin.val)) : StarAt H c L :=
  ⟨fun l hl => h.1 c l rfl (List.mem_map_of_mem hl),
   fun l hl l' hl' => h.2 l l' (List.mem_map_of_mem hl) (List.mem_map_of_mem hl')⟩

/-- K_7 on vertices 0..6 of a 15-vertex graph. -/
def K7At15 (H : Graph 15) : Prop := ∀ u v : Fin 15, u.val < 7 → v.val < 7 → u ≠ v → H.adj u v = true
def PlaceA15 (H : Graph 15) : Prop := K7At15 H ∧ StarAt H 0 [7, 8, 9, 10, 11, 12]
def PlaceB15 (H : Graph 15) : Prop := K7At15 H ∧ StarAt H 0 [1, 7, 8, 9, 10, 11]
def PlaceC15 (H : Graph 15) : Prop := K7At15 H ∧ StarAt H 7 [8, 9, 10, 11, 12, 13]
def PlaceD15 (H : Graph 15) : Prop := K7At15 H ∧ StarAt H 7 [0, 8, 9, 10, 11, 12]

/-- **Placement theorem for 15 vertices.** -/
theorem placement15 {H : Graph 15} (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ (PlaceA15 H' ∨ PlaceB15 H' ∨ PlaceC15 H' ∨ PlaceD15 H') := by
  obtain ⟨H', hu', h⟩ := placement (by decide) hu
  refine ⟨H', hu', ?_⟩
  rcases h with h | h | h | h
  · exact .inl ⟨h.1, StarAt_of_StarN h.2⟩
  · exact .inr (.inl ⟨h.1, StarAt_of_StarN h.2⟩)
  · exact .inr (.inr (.inl ⟨h.1, StarAt_of_StarN h.2⟩))
  · exact .inr (.inr (.inr ⟨h.1, StarAt_of_StarN h.2⟩))

/-- K_7 on vertices 0..6 of a 16-vertex graph. -/
def K7At16 (H : Graph 16) : Prop := ∀ u v : Fin 16, u.val < 7 → v.val < 7 → u ≠ v → H.adj u v = true
def PlaceA16 (H : Graph 16) : Prop := K7At16 H ∧ StarAt H 0 [7, 8, 9, 10, 11, 12]
def PlaceB16 (H : Graph 16) : Prop := K7At16 H ∧ StarAt H 0 [1, 7, 8, 9, 10, 11]
def PlaceC16 (H : Graph 16) : Prop := K7At16 H ∧ StarAt H 7 [8, 9, 10, 11, 12, 13]
def PlaceD16 (H : Graph 16) : Prop := K7At16 H ∧ StarAt H 7 [0, 8, 9, 10, 11, 12]

/-- **Placement theorem for 16 vertices.** -/
theorem placement16 {H : Graph 16} (hu : Universal 7 H) :
    ∃ H' : Graph 16, Universal 7 H' ∧ (PlaceA16 H' ∨ PlaceB16 H' ∨ PlaceC16 H' ∨ PlaceD16 H') := by
  obtain ⟨H', hu', h⟩ := placement (by decide) hu
  refine ⟨H', hu', ?_⟩
  rcases h with h | h | h | h
  · exact .inl ⟨h.1, StarAt_of_StarN h.2⟩
  · exact .inr (.inl ⟨h.1, StarAt_of_StarN h.2⟩)
  · exact .inr (.inr (.inl ⟨h.1, StarAt_of_StarN h.2⟩))
  · exact .inr (.inr (.inr ⟨h.1, StarAt_of_StarN h.2⟩))

/-! ## Reduction of the claim to the four placements on 15 vertices -/

/-- A universal graph on at most 15 vertices gives one on exactly 15. -/
theorem pad15 {N : Nat} (hN : N ≤ 15) {H : Graph N} (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' := ⟨pad 15 H, pad_universal hN hu⟩

/-- `Claim7` follows once each of the four placements is refuted on 15 vertices. -/
theorem claim7_of_cases
    (hA : ∀ H : Graph 15, PlaceA15 H → ¬ Universal 7 H)
    (hB : ∀ H : Graph 15, PlaceB15 H → ¬ Universal 7 H)
    (hC : ∀ H : Graph 15, PlaceC15 H → ¬ Universal 7 H)
    (hD : ∀ H : Graph 15, PlaceD15 H → ¬ Universal 7 H) : Claim7 := by
  intro N hN H hu
  obtain ⟨H1, hu1⟩ := pad15 (by omega) hu
  obtain ⟨H2, hu2, h⟩ := placement15 hu1
  rcases h with h | h | h | h
  · exact hA H2 h hu2
  · exact hB H2 h hu2
  · exact hC H2 h hu2
  · exact hD H2 h hu2

end A370003
