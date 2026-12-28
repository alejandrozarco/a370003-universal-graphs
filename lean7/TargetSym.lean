import Sem
/-!
# Target symmetry

For every target `T_t` and EVERY host `H`: if `T_t` is an induced subgraph of `H` then some embedding respects all
chain pairs of `T_t` (`exists_chain_emb`). Also: the 15 targets are connected (`tgt_conn`).

Paper proof of `exists_chain_emb`. Among the embeddings `f` of `T_t` in `H` (a non-empty set by hypothesis) take one
with `(f 0, …, f 6)` lexicographically least, e.g. minimising `key f = Σ_i (f i) * 15^(6-i)`. Let `(i, j, s)` be a
chain entry of `t` (`chainW`): `s` is an automorphism of `T_t` that fixes `0..i-1` pointwise and has `s i = j`
(`chainW_ok`, checked by `decide`). Then `f ∘ s` is an embedding which agrees with `f` on `0..i-1`, so by
minimality `f i ≤ (f ∘ s) i = f j`.

`tgt_conn`, `chainW_ok` (kernel `decide`) and `exists_chain_emb` are proved here; no `sorry`, no
`native_decide`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
namespace A370003

/-! ## Connectedness of the targets -/

/-- Every vertex v ≥ 1 has a neighbour u < v. -/
def treeOK (c : Nat) : Bool :=
  (List.range 7).all fun v => v == 0 || (List.range v).any fun u => eA c u v

theorem conn_of_tree {c : Nat} (h : treeOK c = true) : Connected (g7 c) := by
  simp only [treeOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true] at h
  have root : ∀ v (hv : v < 7), Reach (g7 c) ⟨0, by decide⟩ ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv
      rcases h v hv with h0 | ⟨u, hu, e⟩
      · subst h0; exact .refl _
      · exact .step (ih u hu (by omega)) e
  intro a b
  exact reach_trans (reach_symm (root a.val a.isLt)) (root b.val b.isLt)

theorem tcodes_tree : tcodes.all treeOK = true := by decide

/-- The 15 targets are connected. -/
theorem tgt_conn (t : Nat) (ht : t < 15) : Connected (tgt t) := by
  have hl : t < tcodes.length := by rw [tcodes_length]; exact ht
  have hm : tcode t ∈ tcodes := by
    unfold tcode
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  exact conn_of_tree (List.all_eq_true.mp tcodes_tree _ hm)

/-! ## The chain witnesses are automorphisms -/

/-- `s` (the list of images of 0..6) is a permutation of 0..6 preserving adjacency and non-adjacency in the graph
with code `c`, fixes `0..i-1` pointwise and maps `i` to `j`. All conditions are stated through `s.getD · 0` on
the positions 0..6 (so they can be used directly for the map `a ↦ s.getD a 0`). -/
def autOK (c i j : Nat) (s : List Nat) : Bool :=
  s.length == 7 && ((List.range 7).all fun a => decide (s.getD a 0 < 7)) && s.getD i 0 == j &&
  ((List.range i).all fun k => s.getD k 0 == k) &&
  ((List.range 7).all fun a => (List.range 7).all fun b => a == b || s.getD a 0 != s.getD b 0) &&
  ((List.range 7).all fun a => (List.range 7).all fun b => eA c (s.getD a 0) (s.getD b 0) == eA c a b)

/-- Every chain entry `(i, j, s)` of every target is witnessed by its automorphism `s`. -/
def chainWOK : Bool :=
  (List.range 15).all fun t => (chainW.getD t []).all fun x => autOK (tcode t) x.1 x.2.1 x.2.2

set_option maxRecDepth 100000 in
theorem chainW_ok : chainWOK = true := by decide

/-- What `autOK` says, as propositions. -/
theorem ts_autOK_spec {c i j : Nat} {s : List Nat} (h : autOK c i j s = true) :
    (∀ a, a < 7 → s.getD a 0 < 7) ∧ s.getD i 0 = j ∧ (∀ k, k < i → s.getD k 0 = k) ∧
    (∀ a, a < 7 → ∀ b, b < 7 → s.getD a 0 = s.getD b 0 → a = b) ∧
    (∀ a, a < 7 → ∀ b, b < 7 → eA c (s.getD a 0) (s.getD b 0) = eA c a b) := by
  simp only [autOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨_, hb⟩, hij⟩, hfix⟩, hinj⟩, hadj⟩ := h
  refine ⟨hb, hij, hfix, fun a ha b hb' e => ?_, hadj⟩
  rcases hinj a ha b hb' with h | h
  · exact h
  · exact absurd e h

/-- Every chain pair of a target `t < 15` comes with an entry `(i, j, s)` passing `autOK`. -/
theorem ts_chain_witness {t : Nat} (ht : t < 15) {i j : Nat} (h : (i, j) ∈ chainPairs t) :
    ∃ s : List Nat, autOK (tcode t) i j s = true := by
  simp only [chainPairs, List.mem_map] at h
  obtain ⟨⟨i', j', s⟩, hx, he⟩ := h
  have hok := chainW_ok
  unfold chainWOK at hok
  rw [List.all_eq_true] at hok
  have h1 := hok t (List.mem_range.mpr ht)
  rw [List.all_eq_true] at h1
  have h2 := h1 _ hx
  have e1 : i' = i := congrArg Prod.fst he
  have e2 : j' = j := congrArg Prod.snd he
  subst e1; subst e2
  exact ⟨s, h2⟩

/-! ## The lexicographically least embedding -/

/-- A predicate that holds somewhere has a witness minimising a natural-number key. -/
theorem ts_exists_min {α : Type} (P : α → Prop) (key : α → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → key a ≤ key b := by
  obtain ⟨a, ha⟩ := h
  have main : ∀ n a, P a → key a = n → ∃ a, P a ∧ ∀ b, P b → key a ≤ key b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha hk
      by_cases hex : ∃ b, P b ∧ key b < key a
      · obtain ⟨b, hb, hlt⟩ := hex
        exact ih (key b) (by omega) b hb rfl
      · exact ⟨a, ha, fun b hb => Nat.le_of_not_lt (fun hlt => hex ⟨b, hb, hlt⟩)⟩
  exact main _ a ha rfl

/-- The base-15 number with digits `f 0, …, f (n-1)` (`f 0` most significant). -/
def tsKeyN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tsKeyN f n * 15 + f n

theorem tsKeyN_congr {f g : Nat → Nat} (n : Nat) (h : ∀ k, k < n → g k = f k) :
    tsKeyN g n = tsKeyN f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tsKeyN]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

/-- Digit strings that agree before position `i < n`, with a smaller digit at `i`, give a smaller number. -/
theorem tsKeyN_lt {f g : Nat → Nat} (hg : ∀ k, g k < 15) {i : Nat}
    (hagree : ∀ k, k < i → g k = f k) (hlt : g i < f i) :
    ∀ n, i < n → tsKeyN g n < tsKeyN f n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hin
    simp only [tsKeyN]
    by_cases e : i = n
    · subst e
      rw [tsKeyN_congr i hagree]
      omega
    · have h1 := ih (by omega)
      have h2 := hg n
      omega

/-- A map `Fin 7 → Fin 15` as a digit function on `Nat` (0 beyond position 6). -/
def tsExt (f : Fin 7 → Fin 15) (k : Nat) : Nat := if h : k < 7 then (f ⟨k, h⟩).val else 0

theorem tsExt_lt (f : Fin 7 → Fin 15) (k : Nat) : tsExt f k < 15 := by
  unfold tsExt
  by_cases h : k < 7
  · rw [dite_eq_left h]; exact (f ⟨k, h⟩).isLt
  · rw [dite_eq_right h]; decide

theorem tsExt_fin (f : Fin 7 → Fin 15) (i : Fin 7) : tsExt f i.val = (f i).val := by
  unfold tsExt; rw [dite_eq_left i.isLt]

/-- The key minimised: `(f 0, …, f 6)` read as a base-15 number. -/
def tsKey (f : Fin 7 → Fin 15) : Nat := tsKeyN (tsExt f) 7

/-- If `g` agrees with `f` before position `i` and `g i < f i`, then `g` has the smaller key. -/
theorem tsKey_lt {f g : Fin 7 → Fin 15} (i : Fin 7)
    (hagree : ∀ k : Fin 7, k.val < i.val → g k = f k) (hlt : (g i).val < (f i).val) :
    tsKey g < tsKey f := by
  refine tsKeyN_lt (tsExt_lt g) (i := i.val) (fun k hk => ?_) ?_ 7 i.isLt
  · have hk7 : k < 7 := by have := i.isLt; omega
    have := hagree ⟨k, hk7⟩ hk
    unfold tsExt
    rw [dite_eq_left hk7, dite_eq_left hk7, this]
  · rw [tsExt_fin, tsExt_fin]; exact hlt

/-- The list `s` of images as a map on `Fin 7`. -/
def tsPerm (s : List Nat) (a : Fin 7) : Fin 7 := ⟨s.getD a.val 0 % 7, Nat.mod_lt _ (by decide)⟩

theorem tsPerm_val {s : List Nat} (hb : ∀ a, a < 7 → s.getD a 0 < 7) (a : Fin 7) :
    (tsPerm s a).val = s.getD a.val 0 := Nat.mod_eq_of_lt (hb a.val a.isLt)

/-- Composing an embedding of the graph with code `c` with an automorphism of that graph gives an embedding. -/
theorem ts_emb_comp {c i j : Nat} {s : List Nat} (hs : autOK c i j s = true) {H : Graph 15}
    {f : Fin 7 → Fin 15} (hf : Emb (g7 c) H f) : Emb (g7 c) H (fun a => f (tsPerm s a)) := by
  obtain ⟨hb, _, _, hinj, hadj⟩ := ts_autOK_spec hs
  refine ⟨fun a b e => ?_, fun a b => ?_⟩
  · have e1 : tsPerm s a = tsPerm s b := hf.1 _ _ e
    have e2 : s.getD a.val 0 = s.getD b.val 0 := by
      rw [← tsPerm_val hb a, ← tsPerm_val hb b, e1]
    exact Fin.ext (hinj a.val a.isLt b.val b.isLt e2)
  · show H.adj (f (tsPerm s a)) (f (tsPerm s b)) = (g7 c).adj a b
    rw [hf.2]
    show eA c (tsPerm s a).val (tsPerm s b).val = eA c a.val b.val
    rw [tsPerm_val hb a, tsPerm_val hb b]
    exact hadj a.val a.isLt b.val b.isLt

/-! ## The statement used by `Main.lean` -/

/-- **Target symmetry.** If target `t` is an induced subgraph of `H`, some embedding of it respects all chain
pairs of `t`: `f i ≤ f j` for every `(i, j) ∈ chainPairs t`. (`Emb` is from `Place.lean`; `InducedIn G H` is
`∃ f, Emb G H f` by definition.) The embedding is the one minimising `tsKey`, i.e. the lexicographically least. -/
theorem exists_chain_emb (t : Nat) (ht : t < 15) (H : Graph 15) (h : InducedIn (tgt t) H) :
    ∃ f : Fin 7 → Fin 15, Emb (tgt t) H f ∧ ChainOK t f := by
  obtain ⟨f, hf, hmin⟩ := ts_exists_min (fun f => Emb (tgt t) H f) tsKey h
  refine ⟨f, hf, fun i j hij => ?_⟩
  obtain ⟨s, hs⟩ := ts_chain_witness ht hij
  obtain ⟨hb, hsi, hfix, _, _⟩ := ts_autOK_spec hs
  apply Nat.le_of_not_lt
  intro hlt
  have hg : Emb (tgt t) H (fun a => f (tsPerm s a)) := ts_emb_comp hs hf
  have hle := hmin _ hg
  have hsi' : tsPerm s i = j := Fin.ext (by rw [tsPerm_val hb, hsi])
  have hkey : tsKey (fun a => f (tsPerm s a)) < tsKey f := by
    refine tsKey_lt i (fun k hk => ?_) ?_
    · have : tsPerm s k = k := Fin.ext (by rw [tsPerm_val hb, hfix k.val hk])
      show f (tsPerm s k) = f k
      rw [this]
    · show (f (tsPerm s i)).val < (f i).val
      rw [hsi']; exact hlt
  omega

end A370003
