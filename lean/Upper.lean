import Codes
import UpperData
/-!
# Upper bound: a 13-vertex graph is universal for connected 6-vertex graphs

Every graph `G` on `Fin 6` has a 15-bit code. For each of the 2^15 codes the kernel checks either
a cut (the code's graph is disconnected) or the tabulated embedding into `host`.
-/
namespace A370003

def hAdj (u v : Nat) : Bool :=
  if u < v then hostMask.testBit (u * 13 + v)
  else if v < u then hostMask.testBit (v * 13 + u) else false

theorem hAdj_symm (u v : Nat) : hAdj u v = hAdj v u := by
  unfold hAdj
  by_cases h1 : u < v
  · simp [h1, Nat.lt_asymm h1]
  · by_cases h2 : v < u
    · simp [h1, h2]
    · have : u = v := by omega
      subst this; rfl

theorem hAdj_self (u : Nat) : hAdj u u = false := by simp [hAdj]

/-- The 13-vertex witness. -/
def host : Graph 13 where
  adj u v := hAdj u.val v.val
  symm u v := hAdj_symm _ _
  loopless u := hAdj_self _

/-! ## Checks -/

def grow (c S : Nat) : Nat :=
  (List.range 6).foldl (fun acc v =>
    if (List.range 6).any (fun u => S.testBit u && eA c u v) then acc ||| (1 <<< v) else acc) S

/-- Component of vertex 0 (six rounds of growth suffice on six vertices). -/
def comp (c : Nat) : Nat := Nat.repeat (grow c) 6 1

/-- `S` contains 0, misses some vertex, and is closed under adjacency. -/
def cutOK (c S : Nat) : Bool :=
  S.testBit 0 && (List.range 6).any (fun v => !S.testBit v) &&
  (List.range 6).all fun u => (List.range 6).all fun v => !(S.testBit u && eA c u v) || S.testBit v

def fOf (e k : Nat) : Nat := (e >>> (4 * k)) % 16

/-- The packed map is into `Fin 13`, injective, and preserves adjacency and non-adjacency. -/
def embOK (c e : Nat) : Bool :=
  (List.range 6).all (fun k => fOf e k < 13) &&
  (List.range 6).all fun k => (List.range 6).all fun l =>
    k == l || (fOf e k != fOf e l && hAdj (fOf e k) (fOf e l) == eA c k l)

def check (c e : Nat) : Bool := cutOK c (comp c) || embOK c e

def checkFrom : Nat → List Nat → Bool
  | _, [] => true
  | c, e :: t => check c e && checkFrom (c + 1) t

theorem checkFrom_get {s : Nat} {t : List Nat} (h : checkFrom s t = true) :
    ∀ k, k < t.length → check (s + k) (t.getD k 0) = true := by
  induction t generalizing s with
  | nil => intro k hk; simp at hk
  | cons e t ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := ih h.2 k (by simp at hk; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem checkFrom_append (s : Nat) (a b : List Nat) :
    checkFrom s (a ++ b) = (checkFrom s a && checkFrom (s + a.length) b) := by
  induction a generalizing s with
  | nil => simp [checkFrom]
  | cons e t ih =>
    simp only [List.cons_append, checkFrom, ih, List.length_cons, Bool.and_assoc]
    rw [Nat.add_assoc, Nat.add_comm 1 t.length]

/-! The table is checked one 1024-entry chunk at a time: one kernel term per chunk. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok0 : checkFrom 0 embChunk0 = true := by decide +kernel
theorem len0 : embChunk0.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok1 : checkFrom 1024 embChunk1 = true := by decide +kernel
theorem len1 : embChunk1.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok2 : checkFrom 2048 embChunk2 = true := by decide +kernel
theorem len2 : embChunk2.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok3 : checkFrom 3072 embChunk3 = true := by decide +kernel
theorem len3 : embChunk3.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok4 : checkFrom 4096 embChunk4 = true := by decide +kernel
theorem len4 : embChunk4.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok5 : checkFrom 5120 embChunk5 = true := by decide +kernel
theorem len5 : embChunk5.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok6 : checkFrom 6144 embChunk6 = true := by decide +kernel
theorem len6 : embChunk6.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok7 : checkFrom 7168 embChunk7 = true := by decide +kernel
theorem len7 : embChunk7.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok8 : checkFrom 8192 embChunk8 = true := by decide +kernel
theorem len8 : embChunk8.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok9 : checkFrom 9216 embChunk9 = true := by decide +kernel
theorem len9 : embChunk9.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok10 : checkFrom 10240 embChunk10 = true := by decide +kernel
theorem len10 : embChunk10.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok11 : checkFrom 11264 embChunk11 = true := by decide +kernel
theorem len11 : embChunk11.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok12 : checkFrom 12288 embChunk12 = true := by decide +kernel
theorem len12 : embChunk12.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok13 : checkFrom 13312 embChunk13 = true := by decide +kernel
theorem len13 : embChunk13.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok14 : checkFrom 14336 embChunk14 = true := by decide +kernel
theorem len14 : embChunk14.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok15 : checkFrom 15360 embChunk15 = true := by decide +kernel
theorem len15 : embChunk15.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok16 : checkFrom 16384 embChunk16 = true := by decide +kernel
theorem len16 : embChunk16.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok17 : checkFrom 17408 embChunk17 = true := by decide +kernel
theorem len17 : embChunk17.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok18 : checkFrom 18432 embChunk18 = true := by decide +kernel
theorem len18 : embChunk18.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok19 : checkFrom 19456 embChunk19 = true := by decide +kernel
theorem len19 : embChunk19.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok20 : checkFrom 20480 embChunk20 = true := by decide +kernel
theorem len20 : embChunk20.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok21 : checkFrom 21504 embChunk21 = true := by decide +kernel
theorem len21 : embChunk21.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok22 : checkFrom 22528 embChunk22 = true := by decide +kernel
theorem len22 : embChunk22.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok23 : checkFrom 23552 embChunk23 = true := by decide +kernel
theorem len23 : embChunk23.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok24 : checkFrom 24576 embChunk24 = true := by decide +kernel
theorem len24 : embChunk24.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok25 : checkFrom 25600 embChunk25 = true := by decide +kernel
theorem len25 : embChunk25.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok26 : checkFrom 26624 embChunk26 = true := by decide +kernel
theorem len26 : embChunk26.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok27 : checkFrom 27648 embChunk27 = true := by decide +kernel
theorem len27 : embChunk27.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok28 : checkFrom 28672 embChunk28 = true := by decide +kernel
theorem len28 : embChunk28.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok29 : checkFrom 29696 embChunk29 = true := by decide +kernel
theorem len29 : embChunk29.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok30 : checkFrom 30720 embChunk30 = true := by decide +kernel
theorem len30 : embChunk30.length = 1024 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ok31 : checkFrom 31744 embChunk31 = true := by decide +kernel
theorem len31 : embChunk31.length = 1024 := by decide +kernel

theorem table_ok : checkFrom 0 embTable = true := by
  simp only [embTable, checkFrom_append, List.length_append, Nat.zero_add, Nat.reduceAdd, len0, len1, len2, len3, len4, len5, len6, len7, len8, len9, len10, len11, len12, len13, len14, len15, len16, len17, len18, len19, len20, len21, len22, len23, len24, len25, len26, len27, len28, len29, len30, len31, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, Bool.and_self, Bool.true_and]

theorem table_len : embTable.length = 32768 := by
  simp only [embTable, List.length_append, len0, len1, len2, len3, len4, len5, len6, len7, len8, len9, len10, len11, len12, len13, len14, len15, len16, len17, len18, len19, len20, len21, len22, len23, len24, len25, len26, len27, len28, len29, len30, len31]

/-! ## Soundness of the two certificates -/

/-- `G` has code `c`. -/
def HasCode (G : Graph 6) (c : Nat) : Prop := ∀ i j : Fin 6, G.adj i j = eA c i.val j.val

theorem cut_sound {G : Graph 6} {c S : Nat} (hc : HasCode G c) (h : cutOK c S = true) :
    ¬ Connected G := by
  unfold cutOK at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h0, v, hv, hvS⟩, hcl⟩ := h
  intro hconn
  have reach : ∀ a b, Reach G a b → a.val = 0 → S.testBit b.val = true := by
    intro a b r
    induction r with
    | refl => intro ha; rw [ha]; exact h0
    | @step x y _ e ih =>
      intro ha
      have hx := ih ha
      have hxy := hcl x.val x.isLt y.val y.isLt
      rw [hx, ← hc x y, e] at hxy
      simpa using hxy
  have := reach ⟨0, by decide⟩ ⟨v, hv⟩ (hconn _ _) rfl
  simp_all

theorem emb_sound {G : Graph 6} {c e : Nat} (hc : HasCode G c) (h : embOK c e = true) :
    InducedIn G host := by
  simp only [embOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hb, hk⟩ := h
  refine ⟨fun k => ⟨fOf e k.val, hb k.val k.isLt⟩, ?_, ?_⟩
  · intro i j hij
    rcases hk i.val i.isLt j.val j.isLt with g | g
    · exact Fin.ext g
    · exact absurd (congrArg Fin.val hij) g.1
  · intro i j
    show hAdj _ _ = _
    rcases hk i.val i.isLt j.val j.isLt with g | g
    · have : i = j := Fin.ext g
      subst this
      rw [hAdj_self, G.loopless]
    · rw [hc]; exact g.2

/-! ## Every graph on `Fin 6` has a code below 2^15 -/

def P : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

theorem P_pos : ∀ i j : Fin 6, i.val < j.val → P[pos i.val j.val]? = some (i, j) := by decide

def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => 2 * ofBits l + (if b then 1 else 0)

theorem testBit_ofBits (l : List Bool) (k : Nat) : (ofBits l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [ofBits]
  | cons b l ih =>
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [ofBits] <;> omega
    | succ k =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih k]
      congr 1
      simp only [ofBits]
      split <;> omega

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    split <;> omega

def bitsOf (G : Graph 6) : List Bool := P.map fun p => G.adj p.1 p.2

theorem code_of (G : Graph 6) : HasCode G (ofBits (bitsOf G)) := by
  have key : ∀ i j : Fin 6, i.val < j.val → G.adj i j = (ofBits (bitsOf G)).testBit (pos i j) := by
    intro i j h
    rw [testBit_ofBits, bitsOf, List.getD_eq_getElem?_getD, List.getElem?_map, P_pos i j h]
    rfl
  intro i j
  unfold eA
  by_cases h1 : i.val < j.val
  · simp only [h1, ite_true]; exact key i j h1
  · by_cases h2 : j.val < i.val
    · simp only [h1, h2, ite_true, ite_false]; rw [G.symm]; exact key j i h2
    · have : i = j := Fin.ext (by omega)
      subst this
      simp [G.loopless]

/-! ## Upper bound -/

theorem upper : Universal 6 host := by
  intro G hG
  have hc := code_of G
  have lt : ofBits (bitsOf G) < embTable.length := by
    have := ofBits_lt (bitsOf G)
    simp only [bitsOf, List.length_map] at this
    rw [table_len]; exact this
  have := checkFrom_get table_ok _ lt
  simp only [Nat.zero_add, check, Bool.or_eq_true] at this
  rcases this with h | h
  · exact absurd hG (cut_sound hc h)
  · exact emb_sound hc h

end A370003
