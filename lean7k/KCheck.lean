import Enc
/-!
# A RUP checker that the Lean kernel can run itself

Clauses are bit masks: literal `2*v` is "variable v is true", `2*v+1` is "variable v is false".
`g k` is the mask of clause number `k` (used input clauses first, then the derived clauses in order).
A step packs its hints into one number, 32 bits per hint: distance * 4096 + forced literal; the clause meant is
number `j - distance`, where `j + 1` is the number of the clause being derived. So a hint can only name an earlier clause.
Nothing about `g` or the packed hints is trusted: the theorems hold for every `g` and every list of steps.
-/
open Std.Sat

namespace A370003.K

/-- Literal `l` is true under `a`. -/
def LitT (a : Nat → Bool) (l : Nat) : Prop := a (l / 2) = (l % 2 == 0)

/-- Some literal of the mask `m` is true. -/
def Holds (a : Nat → Bool) (m : Nat) : Prop := ∃ l, m.testBit l = true ∧ LitT a l

/-- All literals of the mask `m` are false. -/
def AllF (a : Nat → Bool) (m : Nat) : Prop := ∀ l, m.testBit l = true → ¬ LitT a l

/-- Strict application: the kernel evaluates `n` before it enters `f`. -/
@[reducible] def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- `n + 1` hints packed in `x`; `F` = literals known to be false. The last hint must be falsified. -/
noncomputable def rup (g : Nat → Nat) (j n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun x F => force (g (Nat.sub j (Nat.shiftRight x 12))) fun m => Nat.beq (Nat.land m F) m)
    (fun _ ih x F =>
      force (Nat.land x 4095) fun l =>
      force (g (Nat.sub j (Nat.land (Nat.shiftRight x 12) 1048575))) fun m =>
      Bool.rec (motive := fun _ => Bool) false
        (force (Nat.lor F (Nat.shiftLeft 1 (Nat.xor l 1))) fun F' =>
          force (Nat.shiftRight x 32) fun x' => ih x' F')
        (Nat.beq (Nat.land m (Nat.lor F (Nat.shiftLeft 1 l))) m))
    n

/-- Derive clauses `j+1`, `j+2`, …; each step is a pair (number of hints - 1, packed hints).
The result is the number of the last derived clause, or 0 if a step fails. -/
noncomputable def run (g : Nat → Nat) (s : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun j => j)
    (fun p _ ih j => Bool.rec (motive := fun _ => Nat) 0 (force (Nat.succ j) ih)
      (force (g (Nat.succ j)) fun F => rup g j p.1 p.2 F)) s

/-- Mask of a clause. -/
noncomputable def mask : CNF.Clause Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun p _ ih =>
    Nat.lor (Nat.shiftLeft 1 (Bool.rec (motive := fun _ => Nat) (2 * p.1 + 1) (2 * p.1) p.2)) ih

/-- Walk through a list of clauses; `gaps` says how many to skip before each one that is used.
The used clauses must be `g k`, `g (k+1)`, … The result is the next number, or 0 on failure. -/
noncomputable def inp (g : Nat → Nat) (gaps : List Nat) : List (CNF.Clause Nat) → Nat → Nat :=
  List.rec (motive := fun _ => List (CNF.Clause Nat) → Nat → Nat) (fun _ k => k)
    (fun n _ ih l k => List.rec (motive := fun _ => Nat) 0
      (fun c r _ => Bool.rec (motive := fun _ => Nat) 0 (force (Nat.succ k) fun k' => ih r k')
        (Nat.beq (mask c) (g k))) (l.drop n)) gaps

/-! ## Soundness -/

theorem litT_xor {a : Nat → Bool} {l : Nat} (h : LitT a l) : ¬ LitT a (l ^^^ 1) := by
  unfold LitT at *
  have h1 : (l ^^^ 1) / 2 = l / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (l ^^^ 1) % 2 = (l + 1) % 2 := by
    have := Nat.xor_mod_two_pow (a := l) (b := 1) (n := 1)
    rw [Nat.pow_one] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · have : (l + 1) % 2 = 1 := by omega
      rw [e, this]; rfl
    · have : (l + 1) % 2 = 0 := by omega
      rw [e, this]; rfl
  rw [h1, h2, h]
  rcases Nat.mod_two_eq_zero_or_one l with e | e
  · have : (l + 1) % 2 = 1 := by omega
    simp [e, this]
  · have : (l + 1) % 2 = 0 := by omega
    simp [e, this]

theorem sub_bit {m F l : Nat} (h : m &&& F = m) (hl : m.testBit l = true) : F.testBit l = true := by
  have := congrArg (fun z => z.testBit l) h
  simp only [Nat.testBit_and, hl, Bool.true_and] at this
  exact this

theorem or_bit {F l k : Nat} (hk : (F ||| 1 <<< l).testBit k = true) : F.testBit k = true ∨ k = l := by
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact .inl hk
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hk
    exact .inr (of_decide_eq_true hk).symm

theorem conflict {a : Nat → Bool} {m F : Nat} (hm : Holds a m) (h : m &&& F = m) (hF : AllF a F) : False := by
  obtain ⟨l, hl, ht⟩ := hm
  exact hF l (sub_bit h hl) ht

theorem forced {a : Nat → Bool} {m F l : Nat} (hm : Holds a m) (h : m &&& (F ||| 1 <<< l) = m)
    (hF : AllF a F) : AllF a (F ||| 1 <<< (l ^^^ 1)) := by
  have hl : LitT a l := by
    obtain ⟨k, hk, ht⟩ := hm
    rcases or_bit (sub_bit h hk) with h' | h'
    · exact absurd ht (hF k h')
    · exact h' ▸ ht
  intro k hk
  rcases or_bit hk with h' | h'
  · exact hF k h'
  · exact h' ▸ litT_xor hl

theorem rup_sound (g : Nat → Nat) (a : Nat → Bool) (j : Nat) (hg : ∀ k, k ≤ j → Holds a (g k)) (n : Nat) :
    ∀ x F, rup g j n x F = true → AllF a F → False := by
  induction n with
  | zero =>
    intro x F h hF
    simp only [rup, force_eq] at h
    exact conflict (hg _ (Nat.sub_le _ _)) (Nat.eq_of_beq_eq_true h) hF
  | succ n ih =>
    intro x F h hF
    have e : rup g j (n + 1) x F =
      (match Nat.beq (Nat.land (g (Nat.sub j (Nat.land (Nat.shiftRight x 12) 1048575)))
          (Nat.lor F (Nat.shiftLeft 1 (Nat.land x 4095)))) (g (Nat.sub j (Nat.land (Nat.shiftRight x 12) 1048575))) with
        | true => rup g j n (Nat.shiftRight x 32) (Nat.lor F (Nat.shiftLeft 1 (Nat.xor (Nat.land x 4095) 1)))
        | false => false) := by
      simp only [rup, force_eq]
      split <;> rename_i h' <;> rw [h']
    rw [e] at h
    split at h
    · rename_i hb
      exact ih _ _ h (forced (hg _ (Nat.sub_le _ _)) (Nat.eq_of_beq_eq_true hb) hF)
    · exact absurd h (by decide)

theorem holds_of_not_allF {a : Nat → Bool} {m : Nat} (h : AllF a m → False) : Holds a m :=
  Classical.byContradiction fun hn => h fun l hl ht => hn ⟨l, hl, ht⟩

theorem run_sound (g : Nat → Nat) (a : Nat → Bool) (s : List (Nat × Nat)) :
    ∀ j j', run g s j = j' → (∀ k, k ≤ j → Holds a (g k)) → ∀ k, k ≤ j' → Holds a (g k) := by
  induction s with
  | nil => intro j j' h hj; exact h ▸ hj
  | cons p s ih =>
    intro j j' h hj
    have e : run g (p :: s) j = (match rup g j p.1 p.2 (g (j + 1)) with | true => run g s (j + 1) | false => 0) := by
      simp only [run, force_eq]
      split <;> rename_i h' <;> rw [show g (Nat.succ j) = g (j + 1) from rfl, h']
    rw [e] at h
    split at h
    · rename_i hr
      refine ih _ _ h fun k hk => ?_
      rcases Nat.lt_or_ge j k with hlt | hge
      · have : k = j + 1 := by omega
        subst this
        exact holds_of_not_allF fun hF => rup_sound g a j hj _ _ _ hr hF
      · exact hj k hge
    · subst h
      intro k hk
      exact hj k (by omega)

theorem holds_mask {a : Nat → Bool} {c : CNF.Clause Nat} (h : CNF.Clause.eval a c = true) : Holds a (mask c) := by
  induction c with
  | nil => simp [CNF.Clause.eval] at h
  | cons p c ih =>
    obtain ⟨v, b⟩ := p
    simp only [CNF.Clause.eval, List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · refine ⟨cond b (2 * v) (2 * v + 1), ?_, ?_⟩
      · show (Nat.lor (Nat.shiftLeft 1 _) _).testBit _ = true
        rw [show ∀ x y : Nat, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true]
        left
        rw [show ∀ x y : Nat, Nat.shiftLeft x y = x <<< y from fun _ _ => rfl, Nat.one_shiftLeft]
        cases b <;> exact Nat.testBit_two_pow_self
      · unfold LitT
        cases b
        · have h1 : (2 * v + 1) / 2 = v := by omega
          have h2 : (2 * v + 1) % 2 = 1 := by omega
          simp [h1, h2, h]
        · have h1 : (2 * v) / 2 = v := by omega
          have h2 : (2 * v) % 2 = 0 := by omega
          simp [h1, h]
    · obtain ⟨l, hl, ht⟩ := ih (by simpa [CNF.Clause.eval] using h)
      refine ⟨l, ?_, ht⟩
      show (Nat.lor (Nat.shiftLeft 1 _) (mask c)).testBit l = true
      rw [show ∀ x y : Nat, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, hl, Bool.or_true]

theorem inp_sound (g : Nat → Nat) (a : Nat → Bool) (gaps : List Nat) :
    ∀ l k k', inp g gaps l k = k' → (∀ c ∈ l, CNF.Clause.eval a c = true) →
      (∀ i, i < k → Holds a (g i)) → ∀ i, i < k' → Holds a (g i) := by
  induction gaps with
  | nil => intro l k k' h _ hk; exact h ▸ hk
  | cons n gaps ih =>
    intro l k k' h hl hk
    cases hd : l.drop n with
    | nil =>
      have e : inp g (n :: gaps) l k = 0 := by simp only [inp, hd]
      rw [e] at h; subst h; intro i hi; omega
    | cons c r =>
      have hm : ∀ d ∈ c :: r, d ∈ l := fun d hdm => List.mem_of_mem_drop (hd ▸ hdm)
      have e : inp g (n :: gaps) l k = (match Nat.beq (mask c) (g k) with | true => inp g gaps r (k + 1) | false => 0) := by
        simp only [inp, hd]
        split <;> rename_i h' <;> rw [h']
      rw [e] at h
      split at h
      · rename_i hb
        refine ih _ _ _ h (fun d hdm => hl d (hm d (List.mem_cons_of_mem _ hdm))) fun i hi => ?_
        rcases Nat.lt_or_ge i k with h' | h'
        · exact hk i h'
        · have : i = k := by omega
          subst this
          exact Nat.eq_of_beq_eq_true hb ▸ holds_mask (hl c (hm c List.mem_cons_self))
      · subst h; intro i hi; omega

/-- All clauses up to number `j` hold under `a`. -/
def Up (g : Nat → Nat) (a : Nat → Bool) (j : Nat) : Prop := ∀ k, k ≤ j → Holds a (g k)

/-- All clauses before number `k` hold under `a`. -/
def Below (g : Nat → Nat) (a : Nat → Bool) (k : Nat) : Prop := ∀ i, i < k → Holds a (g i)

theorem below_zero (g : Nat → Nat) (a : Nat → Bool) : Below g a 0 := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The formula in 18 parts: clique and star, the 15 targets, the column and the row conditions. -/
def seg (X : Case) (i : Nat) : List (CNF.Clause Nat) :=
  match i with
  | 0 => anchorCl ++ starCl X
  | i + 1 => if i < 15 then targetCl X.sym i else if X.sym then (if i = 15 then colLexCl X else rowLexCl X) else []

theorem seg_sub (X : Case) (i : Nat) : ∀ c ∈ seg X i, c ∈ cnfList X := by
  intro c hc
  unfold cnfList
  cases i with
  | zero => exact List.mem_append_left _ (List.mem_append_left _ hc)
  | succ i =>
    simp only [seg] at hc
    split at hc
    · rename_i h
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 h, hc⟩))
    · split at hc
      · rename_i h
        refine List.mem_append_right _ ?_
        rw [ite_eq_left h]
        split at hc
        · exact List.mem_append_left _ hc
        · exact List.mem_append_right _ hc
      · exact absurd hc List.not_mem_nil

/-- The used input clauses of part `i`. -/
theorem below_inp {g : Nat → Nat} {X : Case} {gaps : List Nat} {i k k' : Nat}
    (h : inp g gaps (seg X i) k = k') (a : Nat → Bool) (ha : (cnf X).eval a = true)
    (hk : Below g a k) : Below g a k' := by
  simp only [CNF.eval, cnf, List.all_toArray, List.all_eq_true] at ha
  exact inp_sound g a gaps _ _ _ h (fun c hc => ha c (seg_sub X i c hc)) hk

theorem up_of_below {g : Nat → Nat} {a : Nat → Bool} {m : Nat} (h : Below g a (m + 1)) : Up g a m :=
  fun k hk => h k (Nat.lt_succ_of_le hk)

theorem up_run {g : Nat → Nat} {s : List (Nat × Nat)} {j j' : Nat} (h : run g s j = j')
    (a : Nat → Bool) (ha : Up g a j) : Up g a j' := run_sound g a s j j' h ha

theorem up_end {g : Nat → Nat} {j : Nat} (h : g j = 0) (a : Nat → Bool) (ha : Up g a j) : False := by
  obtain ⟨l, hl, _⟩ := ha j (Nat.le_refl j)
  rw [h, Nat.zero_testBit] at hl
  exact Bool.false_ne_true hl

theorem unsat_of {X : Case} (h : ∀ a, (cnf X).eval a = true → False) : (cnf X).Unsat := by
  intro a
  cases e : (cnf X).eval a with
  | false => rfl
  | true => exact (h a e).elim

end A370003.K
