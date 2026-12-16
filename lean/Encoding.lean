import Relabel
import RepsData
import Std.Sat.CNF
/-!
# The CNF and its faithfulness

`theCNF` says: a graph on 12 vertices with K_6 on 0..5 contains each of the 111 graphs in `reps`
as an induced subgraph. If some graph on at most 12 vertices were universal for connected
6-vertex graphs, `theCNF` would be satisfiable (`lower_of_unsat`).

Variables (0-based, as in `Std.Sat.CNF`; DIMACS adds 1):
* `eVar u v = 12*min + max` for the edge uv;
* `mVar t i u = 144 + (6t+i)*12 + u` for "vertex i of reps[t] maps to u".
-/
open Std.Sat

namespace A370003

def eVar (u v : Nat) : Nat := if u < v then u * 12 + v else v * 12 + u
def mVar (t i u : Nat) : Nat := 144 + (t * 6 + i) * 12 + u

def aloCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 6).map fun i => (List.range 12).map fun u => (mVar t i u, true)

def amoCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 6).flatMap fun i => (List.range 12).flatMap fun u => (List.range 12).filterMap fun w =>
    if u < w then some [(mVar t i u, false), (mVar t i w, false)] else none

def injCl (t : Nat) : List (CNF.Clause Nat) :=
  (List.range 12).flatMap fun u => (List.range 6).flatMap fun i => (List.range 6).filterMap fun j =>
    if i < j then some [(mVar t i u, false), (mVar t j u, false)] else none

def indCl (t c : Nat) : List (CNF.Clause Nat) :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
    (List.range 12).flatMap fun u => (List.range 12).filterMap fun v =>
      if i < j ∧ u ≠ v then some [(mVar t i u, false), (mVar t j v, false), (eVar u v, eA c i j)]
      else none

def targetCl (t c : Nat) : List (CNF.Clause Nat) := aloCl t ++ amoCl t ++ injCl t ++ indCl t c

def anchorCl : List (CNF.Clause Nat) :=
  (List.range 6).flatMap fun u => (List.range 6).filterMap fun v =>
    if u < v then some [(eVar u v, true)] else none

def allTargets : Nat → List Nat → List (CNF.Clause Nat)
  | _, [] => []
  | t, c :: cs => targetCl t c ++ allTargets (t + 1) cs

def theCNF : CNF Nat := ⟨(anchorCl ++ allTargets 0 reps).toArray⟩

/-! ## The satisfying assignment built from a universal graph -/

section
variable (H : Graph 12) (F : Nat → Fin 6 → Fin 12)

def asg (x : Nat) : Bool :=
  if x < 144 then
    if h : x / 12 < 12 ∧ x % 12 < 12 then H.adj ⟨x / 12, h.1⟩ ⟨x % 12, h.2⟩ else false
  else
    if h : (x - 144) / 12 % 6 < 6 then
      (F ((x - 144) / 12 / 6) ⟨(x - 144) / 12 % 6, h⟩).val == (x - 144) % 12
    else false

theorem asg_e (u v : Fin 12) : asg H F (eVar u v) = H.adj u v := by
  have hu := u.isLt; have hv := v.isLt
  by_cases h : u.val < v.val
  · have e : eVar u v = u.val * 12 + v.val := by simp [eVar, h]
    have h1 : (u.val * 12 + v.val) / 12 = u.val := by omega
    have h2 : (u.val * 12 + v.val) % 12 = v.val := by omega
    rw [e, asg, if_pos (by omega), dif_pos (by omega)]
    congr 1 <;> apply Fin.ext <;> simp [h1, h2]
  · have e : eVar u v = v.val * 12 + u.val := by simp [eVar, h]
    have h1 : (v.val * 12 + u.val) / 12 = v.val := by omega
    have h2 : (v.val * 12 + u.val) % 12 = u.val := by omega
    rw [e, asg, if_pos (by omega), dif_pos (by omega), H.symm]
    congr 1 <;> apply Fin.ext <;> simp [h1, h2]

theorem asg_m (t : Nat) (i : Fin 6) (u : Nat) (hu : u < 12) :
    asg H F (mVar t i.val u) = ((F t i).val == u) := by
  have hi := i.isLt
  have h0 : ¬ mVar t i.val u < 144 := by unfold mVar; omega
  have h1 : (mVar t i.val u - 144) / 12 / 6 = t := by unfold mVar; omega
  have h2 : (mVar t i.val u - 144) / 12 % 6 = i.val := by unfold mVar; omega
  have h3 : (mVar t i.val u - 144) % 12 = u := by unfold mVar; omega
  rw [asg, if_neg h0, dif_pos (by omega)]
  have : (⟨(mVar t i.val u - 144) / 12 % 6, by omega⟩ : Fin 6) = i := Fin.ext h2
  rw [this, h1, h3]
end

/-- `F t` is an induced embedding of the graph with code `c` into `H`. -/
def Good (H : Graph 12) (F : Nat → Fin 6 → Fin 12) (t c : Nat) : Prop :=
  (∀ i j, F t i = F t j → i = j) ∧ ∀ i j, H.adj (F t i) (F t j) = eA c i.val j.val

theorem target_sat {H : Graph 12} {F : Nat → Fin 6 → Fin 12} {t c : Nat} (g : Good H F t c) :
    ∀ cl ∈ targetCl t c, CNF.Clause.eval (asg H F) cl = true := by
  intro cl hm
  simp only [targetCl, List.mem_append] at hm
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
        rw [x1, x2] at this
        simp [this]
      · simp [e2]
    · simp [e1]

theorem all_sat {H : Graph 12} {F : Nat → Fin 6 → Fin 12} :
    ∀ (cs : List Nat) (s : Nat), (∀ k, k < cs.length → Good H F (s + k) (cs.getD k 0)) →
      ∀ cl ∈ allTargets s cs, CNF.Clause.eval (asg H F) cl = true := by
  intro cs
  induction cs with
  | nil => intro s _ cl hm; simp [allTargets] at hm
  | cons c cs ih =>
    intro s g cl hm
    simp only [allTargets, List.mem_append] at hm
    rcases hm with hm | hm
    · exact target_sat (by simpa using g 0 (by simp)) cl hm
    · apply ih (s + 1) _ cl hm
      intro k hk
      have := g (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem reps_tree : reps.all treeOK = true := by decide

theorem sat_of_universal {H : Graph 12} (hu : Universal 6 H)
    (ha : ∀ u v : Fin 12, u.val < 6 → v.val < 6 → u ≠ v → H.adj u v = true) :
    ∃ a, theCNF.eval a = true := by
  have tree : ∀ t, t < reps.length → treeOK (reps.getD t 0) = true := by
    intro t ht
    have := List.all_eq_true.mp reps_tree (reps.getD t 0)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
          exact List.getElem_mem ht)
    exact this
  let F : Nat → Fin 6 → Fin 12 := fun t =>
    if h : t < reps.length then Classical.choose (hu _ (conn_of_tree (tree t h))) else fun _ => 0
  have good : ∀ k, k < reps.length → Good H F (0 + k) (reps.getD k 0) := by
    intro k hk
    have spec := Classical.choose_spec (hu _ (conn_of_tree (tree k hk)))
    simp only [Nat.zero_add, Good, F, dif_pos hk]
    exact ⟨spec.1, spec.2⟩
  refine ⟨asg H F, ?_⟩
  simp only [CNF.eval, theCNF, List.all_toArray, List.all_eq_true, List.mem_append]
  intro cl hm
  rcases hm with hm | hm
  · simp only [anchorCl, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨u, hu6, v, hv6, huv, rfl⟩ := hm
    have := asg_e H F ⟨u, by omega⟩ ⟨v, by omega⟩
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    simp only at this
    rw [this, ha ⟨u, by omega⟩ ⟨v, by omega⟩ hu6 hv6 (by simp; omega)]
    rfl
  · exact all_sat reps 0 good cl hm

/-- If `theCNF` is unsatisfiable, no graph with at most 12 vertices is universal. -/
theorem lower_of_unsat (h : theCNF.Unsat) : ∀ N, N < 13 → ∀ H : Graph N, ¬ Universal 6 H := by
  intro N hN H hu
  obtain ⟨H', hu', ha⟩ := anchor (pad_universal (by omega) hu)
  obtain ⟨a, hsat⟩ := sat_of_universal hu' ha
  rw [h a] at hsat
  exact Bool.false_ne_true hsat

end A370003
