import Layout
import Faith
import HostSym
import TargetSym
import KA
import KB
import KC
import KD
/-!
# a(7) ≥ 16 without compiled evaluation

The argument of `Main.lean`, with the four refutations replaced by the ones the kernel checked itself. One difference:
the step that picks a smallest host (`exists_lex`) is applied in all four cases; A and C do not need it, but it is valid there.
`Unsat.lean` and `Main.lean` (which use `native_decide`) are not imported.
-/
open Std.Sat

namespace A370003.K

theorem cnf_unsat_kernel : ∀ X : Case, (cnf X).Unsat
  | .A => cnfA_unsat_kernel
  | .B => cnfB_unsat_kernel
  | .C => cnfC_unsat_kernel
  | .D => cnfD_unsat_kernel

theorem exists_embeddings {H : Graph 15} (hu : Universal 7 H) :
    ∃ F : Nat → Fin 7 → Fin 15, ∀ t, t < 15 → Emb (tgt t) H (F t) ∧ ChainOK t (F t) := by
  have h : ∀ t, ∃ f : Fin 7 → Fin 15, t < 15 → Emb (tgt t) H f ∧ ChainOK t f := by
    intro t
    by_cases ht : t < 15
    · obtain ⟨f, hf⟩ := exists_chain_emb t ht H (hu (tgt t) (tgt_conn t ht))
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  exact ⟨fun t => Classical.choose (h t), fun t ht => Classical.choose_spec (h t) ht⟩

theorem refute (X : Case) {H : Graph 15} (hu : Universal 7 H) (hU : Units X H)
    (hL : X.sym = true → ColLex X H ∧ RowLex X H) : False := by
  obtain ⟨F, hF⟩ := exists_embeddings hu
  have hs : (cnf X).eval (asg H F) = true :=
    faith X H F hU (fun t ht => (hF t ht).1) (fun _ t ht => (hF t ht).2) hL
  rw [cnf_unsat_kernel X (asg H F)] at hs
  exact Bool.false_ne_true hs

theorem no_host (X : Case) {H : Graph 15} (hu : Universal 7 H) (hU : Units X H) : False := by
  obtain ⟨H', hu', hU', hc, hr⟩ := exists_lex X hu hU
  exact refute X hu' hU' (fun _ => ⟨hc, hr⟩)

/-- **a(7) ≥ 16**, with the standard axioms only. -/
theorem a7_ge_16_kernel : Claim7 :=
  claim7_of_casesN
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_A hp hu; exact no_host .A hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_B hp hu; exact no_host .B hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_C hp hu; exact no_host .C hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_D hp hu; exact no_host .D hu' hU')

end A370003.K
#print axioms A370003.K.a7_ge_16_kernel
#check A370003.K.a7_ge_16_kernel
