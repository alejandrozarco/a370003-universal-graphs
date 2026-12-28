import Layout
import Unsat
import Faith
import HostSym
import TargetSym
/-!
# a(7) ≥ 16 for OEIS A370003

`a7_ge_16 : Claim7`, i.e. no graph with fewer than 16 vertices contains every connected 7-vertex graph as an
induced subgraph. Chain of the proof:

1. `claim7_of_casesN` (`Place.lean`): it is enough to refute the four placements `PlaceA … PlaceD` on 15 vertices.
2. `units_A … units_D` (`Layout.lean`): relabel to the layout of the encoding, giving `Units X H`.
3. `exists_lex` (`HostSym.lean`, B and D only): choose the host lexicographically normalised.
4. `tgt_conn`, `exists_chain_emb` (`TargetSym.lean`): universality gives chain-respecting embeddings of the 15 targets.
5. `faith` (`Faith.lean`): the assignment `asg H F` satisfies `cnf X`.
6. `cnf_unsat` (`Unsat.lean`): `cnf X` is unsatisfiable (LRAT, Std's verified checker).

Nothing in the development uses `sorry`; the only axioms beyond `propext`, `Classical.choice`, `Quot.sound` are the
four `native_decide` checks of `Unsat.lean` (see `README.md`, `Axioms.lean`, `Audit.lean`).
-/
open Std.Sat

namespace A370003

/-- A universal host contains every target by an embedding that respects the chain pairs. -/
theorem exists_embeddings {H : Graph 15} (hu : Universal 7 H) :
    ∃ F : Nat → Fin 7 → Fin 15, ∀ t, t < 15 → Emb (tgt t) H (F t) ∧ ChainOK t (F t) := by
  have h : ∀ t, ∃ f : Fin 7 → Fin 15, t < 15 → Emb (tgt t) H f ∧ ChainOK t f := by
    intro t
    by_cases ht : t < 15
    · obtain ⟨f, hf⟩ := exists_chain_emb t ht H (hu (tgt t) (tgt_conn t ht))
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  exact ⟨fun t => Classical.choose (h t), fun t ht => Classical.choose_spec (h t) ht⟩

/-- No universal host has the units of `X` and (if `X` uses symmetry breaking) the lexicographic conditions. -/
theorem refute (X : Case) {H : Graph 15} (hu : Universal 7 H) (hU : Units X H)
    (hL : X.sym = true → ColLex X H ∧ RowLex X H) : False := by
  obtain ⟨F, hF⟩ := exists_embeddings hu
  have hs : (cnf X).eval (asg H F) = true :=
    faith X H F hU (fun t ht => (hF t ht).1) (fun _ t ht => (hF t ht).2) hL
  rw [cnf_unsat X (asg H F)] at hs
  exact Bool.false_ne_true hs

/-- No universal host has the units of `X`. -/
theorem no_host (X : Case) {H : Graph 15} (hu : Universal 7 H) (hU : Units X H) : False := by
  obtain ⟨H', hu', hU', hc, hr⟩ := exists_lex X hu hU
  exact refute X hu' hU' (fun _ => ⟨hc, hr⟩)

/-- Placements A and C need no symmetry breaking (and do not use `HostSym.lean`). -/
theorem no_host_plain (X : Case) (hX : X.sym = false) {H : Graph 15} (hu : Universal 7 H)
    (hU : Units X H) : False :=
  refute X hu hU (fun h => by rw [hX] at h; exact absurd h (by decide))

/-- **a(7) ≥ 16.** -/
theorem a7_ge_16 : Claim7 :=
  claim7_of_casesN
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_A hp hu; exact no_host_plain .A rfl hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_B hp hu; exact no_host .B hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_C hp hu; exact no_host_plain .C rfl hu' hU')
    (fun _ hp hu => by obtain ⟨H', hu', hU'⟩ := units_D hp hu; exact no_host .D hu' hU')

end A370003
