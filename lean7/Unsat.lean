import Enc
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
/-!
# The four CNFs are unsatisfiable

The LRAT proofs `proofs/{A,B,C,D}.lrat` (found by CaDiCaL 2.1.2 for the DIMACS printed by `Export.lean` and
shortened; sha256 in `proofs/SHA256SUMS`) are embedded verbatim and checked by Std's verified LRAT checker
`Std.Tactic.BVDecide.LRAT.check`, whose soundness theorem `check_sound` holds for any proof array.
Parsing is outside the trusted part: a mis-parse can only make the check fail.

The soundness step is proved once for an arbitrary CNF and byte string (`checkWith_sound`), so the kernel never
has to reduce a CNF or a proof text: `cnfX_unsat` only unfolds `unsatCheckX`.

Trust: the four checks run natively (`native_decide`); each adds one axiom `unsat_checkX._native.native_decide.ax_…`.
These are the only uses of `native_decide` in the project. Exactly as in the a(6) = 13 proof.
-/
open Std.Sat Std.Tactic.BVDecide

namespace A370003

/-- Parse an LRAT proof and check it against a CNF. -/
def checkWith (cnf : CNF Nat) (b : ByteArray) : Bool :=
  match LRAT.parseLRATProof b with
  | .ok p => LRAT.check p cnf
  | .error _ => false

theorem checkWith_sound (cnf : CNF Nat) (b : ByteArray) (h : checkWith cnf b = true) : cnf.Unsat := by
  unfold checkWith at h
  split at h
  · exact LRAT.check_sound _ _ h
  · exact absurd h (by decide)

def lratA : String := include_str "proofs/A.lrat"
def lratB : String := include_str "proofs/B.lrat"
def lratC : String := include_str "proofs/C.lrat"
def lratD : String := include_str "proofs/D.lrat"

def unsatCheckA : Bool := checkWith (cnf .A) lratA.toUTF8
def unsatCheckB : Bool := checkWith (cnf .B) lratB.toUTF8
def unsatCheckC : Bool := checkWith (cnf .C) lratC.toUTF8
def unsatCheckD : Bool := checkWith (cnf .D) lratD.toUTF8

theorem unsat_checkA : unsatCheckA = true := by native_decide
theorem unsat_checkB : unsatCheckB = true := by native_decide
theorem unsat_checkC : unsatCheckC = true := by native_decide
theorem unsat_checkD : unsatCheckD = true := by native_decide

theorem cnfA_unsat : (cnf .A).Unsat := checkWith_sound (cnf .A) lratA.toUTF8 unsat_checkA
theorem cnfB_unsat : (cnf .B).Unsat := checkWith_sound (cnf .B) lratB.toUTF8 unsat_checkB
theorem cnfC_unsat : (cnf .C).Unsat := checkWith_sound (cnf .C) lratC.toUTF8 unsat_checkC
theorem cnfD_unsat : (cnf .D).Unsat := checkWith_sound (cnf .D) lratD.toUTF8 unsat_checkD

/-- Every placement CNF is unsatisfiable. -/
theorem cnf_unsat : ∀ X : Case, (cnf X).Unsat
  | .A => cnfA_unsat
  | .B => cnfB_unsat
  | .C => cnfC_unsat
  | .D => cnfD_unsat

end A370003
