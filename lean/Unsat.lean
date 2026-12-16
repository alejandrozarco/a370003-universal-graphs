import Encoding
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
/-!
# `theCNF` is unsatisfiable

The LRAT proof `theCNF.lrat` (CaDiCaL on the DIMACS printed by `Export.lean`) is embedded verbatim
and checked by Std's verified LRAT checker `Std.Tactic.BVDecide.LRAT.check`, whose soundness theorem
`check_sound` holds for any proof array. Parsing is outside the trusted part: a mis-parse can only
make the check fail.

The soundness step is proved once for an arbitrary CNF and byte string (`checkWith_sound`), so the
kernel never has to reduce `theCNF` or the proof text: `theCNF_unsat` only unfolds `unsatCheck`.

Trust: the check runs natively (`native_decide`), adding one axiom `unsat_check._native...`.
-/
open Std.Sat Std.Tactic.BVDecide

namespace A370003

def lratText : String := include_str "theCNF.lrat"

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

def unsatCheck : Bool := checkWith theCNF lratText.toUTF8

theorem unsat_check : unsatCheck = true := by native_decide

theorem theCNF_unsat : theCNF.Unsat := checkWith_sound theCNF lratText.toUTF8 unsat_check

end A370003
