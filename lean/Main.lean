import Upper
import Unsat
/-! # a(6) = 13 for OEIS A370003 -/
namespace A370003

/-- The reduction, using only the standard axioms: given the UNSAT certificate, the claim holds. -/
theorem claim_of_unsat (h : theCNF.Unsat) : Claim := ⟨⟨host, upper⟩, lower_of_unsat h⟩

theorem claim : Claim := claim_of_unsat theCNF_unsat

#print axioms upper
#print axioms claim_of_unsat
#print axioms claim

end A370003
