import Main
/-! Axiom report (`#print axioms`). Expected: `a7_ge_16` depends on `propext`, `Classical.choice`, `Quot.sound` and
the four `unsat_checkX._native.native_decide.ax_…` axioms of `Unsat.lean`; no `sorryAx`.
The last report must be the one of `a7_ge_16` (`build.sh` reads it). `Audit.lean` checks the same at the
level of the environment. -/
open A370003

#check (a7_ge_16 : Claim7)
#print Claim7

#print axioms cnfA_unsat
#print axioms cnfB_unsat
#print axioms cnfC_unsat
#print axioms cnfD_unsat
#print axioms cnf_unsat
#print axioms claim7_of_casesN
#print axioms units_A
#print axioms units_B
#print axioms units_C
#print axioms units_D
#print axioms tgt_conn
#print axioms chainW_ok
#print axioms exists_chain_emb
#print axioms exists_lex
#print axioms anchor_sat
#print axioms star_sat
#print axioms base_sat
#print axioms chain_sat
#print axioms colLex_sat
#print axioms rowLex_sat
#print axioms faith
#print axioms exists_embeddings
#print axioms refute
#print axioms no_host
#print axioms no_host_plain
#print axioms a7_ge_16
