import KRun
/-! Placement A: the formula `cnf .A` is unsatisfiable, checked by the kernel. -/
set_option maxRecDepth 100000
kernel_refute A "A.txt" 4000
#print axioms A370003.K.cnfA_unsat_kernel
