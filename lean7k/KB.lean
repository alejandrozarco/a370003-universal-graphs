import KRun
/-! Placement B: the formula `cnf .B` is unsatisfiable, checked by the kernel. -/
set_option maxRecDepth 100000
kernel_refute B "B.txt" 4000
#print axioms A370003.K.cnfB_unsat_kernel
