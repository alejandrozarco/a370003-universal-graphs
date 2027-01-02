import KRun
/-! Placement D: the formula `cnf .D` is unsatisfiable, checked by the kernel. -/
set_option maxRecDepth 100000
kernel_refute D "D.txt" 4000
#print axioms A370003.K.cnfD_unsat_kernel
