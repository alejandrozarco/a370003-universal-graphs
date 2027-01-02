import KRun
/-! Placement C: the formula `cnf .C` is unsatisfiable, checked by the kernel. -/
set_option maxRecDepth 100000
kernel_refute C "C.txt" 4000
#print axioms A370003.K.cnfC_unsat_kernel
