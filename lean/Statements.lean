import BpeLean
open BPE
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.proofs true
#check @BPE.recovery
#check @BPE.OPT_le_recovery
#check @BPE.recovery_span
#check @BPE.main_theorem
#check @BPE.rho3_eq_seven_twelfths
#check @BPE.D_le_two_mu
#check @BPE.D_le_steps
#check @BPE.D_le_OPT
#check @BPE.Audit.strict_main
#check @BPE.Audit.strict_witness
#check @BPE.Audit.rho3_univ
#print BPE.GStep
#print BPE.OPT
#print axioms BPE.rho3_eq_seven_twelfths
#print axioms BPE.recovery
#print axioms BPE.Audit.strict_main
#print axioms BPE.Audit.strict_witness
#print axioms BPE.Audit.rho3_univ
#print axioms BPE.Audit.D_le_max_add_D
