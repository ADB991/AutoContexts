import Contextuality

/-! Axiom audit of the main theorems, run by `scripts/check.sh`. Each must depend only on
`propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms Contextuality.convex_unitDisk

-- T4: Direct Algebraic Criterion
#print axioms Contextuality.sigmaP_isSimplex_iff
#print axioms Contextuality.xiM_eq_empty_iff
#print axioms Contextuality.mem_nullEffects_iff
#print axioms Contextuality.xiM_isSimplex_iff
#print axioms Contextuality.xiM_isSimplex_iff_parent_measurement

-- T5: End-to-End Concrete Controls
#print axioms Contextuality.no_prep_equiv_noncontextual
#print axioms Contextuality.at_most_three_preps_noncontextual
#print axioms Contextuality.empty_xiM_control
#print axioms Contextuality.bipyramid_nc_bound
#print axioms Contextuality.bipyramid_qubit_val
#print axioms Contextuality.bipyramid_behavior_mem_qubitSet
#print axioms Contextuality.bipyramid_single_povm_qubit_contextual
#print axioms Contextuality.asymmetric_four_prep_nc_bound
#print axioms Contextuality.asymmetric_four_prep_qubit_val
#print axioms Contextuality.asymmetric_four_prep_behavior_mem_qubitSet
#print axioms Contextuality.asymmetric_four_prep_qubit_contextual
