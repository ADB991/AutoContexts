import Contextuality

/-! Axiom audit of the main theorems, run by `scripts/check.sh`. Each must depend only on
`propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms Contextuality.convex_unitDisk
#print axioms Contextuality.nc_subset_quantum
#print axioms Contextuality.qubit_subset_quantum
#print axioms Contextuality.quantum_subset_operational
#print axioms Contextuality.operational_iff_affineMap
#print axioms Contextuality.noncontextual_iff_simplex_factor
#print axioms Contextuality.disk_factor_mem_qubitSet
#print axioms Contextuality.simplex_or_empty_implies_nc_eq_operational
#print axioms Contextuality.control_single_qubit_state_effect
#print axioms Contextuality.control_single_qubit_disk_factor
#print axioms Contextuality.control_zero_simplex_all_equated
#print axioms Contextuality.sigmaP_isSimplex_iff
#print axioms Contextuality.xiM_eq_empty_iff
#print axioms Contextuality.mem_nullEffects_iff
#print axioms Contextuality.xiM_isSimplex_iff
#print axioms Contextuality.xiM_isSimplex_iff_parent_measurement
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
