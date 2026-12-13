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
