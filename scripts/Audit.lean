import Contextuality

/-! Axiom audit of the main theorems, run by `scripts/check.sh`. Each must depend only on
`propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms Contextuality.convex_unitDisk
#print axioms Contextuality.pointedCone_fg_iff_dualFG
#print axioms Contextuality.pointedCone_dual_dual_of_fg
#print axioms Contextuality.isVPolytope_iff_isBoundedHPolytope
#print axioms Contextuality.exists_irredundant_hrep
#print axioms Contextuality.antipodal_nonface_geometric
#print axioms Contextuality.antipodal_nonface_lemma
#print axioms Contextuality.triangle_isGeometricSimplex
#print axioms Contextuality.square_isVPolytope
#print axioms Contextuality.square_not_isGeometricSimplex
#print axioms Contextuality.square_antipodal_nonface
#print axioms Contextuality.square_explicit_witness
#print axioms Contextuality.trapezoid_isVPolytope
#print axioms Contextuality.trapezoid_not_isGeometricSimplex
#print axioms Contextuality.trapezoid_antipodal_nonface
#print axioms Contextuality.trapezoid_explicit_diagonal_witness
