module

public import Contextuality.Problem36.T6a_MeasurableOntic
public import Contextuality.Problem36.T6b_InfiniteHilbert

/-!
# T6_GeneralTheorem: Full Resolution of OpenContexts Problem #36 (Arbitrary Hilbert Spaces & Measurable Ontic Spaces)

Combines `T6a_MeasurableOntic` (`S.MeasurableNoncontextualSet = S.NoncontextualSet`) and
`T6b_InfiniteHilbert` (`S.QuantumSet ⊆ S.QuantumSetArbDim ⊆ S.OperationalSet`) with Theorem 1
(`T3_MainTheorem`) and Theorem 2 (`T4_DirectCriterion`) to give the completely unrestricted
resolution of OpenContexts Problem #36 over arbitrary (possibly infinite-dimensional) Hilbert
spaces and arbitrary measurable ontic spaces.
-/

@[expose] public section

namespace Contextuality

/-- Arbitrary-dimensional quantum noncontextuality against arbitrary measurable ontic spaces. -/
theorem quantumArb_eq_measurableNC_iff (S : ContextualityScenario) :
    S.QuantumSetArbDim = S.MeasurableNoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  rw [measurableNC_eq_nc]
  exact quantumArb_eq_nc_iff S

/-- Containment of arbitrary-dimensional quantum behaviours in measurable noncontextual models. -/
theorem quantumArb_subset_measurableNC_iff (S : ContextualityScenario) :
    S.QuantumSetArbDim ⊆ S.MeasurableNoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  rw [measurableNC_eq_nc]
  exact quantumArb_subset_nc_iff S

/-- **General Theorem 1 (OpenContexts Problem #36 without dimension or finiteness restrictions):**
For every finite prepare-and-measure contextuality scenario `S`, the following six conditions
are equivalent:
1. `S.MeasurableNoncontextualSet = S.OperationalSet` (no operational contextuality, measurable `Λ`);
2. `S.NoncontextualSet = S.OperationalSet` (no operational contextuality, finite `Λ`);
3. `S.QuantumSetArbDim = S.MeasurableNoncontextualSet` (no arbitrary-dimensional quantum contextuality);
4. `S.QuantumSet = S.NoncontextualSet` (no finite-dimensional quantum contextuality);
5. `S.QubitSet ⊆ S.MeasurableNoncontextualSet` (no single-qubit contextuality against measurable `Λ`);
6. `S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM`.

Writeup: Theorem 1, full six-way equivalence (1)–(6) (§1, §4–§5). -/
theorem main_theorem_problem36_general (S : ContextualityScenario) :
    (S.MeasurableNoncontextualSet = S.OperationalSet ↔
      S.NoncontextualSet = S.OperationalSet) ∧
    (S.NoncontextualSet = S.OperationalSet ↔
      S.QuantumSetArbDim = S.MeasurableNoncontextualSet) ∧
    (S.QuantumSetArbDim = S.MeasurableNoncontextualSet ↔
      S.QuantumSet = S.NoncontextualSet) ∧
    (S.QuantumSet = S.NoncontextualSet ↔
      S.QubitSet ⊆ S.MeasurableNoncontextualSet) ∧
    (S.QubitSet ⊆ S.MeasurableNoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM) :=
  ⟨(measurableNC_eq_operational_iff S).trans (nc_eq_operational_iff S).symm,
   (nc_eq_operational_iff S).trans (quantumArb_eq_measurableNC_iff S).symm,
   (quantumArb_eq_measurableNC_iff S).trans (quantum_eq_nc_iff S).symm,
   (quantum_eq_nc_iff S).trans (qubit_subset_measurableNC_iff S).symm,
   qubit_subset_measurableNC_iff S⟩

/-- **Combined General Resolution (Theorems 1 + 2):** `S.QuantumSetArbDim = S.MeasurableNoncontextualSet`
expressed solely in terms of the algebraic `(E_P, E_M)` conditions of Theorem 2.

Writeup: Theorems 1 and 2 combined for Q_∞ = NC_meas (§1, §5–§6). -/
theorem quantumArb_eq_measurableNC_iff_direct_criterion (S : ContextualityScenario) :
    S.QuantumSetArbDim = S.MeasurableNoncontextualSet ↔
      (∃ w ∈ S.effectRelSubspace, ∀ e, 0 < w e) ∨
      (∃ B : Finset (Fin S.nP),
        B.card = S.nP - Module.finrank ℝ S.prepSubspace ∧
        ∀ x : Fin S.nP, ∃ w : B → ℝ,
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          (Pi.single x (1 : ℝ) - ∑ i : B, w i • Pi.single (i : Fin S.nP) (1 : ℝ)) ∈
            S.prepSubspace) ∨
      (0 < Module.finrank ℝ S.effectQuot ∧
        ∃ (B : Fin (Module.finrank ℝ S.effectQuot) → S.EffectIdx),
          (∀ i, B i ∉ S.nullEffects) ∧
          LinearIndependent ℝ (fun i => S.effectClass (B i)) ∧
          ∀ e : S.EffectIdx, ∃ c : Fin (Module.finrank ℝ S.effectQuot) → ℝ,
            (∀ i, 0 ≤ c i) ∧ S.effectClass e = ∑ i, c i • S.effectClass (B i)) := by
  rw [quantumArb_eq_measurableNC_iff, xiM_eq_empty_iff, sigmaP_isSimplex_iff, xiM_isSimplex_iff_direct]

end Contextuality
