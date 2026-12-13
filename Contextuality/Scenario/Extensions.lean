module

public import Contextuality.Scenario.Defs
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extensions: Infinite-Dimensional Quantum Theory and Arbitrary Measurable Ontic Spaces

Part of the human-auditable specification layer alongside `Contextuality/Scenario/Defs.lean`.
Extends the finite-dimensional `QuantumSet` and finite-ontic-space `NoncontextualSet` to:

- `MeasurableNoncontextualSet` (`NC_meas(𝕊)`): generalised-noncontextual ontological models on
  an arbitrary measurable ontic space `(Λ, Σ)` with probability measures `μ_x` and measurable
  response functions `ξ(·, e) : Λ → ℝ` satisfying `ξ(λ) ∈ Ξ_M`.
- `QuantumSetArbDim` (`Q_∞(𝕊)`): quantum realisations on an arbitrary (possibly
  infinite-dimensional) complex Hilbert space `H` with positive trace-1 density operators
  `ρ_x : H →L[ℂ] H`, positive POVM effects `E_{b|y} : H →L[ℂ] H` summing to `1`, exact
  operator-level operational equivalences, and Born-rule probabilities `Tr(ρ_x E_{b|y})`.
-/

@[expose] public section

namespace Contextuality.ContextualityScenario

open scoped InnerProductSpace

variable (S : ContextualityScenario)

/-- Behaviours admitting a generalised-noncontextual ontological model on an arbitrary
measurable ontic space `(Λ, Σ)` with probability measures `μ_x` and measurable response
functions `ξ(·, e) : Λ → ℝ` taking values in `S.XiM`. -/
def MeasurableNoncontextualSet : Set S.Behavior :=
  {p | ∃ (Λ : Type) (_ : MeasurableSpace Λ)
         (μ : Fin S.nP → MeasureTheory.Measure Λ)
         (ξ : Λ → S.EffectIdx → ℝ),
       (∀ x, MeasureTheory.IsProbabilityMeasure (μ x)) ∧
       (∀ r A, MeasurableSet A → ∑ x, S.eqP r x * (μ x A).toReal = 0) ∧
       (∀ e, Measurable (fun l => ξ l e)) ∧
       (∀ l, ξ l ∈ S.XiM) ∧
       (∀ x e, p x e = ∫ l, ξ l e ∂(μ x))}

/-- Behaviours realisable in quantum theory on an arbitrary (possibly infinite-dimensional)
complex Hilbert space `H`, with positive trace-1 density operators `ρ_x : H →L[ℂ] H` and
POVM effects `E_{b|y} : H →L[ℂ] H` obeying all operational equivalences as exact operator
identities, and Born-rule probabilities `p(b | x, y) = Tr(ρ_x E_{b|y})`.

Independence of the trace from the choice of orthonormal basis `b` is proved in
`Contextuality.Results.T6b_InfiniteHilbert`. -/
def QuantumSetArbDim : Set S.Behavior :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
         (ι : Type) (b : HilbertBasis ι ℂ H)
         (ρ : Fin S.nP → (H →L[ℂ] H))
         (E : S.EffectIdx → (H →L[ℂ] H)),
       (∀ x, (ρ x).IsPositive) ∧
       (∀ x, HasSum (fun i => ⟪b i, ρ x (b i)⟫_ℂ) 1) ∧
       (∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0) ∧
       (∀ e, (E e).IsPositive) ∧
       (∀ y, ∑ b_out : Fin (S.o y), E ⟨y, b_out⟩ = 1) ∧
       (∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0) ∧
       (∀ x e, HasSum (fun i => ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ) (p x e : ℂ))}

end Contextuality.ContextualityScenario
