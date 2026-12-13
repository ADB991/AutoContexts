module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Analysis.Complex.Order
public import Contextuality.Math.PolytopeDefs

/-!
# Defs: Core audit-layer definitions for finite prepare-and-measure contextuality scenarios

This is the short dictionary a physicist audits by reading:
- `ContextualityScenario`: finite preparations, measurements, and operational equivalences `(E_P, E_M)`
- `OperationalSet` (`C(S)`), `NoncontextualSet` (`NC(S)`), `QuantumSet` (`Q(S)`), `QubitSet` (`Q_{ℂ²}(S)`)
- `SigmaP` (`Σ_P`) and `XiM` (`Ξ_M`)

Quantum states and POVM effects are defined directly from Mathlib's `Matrix.PosSemidef` and
`Matrix.trace`, with exact operator-level operational equivalences.
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder

/-- D1: A finite prepare-and-measure contextuality scenario `𝕊 = (P, M, E_P, E_M)`.
Each preparation equivalence `eqP r` is a zero-sum vector `d = α - β` on `Fin nP` representing
`∑ α_x P_x ≃ ∑ β_x P_x`. Each measurement equivalence `eqM s` is a linear relation `∑ c_{b,y} [b|y] ≃ 0`. -/
structure ContextualityScenario where
  /-- Number of preparations. -/
  nP : ℕ
  hnP : 0 < nP
  /-- Number of measurements. -/
  nM : ℕ
  hnM : 0 < nM
  /-- Number of outcomes per measurement. -/
  o : Fin nM → ℕ
  ho : ∀ y, 0 < o y
  /-- Number of prescribed preparation equivalences. -/
  rP : ℕ
  /-- Preparation equivalence difference vectors `d_r = α_r - β_r` with `∑ x, d_r x = 0`. -/
  eqP : Fin rP → (Fin nP → ℝ)
  heqP : ∀ r, ∑ x, eqP r x = 0
  /-- Number of prescribed measurement effect equivalences. -/
  rM : ℕ
  /-- Measurement effect equivalence coefficients `c_s(y, b)`. -/
  eqM : Fin rM → ((Σ y : Fin nM, Fin (o y)) → ℝ)

namespace ContextualityScenario

variable (S : ContextualityScenario)

/-- Index type for all measurement effects `(y, b)`. -/
abbrev EffectIdx := Σ y : Fin S.nM, Fin (S.o y)

/-- A behaviour assigns a real number `p(b | x, y)` to each preparation `x` and effect `(y, b)`. -/
abbrev Behavior := Fin S.nP → S.EffectIdx → ℝ

/-- D2: The polytope `C(𝕊)` of operational behaviours respecting positivity, normalisation,
and all prescribed operational equivalences in `(E_P, E_M)`. -/
def OperationalSet : Set S.Behavior :=
  {p | (∀ x e, 0 ≤ p x e) ∧
       (∀ x y, ∑ b : Fin (S.o y), p x ⟨y, b⟩ = 1) ∧
       (∀ r e, ∑ x, S.eqP r x * p x e = 0) ∧
       (∀ s x, ∑ e, S.eqM s e * p x e = 0)}

/-- D3: The noncontextual polytope `NC(𝕊)` of behaviours admitting a generalised-noncontextual
ontological model on some finite ontic space `Fin Λ`. -/
def NoncontextualSet : Set S.Behavior :=
  {p | ∃ (Λ : ℕ) (μ : Fin S.nP → Fin Λ → ℝ) (ξ : Fin Λ → S.EffectIdx → ℝ),
       (∀ x l, 0 ≤ μ x l) ∧
       (∀ x, ∑ l, μ x l = 1) ∧
       (∀ r l, ∑ x, S.eqP r x * μ x l = 0) ∧
       (∀ l e, 0 ≤ ξ l e) ∧
       (∀ l y, ∑ b : Fin (S.o y), ξ l ⟨y, b⟩ = 1) ∧
       (∀ s l, ∑ e, S.eqM s e * ξ l e = 0) ∧
       (∀ x e, p x e = ∑ l, μ x l * ξ l e)}

/-- D4: Behaviours realisable in quantum theory on `ℂ^d` (`0 < d`), with density operators `ρ_x`
and POVM effects `E_{b|y}` obeying all operational equivalences as exact operator identities. -/
def QuantumSetOfDim (d : ℕ) : Set S.Behavior :=
  {p | 0 < d ∧ ∃ (ρ : Fin S.nP → Matrix (Fin d) (Fin d) ℂ)
                 (E : S.EffectIdx → Matrix (Fin d) (Fin d) ℂ),
       (∀ x, (ρ x).PosSemidef) ∧
       (∀ x, (ρ x).trace = 1) ∧
       (∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0) ∧
       (∀ e, (E e).PosSemidef) ∧
       (∀ y, ∑ b : Fin (S.o y), E ⟨y, b⟩ = 1) ∧
       (∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0) ∧
       (∀ x e, (p x e : ℂ) = ((ρ x) * (E e)).trace)}

/-- The set `Q(𝕊)` of quantum behaviours in arbitrary finite Hilbert-space dimension. -/
def QuantumSet : Set S.Behavior :=
  {p | ∃ d, p ∈ S.QuantumSetOfDim d}

/-- The set `Q_{ℂ²}(𝕊)` of single-qubit quantum behaviours. -/
def QubitSet : Set S.Behavior :=
  S.QuantumSetOfDim 2

/-- D5a: Subspace `V_P ⊆ ℝ^{n_P}` spanned by the preparation equivalence difference vectors. -/
def prepSubspace : Submodule ℝ (Fin S.nP → ℝ) :=
  Submodule.span ℝ (Set.range S.eqP)

/-- Quotient vector space `ℝ^{n_P} / V_P` in which `Σ_P` lives. -/
abbrev prepQuot := (Fin S.nP → ℝ) ⧸ S.prepSubspace

/-- Image `p_x` of the `x`-th preparation basis vector in `ℝ^{n_P} / V_P`. -/
def prepVec (x : Fin S.nP) : S.prepQuot :=
  Submodule.Quotient.mk (Pi.single x (1 : ℝ))

/-- The preparation polytope `Σ_P = conv{p_1, …, p_{n_P}} ⊆ ℝ^{n_P} / V_P`. -/
def SigmaP : Set S.prepQuot :=
  convexHull ℝ (Set.range S.prepVec)

/-- D5b: The measurement response polytope `Ξ_M ⊆ ℝ^{N_E}` of nonnegative, normalised response
vectors satisfying all prescribed measurement equivalences `E_M`. -/
def XiM : Set (S.EffectIdx → ℝ) :=
  {ξ | (∀ e, 0 ≤ ξ e) ∧
       (∀ y, ∑ b : Fin (S.o y), ξ ⟨y, b⟩ = 1) ∧
       (∀ s, ∑ e, S.eqM s e * ξ e = 0)}

end ContextualityScenario

end Contextuality
