module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Order

/-!
# COPEDefs: Core audit-layer definitions for COPE matrices and OpenContexts Problem #43

This is the short, proof-free dictionary a physicist audits by reading for OpenContexts Problem #43
(*Can robust contextuality always be certified from a small fragment of a COPE matrix?*):
- `COPEMatrix`: finite matrix `C` of conditional outcome probabilities `C_{(k,x), j} = p(k | M_x, P_j)`
- `COPEMatrix.rank`: linear-algebraic rank `rank C`
- `COPEMatrix.NoncontextualClass` (`𝒩_C`): matrices `D = R' P'` admitting a nonnegative
  factorisation respecting `ker C ⊆ ker P'` and `ker Cᵀ ⊆ ker (R')ᵀ`
- `COPEMatrix.tvDist` and `COPEMatrix.dNC` (`d_NC(C)`): infimal max total-variation distance
  from `C` to `𝒩_C`
- `COPEMatrix.Fragment` and `COPEMatrix.fragment` (`C_F`): selection of nonempty subsets of
  preparations and whole measurements (retaining every outcome of each selected measurement)
- `COPEMatrix.IsQuantumRealisable`: exact finite-dimensional quantum realisation respecting all
  operational equivalences of `C`
- `COPEMatrix.IsExtremalDistinct`: distinct extreme preparation columns, pairwise distinct
  measurements (even up to outcome relabelling), and extreme effect rows, matching
  Assumption 3 of `arXiv:2512.10000`
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder

/-- C1: A finite COPE (Conditional Outcome Probabilities of Events) matrix `C` with `nP ≥ 1`
preparations, `nM ≥ 1` measurements, `o x ≥ 1` outcomes for measurement `x`, nonnegative entries
`C_{(k,x), j} = p(k | M_x, P_j)`, and outcome normalisation `∑ k, C_{(k,x), j} = 1`. -/
structure COPEMatrix where
  /-- Number of preparations. -/
  nP : ℕ
  hnP : 0 < nP
  /-- Number of measurements. -/
  nM : ℕ
  hnM : 0 < nM
  /-- Number of outcomes per measurement. -/
  o : Fin nM → ℕ
  ho : ∀ x, 0 < o x
  /-- Conditional outcome probability `p(k | M_x, P_j)`. -/
  entry : (Σ x : Fin nM, Fin (o x)) → Fin nP → ℝ
  /-- Nonnegativity of probabilities. -/
  nonneg : ∀ e j, 0 ≤ entry e j
  /-- Outcome normalisation for every measurement `x` and preparation `j`. -/
  norm : ∀ x j, ∑ k : Fin (o x), entry ⟨x, k⟩ j = 1

namespace COPEMatrix

variable (C : COPEMatrix)

/-- Row index type `(x, k)` for measurement `x` and outcome `k ∈ K_x`. -/
abbrev RowIdx := Σ x : Fin C.nM, Fin (C.o x)

/-- View `C` as a real matrix indexed by `RowIdx × Fin nP`. -/
def toMatrix : Matrix C.RowIdx (Fin C.nP) ℝ := C.entry

/-- Linear-algebraic rank `rank C` of the COPE matrix over `ℝ`. -/
noncomputable def rank : ℕ := C.toMatrix.rank

/-- C2: The noncontextual comparison class `𝒩_C` of Eq. (3) of OpenContexts Problem #43:
matrices `D` of the same shape as `C` admitting a nonnegative factorisation `D = R' P'` on some
finite ontic space `Fin Λ`, with column-stochastic `P'`, per-measurement outcome-normalised `R'`,
and operational equivalence preservation `ker C ⊆ ker P'` and `ker Cᵀ ⊆ ker (R')ᵀ`. -/
def NoncontextualClass : Set (C.RowIdx → Fin C.nP → ℝ) :=
  {D | ∃ (Λ : ℕ) (R' : C.RowIdx → Fin Λ → ℝ) (P' : Fin Λ → Fin C.nP → ℝ),
       (∀ e l, 0 ≤ R' e l) ∧
       (∀ x l, ∑ k : Fin (C.o x), R' ⟨x, k⟩ l = 1) ∧
       (∀ l j, 0 ≤ P' l j) ∧
       (∀ j, ∑ l : Fin Λ, P' l j = 1) ∧
       (∀ z : Fin C.nP → ℝ, (∀ e, ∑ j, C.entry e j * z j = 0) →
         (∀ l, ∑ j, P' l j * z j = 0)) ∧
       (∀ η : C.RowIdx → ℝ, (∀ j, ∑ e, η e * C.entry e j = 0) →
         (∀ l, ∑ e, η e * R' e l = 0)) ∧
       (∀ e j, D e j = ∑ l, R' e l * P' l j)}

/-- Maximum over all preparations `j` and measurements `x` of the total-variation distance
`(1/2) ∑_{k ∈ K_x} |C_{(k,x), j} - D_{(k,x), j}|`. -/
noncomputable def tvDist (D : C.RowIdx → Fin C.nP → ℝ) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin C.nP × Fin C.nM))
    ⟨(⟨0, C.hnP⟩, ⟨0, C.hnM⟩), Finset.mem_univ _⟩
    (fun p => (1 / 2 : ℝ) * ∑ k : Fin (C.o p.2), |C.entry ⟨p.2, k⟩ p.1 - D ⟨p.2, k⟩ p.1|)

/-- C3: The noncontextual deviation `d_NC(C)` of Eq. (4) of OpenContexts Problem #43:
`d_NC(C) := inf_{D ∈ 𝒩_C} max_{j, x} (1/2) ∑_{k ∈ K_x} |C_{(k,x), j} - D_{(k,x), j}|`. -/
noncomputable def dNC : ℝ :=
  sInf {t : ℝ | ∃ D ∈ C.NoncontextualClass, t = C.tvDist D}

/-- C4: A fragment `F = (𝒫_F, ℳ_F)` selecting `kP ≥ 1` distinct preparations and `kM ≥ 1` distinct
whole measurements from `C`. -/
structure Fragment where
  /-- Number of retained preparations `|𝒫_F|`. -/
  kP : ℕ
  hkP : 0 < kP
  /-- Number of retained measurements `|ℳ_F|`. -/
  kM : ℕ
  hkM : 0 < kM
  /-- Injective selection of retained preparations. -/
  selP : Fin kP ↪ Fin C.nP
  /-- Injective selection of retained measurements. -/
  selM : Fin kM ↪ Fin C.nM

/-- The fragment COPE submatrix `C_F` retaining all outcomes of every measurement in `F.selM`
and all preparations in `F.selP`. -/
def fragment (F : C.Fragment) : COPEMatrix where
  nP := F.kP
  hnP := F.hkP
  nM := F.kM
  hnM := F.hkM
  o := fun x => C.o (F.selM x)
  ho := fun x => C.ho (F.selM x)
  entry := fun ⟨x, k⟩ j => C.entry ⟨F.selM x, k⟩ (F.selP j)
  nonneg := fun ⟨x, k⟩ j => C.nonneg ⟨F.selM x, k⟩ (F.selP j)
  norm := fun x j => C.norm (F.selM x) (F.selP j)

/-- C5: Quantum realisability of a COPE matrix `C` in some finite Hilbert-space dimension `d > 0`,
with density operators `ρ_j` and POVMs `{E_{k|x}}` obeying all operational equivalences of `C`
(`ker C` and `ker Cᵀ`) as exact operator identities. -/
def IsQuantumRealisable : Prop :=
  ∃ (d : ℕ) (_ : 0 < d)
    (ρ : Fin C.nP → Matrix (Fin d) (Fin d) ℂ)
    (E : C.RowIdx → Matrix (Fin d) (Fin d) ℂ),
    (∀ j, (ρ j).PosSemidef) ∧
    (∀ j, (ρ j).trace = 1) ∧
    (∀ z : Fin C.nP → ℝ, (∀ e, ∑ j, C.entry e j * z j = 0) →
      ∑ j, (z j : ℂ) • ρ j = 0) ∧
    (∀ e, (E e).PosSemidef) ∧
    (∀ x, ∑ k : Fin (C.o x), E ⟨x, k⟩ = 1) ∧
    (∀ η : C.RowIdx → ℝ, (∀ j, ∑ e, η e * C.entry e j = 0) →
      ∑ e, (η e : ℂ) • E e = 0) ∧
    (∀ e j, (C.entry e j : ℂ) = ((ρ j) * (E e)).trace)

/-- C6: Extremal-distinctness (Assumption 3 of Shahandeh–Yianni–Doosti, `arXiv:2512.10000`):
(1) all preparation columns are pairwise distinct, (2) no preparation column is a convex
combination of the remaining columns, (3) no two distinct measurements have identical outcome
probability rows even up to outcome permutation, and (4) no effect row is a convex combination
of the remaining rows. -/
def IsExtremalDistinct : Prop :=
  Function.Injective (fun j e => C.entry e j) ∧
  (∀ (j₀ : Fin C.nP) (w : Fin C.nP → ℝ),
    (∀ j, 0 ≤ w j) → w j₀ = 0 → (∑ j, w j = 1) →
    ¬ (∀ e, C.entry e j₀ = ∑ j, w j * C.entry e j)) ∧
  (∀ x₁ x₂ : Fin C.nM, x₁ ≠ x₂ → ∀ σ : Fin (C.o x₁) ≃ Fin (C.o x₂),
    ∃ (k : Fin (C.o x₁)) (j : Fin C.nP), C.entry ⟨x₁, k⟩ j ≠ C.entry ⟨x₂, σ k⟩ j) ∧
  (∀ (e₀ : C.RowIdx) (w : C.RowIdx → ℝ),
    (∀ e, 0 ≤ w e) → w e₀ = 0 → (∑ e, w e = 1) →
    ¬ (∀ j, C.entry e₀ j = ∑ e, w e * C.entry e j))

end COPEMatrix

end Contextuality
