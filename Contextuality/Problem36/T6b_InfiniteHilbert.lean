module

public import Contextuality.Scenario.Extensions
public import Contextuality.Problem36.T3_MainTheorem
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T6b: Arbitrary-Dimensional (Infinite-Dimensional) Complex Hilbert Spaces

Extends the resolution of OpenContexts Problem #36 from finite-dimensional quantum theory
(`S.QuantumSet`) to arbitrary (possibly infinite-dimensional, possibly non-separable) complex
Hilbert spaces (`S.QuantumSetArbDim`):

1. **Infinite-dimensional Born-rule trace machinery:** Using the continuous functional calculus
   square root `CFC.sqrt ρ`, we prove absolute summability, basis-independence
   (`trace_comp_basis_independent`), the square-root representation (`trace_comp_hasSum_sqrt`),
   and positivity (`trace_pos_comp_pos_nonneg`) of `Tr(ρ A) = ∑_i ⟪b_i, (ρ ∘L A) b_i⟫_ℂ` for
   any positive trace-class operator `ρ` and any bounded operator `A`.
2. **Inclusions:**
   - `quantumOfDim_subset_quantumArb`: `S.QuantumSetOfDim d ⊆ S.QuantumSetArbDim`
   - `quantum_subset_quantumArb`: `S.QuantumSet ⊆ S.QuantumSetArbDim`
   - `qubit_subset_quantumArb`: `S.QubitSet ⊆ S.QuantumSetArbDim`
   - `quantumArb_subset_operational`: `S.QuantumSetArbDim ⊆ S.OperationalSet`
3. **Theorem 1 for arbitrary Hilbert spaces (`quantumArb_eq_nc_iff`, `quantumArb_subset_nc_iff`):**
   `S.QuantumSetArbDim = S.NoncontextualSet ↔ S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM`.
4. **Non-vacuity control on `ℓ²(ℕ)` (`infinite_dim_hilbert_control`):**
   Explicit witness on the genuinely infinite-dimensional Hilbert space `lp (fun _ : ℕ => ℂ) 2`
   with an infinite-rank trace-1 density operator `ρ = ∑_{n=0}^∞ 2^{-(n+1)} |e_n⟩⟨e_n|` and a
   nontrivial binary POVM realizing `(1/2, 1/2) ∈ S.QuantumSetArbDim`.
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder InnerProductSpace BigOperators

/-! ### 1. Infinite-Dimensional Trace Machinery -/

section InfiniteDimTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Parseval identity for a `HilbertBasis`: `∑_j ‖⟪x, b j⟫_ℂ‖² = ‖x‖²`. -/
private lemma hilbertBasis_hasSum_norm_inner_left_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j => ‖⟪x, b j⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have hfun : (fun j => Complex.reCLM (⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ)) =
      fun j => ‖⟪x, b j⟫_ℂ‖ ^ 2 := by
    ext j
    change (⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ).re = ‖⟪x, b j⟫_ℂ‖ ^ 2
    rw [← inner_conj_symm (b j) x]
    have hmul : ⟪x, b j⟫_ℂ * (starRingEnd ℂ) ⟪x, b j⟫_ℂ = ((‖⟪x, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
  have hval : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  rwa [hfun, hval] at h

omit [CompleteSpace H] in
/-- Parseval identity with the basis vector on the left: `∑_j ‖⟪b j, x⟫_ℂ‖² = ‖x‖²`. -/
private lemma hilbertBasis_hasSum_norm_inner_right_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := hilbertBasis_hasSum_norm_inner_left_sq b x
  have heq : (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) = fun j => ‖⟪x, b j⟫_ℂ‖ ^ 2 := by
    ext j
    rw [norm_inner_symm]
  rwa [heq]

/-- For a positive bounded operator `ρ`, `⟪v, ρ v⟫_ℂ = ‖CFC.sqrt ρ v‖²`. -/
private lemma inner_pos_eq_norm_sqrt_sq {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive) (v : H) :
    ⟪v, ρ v⟫_ℂ = ((‖CFC.sqrt ρ v‖ ^ 2 : ℝ) : ℂ) := by
  have hρ_nn : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ
  have hS_pos : (CFC.sqrt ρ).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg ρ)
  have hSS : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ_nn
  have hρv : ρ v = CFC.sqrt ρ (CFC.sqrt ρ v) := by
    conv_lhs => rw [← hSS]
    rfl
  rw [hρv, ← hS_pos.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  norm_cast

/-- Core double-sum identity: if `ρ` is positive and `∑_i ⟪b i, ρ (b i)⟫_ℂ` is summable, then for
any bounded operator `A : H →L[ℂ] H` and any second Hilbert basis `b'`, both
`i ↦ ⟪b i, (ρ ∘L A) (b i)⟫_ℂ` and `j ↦ ⟪CFC.sqrt ρ (b' j), A (CFC.sqrt ρ (b' j))⟫_ℂ` are summable
with the exact same sum. -/
private lemma trace_comp_hasSum_common {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (A : H →L[ℂ] H) :
    ∃ t : ℂ,
      HasSum (fun i => ⟪b i, (ρ ∘L A) (b i)⟫_ℂ) t ∧
      HasSum (fun j => ⟪CFC.sqrt ρ (b' j), A (CFC.sqrt ρ (b' j))⟫_ℂ) t := by
  set S : H →L[ℂ] H := CFC.sqrt ρ
  have hρ_nn : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ
  have hS_pos : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg ρ)
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ_nn
  -- Step 1: `∑_i ‖S (b i)‖² < ∞`
  have hS_b_sum : Summable (fun i => ‖S (b i)‖ ^ 2) := by
    have hre := Complex.reCLM.summable hTr
    have hfun : (fun i => Complex.reCLM ⟪b i, ρ (b i)⟫_ℂ) = fun i => ‖S (b i)‖ ^ 2 := by
      ext i
      change (⟪b i, ρ (b i)⟫_ℂ).re = ‖S (b i)‖ ^ 2
      rw [inner_pos_eq_norm_sqrt_sq hρ (b i), Complex.ofReal_re]
    rwa [hfun] at hre
  -- Step 2: `g (i, j) := ‖⟪S (b i), b' j⟫_ℂ‖²` is summable on `ι × ι'`, hence `∑_j ‖S (b' j)‖² < ∞`
  let g : ι × ι' → ℝ := fun p => ‖⟪S (b p.1), b' p.2⟫_ℂ‖ ^ 2
  have hg_nn : 0 ≤ g := fun p => sq_nonneg _
  have hg_row : ∀ i, HasSum (fun j => g (i, j)) (‖S (b i)‖ ^ 2) := fun i =>
    hilbertBasis_hasSum_norm_inner_left_sq b' (S (b i))
  have hg_sum : Summable g := by
    rw [summable_prod_of_nonneg hg_nn]
    refine ⟨fun i => (hg_row i).summable, ?_⟩
    simpa only [(hg_row _).tsum_eq] using hS_b_sum
  have hg_col : ∀ j, HasSum (fun i => g (i, j)) (‖S (b' j)‖ ^ 2) := by
    intro j
    have h := hilbertBasis_hasSum_norm_inner_right_sq b (S (b' j))
    have heq : (fun i => g (i, j)) = fun i => ‖⟪b i, S (b' j)⟫_ℂ‖ ^ 2 := by
      ext i
      dsimp [g]
      rw [hS_pos.inner_left_eq_inner_right]
    rwa [heq]
  have hS_b'_sum : Summable (fun j => ‖S (b' j)‖ ^ 2) :=
    (hg_sum.prod_symm.hasSum.prod_fiberwise hg_col).summable
  -- Step 3: `h (i, j) := ‖⟪b' j, (S ∘L A) (b i)⟫_ℂ‖²` is summable on `ι × ι'`
  let h : ι × ι' → ℝ := fun p => ‖⟪b' p.2, (S ∘L A) (b p.1)⟫_ℂ‖ ^ 2
  have hh_swap_nn : 0 ≤ fun p : ι' × ι => h p.swap := fun p => sq_nonneg _
  have hh_col : ∀ j, HasSum (fun i => h (i, j)) (‖(A.adjoint ∘L S) (b' j)‖ ^ 2) := by
    intro j
    have hP := hilbertBasis_hasSum_norm_inner_left_sq b ((A.adjoint ∘L S) (b' j))
    have heq : (fun i => h (i, j)) = fun i => ‖⟪(A.adjoint ∘L S) (b' j), b i⟫_ℂ‖ ^ 2 := by
      ext i
      dsimp only [h, ContinuousLinearMap.comp_apply]
      rw [← hS_pos.inner_left_eq_inner_right, ContinuousLinearMap.adjoint_inner_left]
    rwa [heq]
  have hAS_sum : Summable (fun j => ‖(A.adjoint ∘L S) (b' j)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
      (hS_b'_sum.mul_left (‖A.adjoint‖ ^ 2))
    rw [ContinuousLinearMap.comp_apply]
    have hle : ‖A.adjoint (S (b' j))‖ ≤ ‖A.adjoint‖ * ‖S (b' j)‖ := A.adjoint.le_opNorm _
    calc ‖A.adjoint (S (b' j))‖ ^ 2
        ≤ (‖A.adjoint‖ * ‖S (b' j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖A.adjoint‖ ^ 2 * ‖S (b' j)‖ ^ 2 := mul_pow _ _ 2
  have hh_swap_sum : Summable (fun p : ι' × ι => h p.swap) := by
    rw [summable_prod_of_nonneg hh_swap_nn]
    refine ⟨fun j => (hh_col j).summable, ?_⟩
    simpa only [Prod.swap_prod_mk, (hh_col _).tsum_eq] using hAS_sum
  have hh_sum : Summable h := hh_swap_sum.prod_symm
  -- Step 4: `f (i, j) := ⟪S (b i), b' j⟫_ℂ * ⟪b' j, (S ∘L A) (b i)⟫_ℂ` is absolutely summable
  let f : ι × ι' → ℂ := fun p => ⟪S (b p.1), b' p.2⟫_ℂ * ⟪b' p.2, (S ∘L A) (b p.1)⟫_ℂ
  have hf_norm_sum : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
      ((hg_sum.add hh_sum).mul_left (1 / 2 : ℝ))
    change ‖⟪S (b p.1), b' p.2⟫_ℂ * ⟪b' p.2, (S ∘L A) (b p.1)⟫_ℂ‖ ≤
      1 / 2 * (‖⟪S (b p.1), b' p.2⟫_ℂ‖ ^ 2 + ‖⟪b' p.2, (S ∘L A) (b p.1)⟫_ℂ‖ ^ 2)
    rw [norm_mul]
    set a := ‖⟪S (b p.1), b' p.2⟫_ℂ‖
    set c := ‖⟪b' p.2, (S ∘L A) (b p.1)⟫_ℂ‖
    nlinarith [sq_nonneg (a - c)]
  have hf_sum : Summable f := hf_norm_sum.of_norm
  -- Step 5: Compute the two iterated sums of `f`
  refine ⟨∑' p, f p, ?_, ?_⟩
  · refine hf_sum.hasSum.prod_fiberwise fun i => ?_
    have hinner := b'.hasSum_inner_mul_inner (S (b i)) ((S ∘L A) (b i))
    have hval : ⟪S (b i), (S ∘L A) (b i)⟫_ℂ = ⟪b i, (ρ ∘L A) (b i)⟫_ℂ := by
      rw [hS_pos.inner_left_eq_inner_right]
      congr 1
      change S (S (A (b i))) = ρ (A (b i))
      rw [← hSS]
      rfl
    rwa [hval] at hinner
  · have hf_swap : HasSum (fun p : ι' × ι => f p.swap) (∑' p, f p) :=
      (Equiv.prodComm ι' ι).hasSum_iff.mpr hf_sum.hasSum
    refine hf_swap.prod_fiberwise fun j => ?_
    have hinner := b.hasSum_inner_mul_inner ((A.adjoint ∘L S) (b' j)) (S (b' j))
    have hfun : (fun i => ⟪(A.adjoint ∘L S) (b' j), b i⟫_ℂ * ⟪b i, S (b' j)⟫_ℂ) =
        fun i => f (i, j) := by
      ext i
      dsimp only [f, ContinuousLinearMap.comp_apply]
      rw [mul_comm, ContinuousLinearMap.adjoint_inner_left,
        hS_pos.inner_left_eq_inner_right (b i), hS_pos.inner_left_eq_inner_right (b' j)]
    have hval : ⟪(A.adjoint ∘L S) (b' j), S (b' j)⟫_ℂ = ⟪S (b' j), A (S (b' j))⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rwa [hfun, hval] at hinner

/-- **Square-root trace formula:** For a positive trace-class operator `ρ` and any bounded operator
`A`, `Tr(ρ A)` equals `∑_j ⟪√ρ (b' j), A (√ρ (b' j))⟫_ℂ` in any Hilbert basis `b'`. -/
theorem trace_comp_hasSum_sqrt {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (A : H →L[ℂ] H) (t : ℂ) :
    HasSum (fun i => ⟪b i, (ρ ∘L A) (b i)⟫_ℂ) t ↔
      HasSum (fun j => ⟪CFC.sqrt ρ (b' j), A (CFC.sqrt ρ (b' j))⟫_ℂ) t := by
  obtain ⟨t₀, h₁, h₂⟩ := trace_comp_hasSum_common b b' hρ hTr A
  constructor
  · intro ht
    rwa [ht.unique h₁]
  · intro ht
    rwa [ht.unique h₂]

/-- For a positive trace-class operator `ρ` and any bounded operator `A`, the trace series
`i ↦ ⟪b i, (ρ ∘L A) (b i)⟫_ℂ` is summable. -/
theorem trace_comp_summable {ι : Type*} (b : HilbertBasis ι ℂ H)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (A : H →L[ℂ] H) :
    Summable (fun i => ⟪b i, (ρ ∘L A) (b i)⟫_ℂ) :=
  let ⟨_, h₁, _⟩ := trace_comp_hasSum_common b b hρ hTr A
  h₁.summable

/-- **Basis independence of the infinite-dimensional Born-rule trace:** For any positive
trace-class operator `ρ`, any bounded operator `A`, and any two Hilbert bases `b` and `b'`, the
trace series `∑_i ⟪b i, (ρ ∘L A) (b i)⟫_ℂ` and `∑_j ⟪b' j, (ρ ∘L A) (b' j)⟫_ℂ` have the exact
same sum.

Writeup: Proposition 2, basis independence of the infinite-dimensional trace (§5). -/
theorem trace_comp_basis_independent {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (A : H →L[ℂ] H) (t : ℂ) :
    HasSum (fun i => ⟪b i, (ρ ∘L A) (b i)⟫_ℂ) t ↔
      HasSum (fun j => ⟪b' j, (ρ ∘L A) (b' j)⟫_ℂ) t := by
  have hTr' : Summable (fun j => ⟪b' j, ρ (b' j)⟫_ℂ) := by
    obtain ⟨_, _, h₂⟩ := trace_comp_hasSum_common b b' hρ hTr 1
    have hfun : (fun j => ⟪CFC.sqrt ρ (b' j), (1 : H →L[ℂ] H) (CFC.sqrt ρ (b' j))⟫_ℂ) =
        fun j => ⟪b' j, ρ (b' j)⟫_ℂ := by
      ext j
      rw [one_apply_eq_self, inner_pos_eq_norm_sqrt_sq hρ (b' j),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hfun] at h₂
    exact h₂.summable
  exact (trace_comp_hasSum_sqrt b b' hρ hTr A t).trans
    (trace_comp_hasSum_sqrt b' b' hρ hTr' A t).symm

/-- `tsum` form of basis independence for `Tr(ρ A)`. -/
theorem trace_comp_tsum_basis_independent {ι ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (A : H →L[ℂ] H) :
    ∑' i, ⟪b i, (ρ ∘L A) (b i)⟫_ℂ = ∑' j, ⟪b' j, (ρ ∘L A) (b' j)⟫_ℂ := by
  have hsum := (trace_comp_summable b hρ hTr A).hasSum
  exact (((trace_comp_basis_independent b b' hρ hTr A _).mp hsum).tsum_eq).symm

/-- **Positivity of the infinite-dimensional Born-rule trace:** If `ρ` is positive trace-class and
`E` is positive, and `Tr(ρ E) = r` for `r : ℝ`, then `0 ≤ r`.

Writeup: Proposition 2, nonnegativity of Tr(ρ E) for positive operators (§5). -/
theorem trace_pos_comp_pos_nonneg {ι : Type*} (b : HilbertBasis ι ℂ H)
    {ρ E : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (hTr : Summable (fun i => ⟪b i, ρ (b i)⟫_ℂ))
    (hE : E.IsPositive) {r : ℝ}
    (hSum : HasSum (fun i => ⟪b i, (ρ ∘L E) (b i)⟫_ℂ) (r : ℂ)) :
    0 ≤ r := by
  have hsqrt := (trace_comp_hasSum_sqrt b b hρ hTr E (r : ℂ)).mp hSum
  have hre := Complex.reCLM.hasSum hsqrt
  have hval : Complex.reCLM (r : ℂ) = r := Complex.ofReal_re r
  rw [hval] at hre
  exact hre.nonneg fun i => hE.re_inner_nonneg_right (CFC.sqrt ρ (b i))

end InfiniteDimTrace

/-! ### 2. Inclusions Between Finite-Dimensional, Arbitrary-Dimensional, and Operational Sets -/

section Inclusions

/-- Helper: continuous linear operator on `EuclideanSpace ℂ (Fin d)` associated to a matrix `M`. -/
private noncomputable def matrixToCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  M.toEuclideanLin.toContinuousLinearMap

private lemma matrixToCLM_zero (d : ℕ) : matrixToCLM (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext v i; simp [matrixToCLM]

private lemma matrixToCLM_one (d : ℕ) : matrixToCLM (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext v i; simp [matrixToCLM]

private lemma matrixToCLM_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by
  ext v i; simp [matrixToCLM]

private lemma matrixToCLM_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixToCLM (c • A) = c • matrixToCLM A := by
  ext v i; simp [matrixToCLM]

private lemma matrixToCLM_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin d) (Fin d) ℂ) :
    matrixToCLM (∑ a ∈ s, f a) = ∑ a ∈ s, matrixToCLM (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixToCLM_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, matrixToCLM_add, ih]

private lemma matrixToCLM_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixToCLM (A * B) = matrixToCLM A ∘L matrixToCLM B := by
  ext v i
  simp [matrixToCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma matrixToCLM_diag_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
      matrixToCLM M ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ = M i i := by
  rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply]
  change ⟪EuclideanSpace.single i (1 : ℂ), M.toEuclideanLin (EuclideanSpace.single i (1 : ℂ))⟫_ℂ =
    M i i
  rw [EuclideanSpace.inner_single_left]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Every `d`-dimensional quantum behaviour is realised in `S.QuantumSetArbDim`. -/
theorem quantumOfDim_subset_quantumArb (S : ContextualityScenario) (d : ℕ) :
    S.QuantumSetOfDim d ⊆ S.QuantumSetArbDim := by
  rintro p ⟨_, ρ, E, hρ_psd, hρ_tr, hρ_eq, hE_psd, hE_sum, hE_eq, hborn⟩
  refine ⟨EuclideanSpace ℂ (Fin d), inferInstance, inferInstance, inferInstance,
    Fin d, (EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis,
    fun x => matrixToCLM (ρ x), fun e => matrixToCLM (E e), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
      (Matrix.isPositive_toEuclideanLin_iff.mpr (hρ_psd x))
  · intro x
    have hsum := hasSum_fintype (fun i : Fin d =>
      ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
        matrixToCLM (ρ x) ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ)
    have htr : ∑ i : Fin d,
        ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
          matrixToCLM (ρ x) ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ = 1 := by
      simp_rw [matrixToCLM_diag_inner]
      exact hρ_tr x
    rwa [htr] at hsum
  · intro r
    calc ∑ x : Fin S.nP, (S.eqP r x : ℂ) • matrixToCLM (ρ x)
        = ∑ x : Fin S.nP, matrixToCLM ((S.eqP r x : ℂ) • ρ x) := by
          simp_rw [matrixToCLM_smul]
      _ = matrixToCLM (∑ x : Fin S.nP, (S.eqP r x : ℂ) • ρ x) := (matrixToCLM_sum _ _).symm
      _ = 0 := by rw [hρ_eq r, matrixToCLM_zero]
  · intro e
    exact (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
      (Matrix.isPositive_toEuclideanLin_iff.mpr (hE_psd e))
  · intro y
    calc ∑ b_out : Fin (S.o y), matrixToCLM (E ⟨y, b_out⟩)
        = matrixToCLM (∑ b_out : Fin (S.o y), E ⟨y, b_out⟩) := (matrixToCLM_sum _ _).symm
      _ = 1 := by rw [hE_sum y, matrixToCLM_one]
  · intro s
    calc ∑ e : S.EffectIdx, (S.eqM s e : ℂ) • matrixToCLM (E e)
        = ∑ e : S.EffectIdx, matrixToCLM ((S.eqM s e : ℂ) • E e) := by
          simp_rw [matrixToCLM_smul]
      _ = matrixToCLM (∑ e : S.EffectIdx, (S.eqM s e : ℂ) • E e) := (matrixToCLM_sum _ _).symm
      _ = 0 := by rw [hE_eq s, matrixToCLM_zero]
  · intro x e
    have hsum := hasSum_fintype (fun i : Fin d =>
      ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
        (matrixToCLM (ρ x) ∘L matrixToCLM (E e))
          ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ)
    have htr : ∑ i : Fin d,
        ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
          (matrixToCLM (ρ x) ∘L matrixToCLM (E e))
            ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ = (p x e : ℂ) := by
      have hmul : ∀ i : Fin d,
          ⟪(EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i,
            (matrixToCLM (ρ x) ∘L matrixToCLM (E e))
              ((EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis i)⟫_ℂ = (ρ x * E e) i i := by
        intro i
        rw [← matrixToCLM_mul, matrixToCLM_diag_inner]
      simp_rw [hmul]
      simpa only [Matrix.trace, Matrix.diag_apply] using (hborn x e).symm
    rwa [htr] at hsum

/-- Every finite-dimensional quantum behaviour is realised in `S.QuantumSetArbDim`.

Writeup: Proposition 2, inclusion Q ⊆ Q_∞ (§5). -/
theorem quantum_subset_quantumArb (S : ContextualityScenario) :
    S.QuantumSet ⊆ S.QuantumSetArbDim := by
  rintro p ⟨d, hp⟩
  exact quantumOfDim_subset_quantumArb S d hp

/-- Every single-qubit behaviour is realised in `S.QuantumSetArbDim`. -/
theorem qubit_subset_quantumArb (S : ContextualityScenario) :
    S.QubitSet ⊆ S.QuantumSetArbDim :=
  quantumOfDim_subset_quantumArb S 2

/-- Every arbitrary-dimensional quantum behaviour belongs to the operational polytope `C(𝕊)`.

Writeup: Proposition 2, inclusion Q_∞ ⊆ C (§5). -/
theorem quantumArb_subset_operational (S : ContextualityScenario) :
    S.QuantumSetArbDim ⊆ S.OperationalSet := by
  rintro p ⟨H, _, _, _, ι, b, ρ, E, hρ_pos, hρ_tr, hρ_eq, hE_pos, hE_sum, hE_eq, hborn⟩
  refine ⟨fun x e => ?_, fun x y => ?_, fun r e => ?_, fun s x => ?_⟩
  · exact trace_pos_comp_pos_nonneg b (hρ_pos x) (hρ_tr x).summable (hE_pos e) (hborn x e)
  · have hsum : HasSum
        (fun i => ∑ b_out : Fin (S.o y), ⟪b i, (ρ x ∘L E ⟨y, b_out⟩) (b i)⟫_ℂ)
        (∑ b_out : Fin (S.o y), (p x ⟨y, b_out⟩ : ℂ)) :=
      hasSum_sum fun b_out _ => hborn x ⟨y, b_out⟩
    have hfun : (fun i => ∑ b_out : Fin (S.o y), ⟪b i, (ρ x ∘L E ⟨y, b_out⟩) (b i)⟫_ℂ) =
        fun i => ⟪b i, ρ x (b i)⟫_ℂ := by
      ext i
      simp_rw [ContinuousLinearMap.comp_apply]
      calc ∑ b_out : Fin (S.o y), ⟪b i, ρ x (E ⟨y, b_out⟩ (b i))⟫_ℂ
          = ⟪b i, ∑ b_out : Fin (S.o y), ρ x (E ⟨y, b_out⟩ (b i))⟫_ℂ := by
            rw [inner_sum]
        _ = ⟪b i, ρ x (∑ b_out : Fin (S.o y), E ⟨y, b_out⟩ (b i))⟫_ℂ := by
            rw [map_sum]
        _ = ⟪b i, ρ x ((∑ b_out : Fin (S.o y), E ⟨y, b_out⟩) (b i))⟫_ℂ := by
            rw [FunLike.coe_sum, Finset.sum_apply]
        _ = ⟪b i, ρ x (b i)⟫_ℂ := by
            rw [hE_sum y, one_apply_eq_self]
    rw [hfun] at hsum
    have hC : (∑ b_out : Fin (S.o y), (p x ⟨y, b_out⟩ : ℂ)) = 1 := hsum.unique (hρ_tr x)
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using hC
  · have hsum : HasSum
        (fun i => ∑ x : Fin S.nP, (S.eqP r x : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ)
        (∑ x : Fin S.nP, (S.eqP r x : ℂ) * (p x e : ℂ)) :=
      hasSum_sum fun x _ => (hborn x e).mul_left (S.eqP r x : ℂ)
    have hfun : (fun i => ∑ x : Fin S.nP, (S.eqP r x : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ) =
        fun _ => (0 : ℂ) := by
      ext i
      calc ∑ x : Fin S.nP, (S.eqP r x : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ
          = ∑ x : Fin S.nP, ⟪b i, ((S.eqP r x : ℂ) • ρ x) (E e (b i))⟫_ℂ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
              inner_smul_right]
        _ = ⟪b i, ∑ x : Fin S.nP, ((S.eqP r x : ℂ) • ρ x) (E e (b i))⟫_ℂ := by
            rw [inner_sum]
        _ = ⟪b i, (∑ x : Fin S.nP, (S.eqP r x : ℂ) • ρ x) (E e (b i))⟫_ℂ := by
            rw [FunLike.coe_sum, Finset.sum_apply]
        _ = 0 := by
            rw [hρ_eq r]
            simp
    rw [hfun] at hsum
    have hC : (∑ x : Fin S.nP, (S.eqP r x : ℂ) * (p x e : ℂ)) = 0 := hsum.unique hasSum_zero
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using hC
  · have hsum : HasSum
        (fun i => ∑ e : S.EffectIdx, (S.eqM s e : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ)
        (∑ e : S.EffectIdx, (S.eqM s e : ℂ) * (p x e : ℂ)) :=
      hasSum_sum fun e _ => (hborn x e).mul_left (S.eqM s e : ℂ)
    have hfun : (fun i => ∑ e : S.EffectIdx, (S.eqM s e : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ) =
        fun _ => (0 : ℂ) := by
      ext i
      calc ∑ e : S.EffectIdx, (S.eqM s e : ℂ) * ⟪b i, (ρ x ∘L E e) (b i)⟫_ℂ
          = ∑ e : S.EffectIdx, ⟪b i, ρ x (((S.eqM s e : ℂ) • E e) (b i))⟫_ℂ := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
              map_smul, inner_smul_right]
        _ = ⟪b i, ∑ e : S.EffectIdx, ρ x (((S.eqM s e : ℂ) • E e) (b i))⟫_ℂ := by
            rw [inner_sum]
        _ = ⟪b i, ρ x (∑ e : S.EffectIdx, ((S.eqM s e : ℂ) • E e) (b i))⟫_ℂ := by
            rw [map_sum]
        _ = ⟪b i, ρ x ((∑ e : S.EffectIdx, (S.eqM s e : ℂ) • E e) (b i))⟫_ℂ := by
            rw [FunLike.coe_sum, Finset.sum_apply]
        _ = 0 := by
            rw [hE_eq s]
            simp
    rw [hfun] at hsum
    have hC : (∑ e : S.EffectIdx, (S.eqM s e : ℂ) * (p x e : ℂ)) = 0 := hsum.unique hasSum_zero
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using hC

end Inclusions

/-! ### 3. Theorem 1 for Arbitrary-Dimensional Complex Hilbert Spaces -/

section MainTheoremArbDim

/-- **Theorem 1 for Arbitrary-Dimensional Hilbert Spaces:**
`S.QuantumSetArbDim = S.NoncontextualSet` if and only if `S.XiM = ∅`, or `S.SigmaP` is a
geometric simplex, or `S.XiM` is a geometric simplex.

Writeup: Theorem 1, arbitrary-dimensional Hilbert space equivalence (§1, §5). -/
theorem quantumArb_eq_nc_iff (S : ContextualityScenario) :
    S.QuantumSetArbDim = S.NoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  constructor
  · intro hEq
    exact (qubit_subset_nc_iff S).mp ((qubit_subset_quantumArb S).trans hEq.subset)
  · intro h
    have hNC := (nc_eq_operational_iff S).mpr h
    exact Set.Subset.antisymm
      ((quantumArb_subset_operational S).trans hNC.symm.subset)
      ((nc_subset_quantum S).trans (quantum_subset_quantumArb S))

/-- Subset form of Theorem 1 for arbitrary-dimensional Hilbert spaces. -/
theorem quantumArb_subset_nc_iff (S : ContextualityScenario) :
    S.QuantumSetArbDim ⊆ S.NoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  constructor
  · intro hSub
    exact (qubit_subset_nc_iff S).mp ((qubit_subset_quantumArb S).trans hSub)
  · intro h
    exact ((quantumArb_eq_nc_iff S).mpr h).subset

end MainTheoremArbDim

/-! ### 4. Non-Vacuity Control on `ℓ²(ℕ)` with an Infinite-Rank Density Operator -/

section InfiniteDimControl

/-- The complex Hilbert space `ℓ²(ℕ)` is genuinely infinite-dimensional. -/
theorem not_finiteDimensional_l2Nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro hfin
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hfinNat : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- Bounded nonnegative diagonal operator `(T x)_n = w_n x_n` on `ℓ²(ℕ)`. -/
private noncomputable def l2DiagOp (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n)
    (C : ℝ) (hC : 0 ≤ C) (hw_le : ∀ n, w n ≤ C) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  let hmem : ∀ x : lp (fun _ : ℕ => ℂ) 2, Memℓp (fun n => (w n : ℂ) * x n) 2 := fun x => by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (fun n => ?_) ((x.2.summable hp).mul_left (C ^ (2 : ENNReal).toReal))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n)]
    calc (w n * ‖x n‖) ^ (2 : ENNReal).toReal
        ≤ (C * ‖x n‖) ^ (2 : ENNReal).toReal :=
          Real.rpow_le_rpow (mul_nonneg (hw_nn n) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hw_le n) (norm_nonneg _)) hp.le
      _ = C ^ (2 : ENNReal).toReal * ‖x n‖ ^ (2 : ENNReal).toReal :=
          Real.mul_rpow hC (norm_nonneg _)
  let L : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    { toFun := fun x => ⟨fun n => (w n : ℂ) * x n, hmem x⟩
      map_add' := fun x y => by
        ext n
        change (w n : ℂ) * (x n + y n) = (w n : ℂ) * x n + (w n : ℂ) * y n
        ring
      map_smul' := fun c x => by
        ext n
        change (w n : ℂ) * (c * x n) = c * ((w n : ℂ) * x n)
        ring }
  LinearMap.mkContinuous L C fun x => by
    have hmono : ‖L x‖ ≤ ‖(C : ℂ) • x‖ := by
      refine lp.norm_mono (by norm_num) fun n => ?_
      change ‖(w n : ℂ) * x n‖ ≤ ‖(C : ℂ) * x n‖
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw_nn n), abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hw_le n) (norm_nonneg _)
    have hsmul : ‖(C : ℂ) • x‖ = C * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
    exact hmono.trans_eq hsmul

private lemma l2DiagOp_apply (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n)
    (C : ℝ) (hC : 0 ≤ C) (hw_le : ∀ n, w n ≤ C) (x : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    (l2DiagOp w hw_nn C hC hw_le x) n = (w n : ℂ) * x n :=
  rfl

private lemma l2DiagOp_isPositive (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n)
    (C : ℝ) (hC : 0 ≤ C) (hw_le : ∀ n, w n ≤ C) :
    (l2DiagOp w hw_nn C hC hw_le).IsPositive := by
  let T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := l2DiagOp w hw_nn C hC hw_le
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h1 := lp.hasSum_inner (𝕜 := ℂ) (T x) y
    have h2 := lp.hasSum_inner (𝕜 := ℂ) x (T y)
    have hfun : (fun n => ⟪(T x) n, y n⟫_ℂ) = fun n => ⟪x n, (T y) n⟫_ℂ := by
      ext n
      change ⟪(w n : ℂ) * x n, y n⟫_ℂ = ⟪x n, (w n : ℂ) * y n⟫_ℂ
      simp [RCLike.inner_apply, Complex.conj_ofReal]
      ring
    rw [hfun] at h1
    exact h1.unique h2
  · change 0 ≤ (⟪T x, x⟫_ℂ).re
    have hre := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (T x) x)
    have hval : Complex.reCLM ⟪T x, x⟫_ℂ = (⟪T x, x⟫_ℂ).re := rfl
    rw [hval] at hre
    refine hre.nonneg fun n => ?_
    change 0 ≤ (⟪(w n : ℂ) * x n, x n⟫_ℂ).re
    have heq : ⟪(w n : ℂ) * x n, x n⟫_ℂ = ((w n * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hsq : x n * (starRingEnd ℂ) (x n) = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc x n * ((w n : ℂ) * (starRingEnd ℂ) (x n))
          = (w n : ℂ) * (x n * (starRingEnd ℂ) (x n)) := by ring
        _ = (w n : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = ((w n * ‖x n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.ofReal_re]
    exact mul_nonneg (hw_nn n) (sq_nonneg _)

/-- Concrete single-preparation, single-binary-measurement scenario with no operational
equivalences, used as the non-vacuity control for `QuantumSetArbDim`. -/
def binaryControlScenario : ContextualityScenario where
  nP := 1
  hnP := by norm_num
  nM := 1
  hnM := by norm_num
  o := fun _ => 2
  ho := fun _ => by norm_num
  rP := 0
  eqP := fun r => Fin.elim0 r
  heqP := fun r => Fin.elim0 r
  rM := 0
  eqM := fun s => Fin.elim0 s

/-- Preparation index `0` of `binaryControlScenario`. -/
abbrev bcP0 : Fin binaryControlScenario.nP := ⟨0, by decide⟩

/-- Outcome `0` effect of `binaryControlScenario`. -/
abbrev bcE0 : binaryControlScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- Outcome `1` effect of `binaryControlScenario`. -/
abbrev bcE1 : binaryControlScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- **Non-vacuity control on an infinite-dimensional Hilbert space:**
On `H = ℓ²(ℕ)` (which satisfies `¬ FiniteDimensional ℂ H`), the explicit injective infinite-rank
trace-1 density operator `ρ = ∑_{n=0}^∞ 2^{-(n+1)} |e_n⟩⟨e_n|` (with
`¬ FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap)`) and the nontrivial binary POVM `(E₀, E₁)`
(projection onto `n = 0` and its orthogonal complement) realise the fair coin-flip behaviour
`p(0 | 0, 0) = p(1 | 0, 0) = 1/2` via the Born rule in `binaryControlScenario.QuantumSetArbDim`.

Writeup: §7, control 4 (injective infinite-rank density operator on l²(ℕ)). -/
theorem infinite_dim_hilbert_control :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) ∧
    ∃ (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2))
      (ρ : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (E₀ E₁ : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (p : binaryControlScenario.Behavior),
      ρ.IsPositive ∧
      HasSum (fun n => ⟪b n, ρ (b n)⟫_ℂ) 1 ∧
      Function.Injective ρ ∧
      ¬ FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap) ∧
      E₀.IsPositive ∧ E₁.IsPositive ∧ E₀ + E₁ = 1 ∧ E₀ ≠ 0 ∧ E₁ ≠ 0 ∧
      HasSum (fun n => ⟪b n, (ρ ∘L E₀) (b n)⟫_ℂ) (p bcP0 bcE0 : ℂ) ∧
      HasSum (fun n => ⟪b n, (ρ ∘L E₁) (b n)⟫_ℂ) (p bcP0 bcE1 : ℂ) ∧
      p bcP0 bcE0 = 1 / 2 ∧ p bcP0 bcE1 = 1 / 2 ∧
      p ∈ binaryControlScenario.QuantumSetArbDim := by
  refine ⟨not_finiteDimensional_l2Nat, ?_⟩
  let H := lp (fun _ : ℕ => ℂ) 2
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  have hb_eq : ∀ n : ℕ, b n = lp.single 2 n (1 : ℂ) := fun n => by
    rw [← b.repr_symm_single]; rfl
  let wρ : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ (n + 1)
  have hwρ_nn : ∀ n, 0 ≤ wρ n := fun n => by positivity
  have hwρ_le : ∀ n, wρ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  let ρ : H →L[ℂ] H := l2DiagOp wρ hwρ_nn 1 (by norm_num) hwρ_le
  let w₀ : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hw₀_nn : ∀ n, 0 ≤ w₀ n := fun n => by dsimp [w₀]; split_ifs <;> norm_num
  have hw₀_le : ∀ n, w₀ n ≤ 1 := fun n => by dsimp [w₀]; split_ifs <;> norm_num
  let E₀ : H →L[ℂ] H := l2DiagOp w₀ hw₀_nn 1 (by norm_num) hw₀_le
  let w₁ : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have hw₁_nn : ∀ n, 0 ≤ w₁ n := fun n => by dsimp [w₁]; split_ifs <;> norm_num
  have hw₁_le : ∀ n, w₁ n ≤ 1 := fun n => by dsimp [w₁]; split_ifs <;> norm_num
  let E₁ : H →L[ℂ] H := l2DiagOp w₁ hw₁_nn 1 (by norm_num) hw₁_le
  let p : binaryControlScenario.Behavior := fun _ _ => 1 / 2
  have hdiag_inner : ∀ (w : ℕ → ℝ) (hnn : ∀ n, 0 ≤ w n) (hle : ∀ n, w n ≤ 1) (n : ℕ),
      ⟪b n, l2DiagOp w hnn 1 (by norm_num) hle (b n)⟫_ℂ = (w n : ℂ) := by
    intro w hnn hle n
    rw [hb_eq n, lp.inner_single_left, l2DiagOp_apply, lp.single_apply_self]
    simp
  have hρ_tr : HasSum (fun n => ⟪b n, ρ (b n)⟫_ℂ) 1 := by
    have hgeom : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) ((1 - (2 : ℝ)⁻¹)⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hreal : HasSum wρ 1 := by
      have hmul := hgeom.mul_left (2 : ℝ)⁻¹
      have hfun : (fun n : ℕ => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) = wρ := by
        ext n; dsimp [wρ]; rw [pow_succ']
      have hval : (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 := by norm_num
      rwa [hfun, hval] at hmul
    have hC := Complex.ofRealCLM.hasSum hreal
    have hfun : (fun n : ℕ => Complex.ofRealCLM (wρ n)) = fun n => ⟪b n, ρ (b n)⟫_ℂ := by
      ext n
      exact (hdiag_inner wρ hwρ_nn hwρ_le n).symm
    have hval : Complex.ofRealCLM 1 = (1 : ℂ) := Complex.ofReal_one
    rwa [hfun, hval] at hC
  have hρ_inj : Function.Injective ρ := by
    intro x y hxy
    ext n
    have hcoord := congr_arg (fun v : H => v n) hxy
    change (wρ n : ℂ) * x n = (wρ n : ℂ) * y n at hcoord
    have hpos : (0 : ℝ) < wρ n := by dsimp [wρ]; positivity
    have hne : (wρ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    exact mul_left_cancel₀ hne hcoord
  have hρ_inf_rank : ¬ FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap) := by
    intro hfin
    have : FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap) := hfin
    have hfinH : FiniteDimensional ℂ H :=
      Module.Finite.equiv (LinearEquiv.ofInjective ρ.toLinearMap hρ_inj).symm
    exact not_finiteDimensional_l2Nat hfinH
  have hE_sum : E₀ + E₁ = 1 := by
    ext x n
    change (w₀ n : ℂ) * x n + (w₁ n : ℂ) * x n = x n
    dsimp [w₀, w₁]
    split_ifs <;> simp
  have hE₀_ne : E₀ ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun T : H →L[ℂ] H => (T (b 0)) 0) h0
    rw [hb_eq 0, l2DiagOp_apply, lp.single_apply_self] at hcoord
    simp [w₀] at hcoord
  have hE₁_ne : E₁ ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun T : H →L[ℂ] H => (T (b 1)) 1) h0
    rw [hb_eq 1, l2DiagOp_apply, lp.single_apply_self] at hcoord
    simp [w₁] at hcoord
  have hborn₀ : HasSum (fun n => ⟪b n, (ρ ∘L E₀) (b n)⟫_ℂ) ((1 / 2 : ℝ) : ℂ) := by
    have hfun : (fun n : ℕ => ⟪b n, (ρ ∘L E₀) (b n)⟫_ℂ) =
        fun n => if n = 0 then ((1 / 2 : ℝ) : ℂ) else 0 := by
      ext n
      rw [hb_eq n, ContinuousLinearMap.comp_apply, lp.inner_single_left,
        l2DiagOp_apply, l2DiagOp_apply, lp.single_apply_self]
      dsimp [wρ, w₀]
      split_ifs with hn
      · subst hn; norm_num
      · simp
    rw [hfun]
    exact hasSum_ite_eq 0 ((1 / 2 : ℝ) : ℂ)
  have hborn₁ : HasSum (fun n => ⟪b n, (ρ ∘L E₁) (b n)⟫_ℂ) ((1 / 2 : ℝ) : ℂ) := by
    have hsub := hρ_tr.sub hborn₀
    have hfun : (fun n : ℕ => ⟪b n, ρ (b n)⟫_ℂ - ⟪b n, (ρ ∘L E₀) (b n)⟫_ℂ) =
        fun n => ⟪b n, (ρ ∘L E₁) (b n)⟫_ℂ := by
      ext n
      have hE₁_eq : E₁ = 1 - E₀ := eq_sub_of_add_eq' hE_sum
      rw [hE₁_eq]
      simp [ContinuousLinearMap.comp_apply, inner_sub_right]
    have hval : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rwa [hfun, hval] at hsub
  refine ⟨b, ρ, E₀, E₁, p,
    l2DiagOp_isPositive wρ hwρ_nn 1 (by norm_num) hwρ_le,
    hρ_tr, hρ_inj, hρ_inf_rank,
    l2DiagOp_isPositive w₀ hw₀_nn 1 (by norm_num) hw₀_le,
    l2DiagOp_isPositive w₁ hw₁_nn 1 (by norm_num) hw₁_le,
    hE_sum, hE₀_ne, hE₁_ne, hborn₀, hborn₁, rfl, rfl, ?_⟩
  let E : binaryControlScenario.EffectIdx → (H →L[ℂ] H) :=
    fun e => if e.2.val = 0 then E₀ else E₁
  refine ⟨H, inferInstance, inferInstance, inferInstance, ℕ, b,
    fun _ => ρ, E,
    fun _ => l2DiagOp_isPositive wρ hwρ_nn 1 (by norm_num) hwρ_le,
    fun _ => hρ_tr,
    fun r => Fin.elim0 r,
    fun e => by
      dsimp [E]
      split_ifs
      · exact l2DiagOp_isPositive w₀ hw₀_nn 1 (by norm_num) hw₀_le
      · exact l2DiagOp_isPositive w₁ hw₁_nn 1 (by norm_num) hw₁_le,
    fun y => by
      have hy : y = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.isLt))
      subst hy
      change ∑ b_out : Fin 2, E ⟨⟨0, by decide⟩, b_out⟩ = 1
      rw [Fin.sum_univ_two]
      simpa [E] using hE_sum,
    fun s => Fin.elim0 s,
    fun _ e => by
      rcases e with ⟨y, b_out⟩
      have hy : y = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.isLt))
      subst hy
      rcases b_out with ⟨k, hk⟩
      have hk2 : k = 0 ∨ k = 1 := by
        change k < 2 at hk
        omega
      rcases hk2 with rfl | rfl
      · simpa [E, p] using hborn₀
      · simpa [E, p] using hborn₁⟩

end InfiniteDimControl

end Contextuality
