module

public import Contextuality.Scenario.COPEDefs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# P43-T4: Quantum Realisability via Clifford Spinors and End-to-End Controls

Formalises the quantum realisability of spherical COPE matrices (Step 5 of `problems/problem43/proof.md`)
together with the three concrete end-to-end controls for OpenContexts Problem #43:

1. **Jordan–Wigner Clifford spinors (`cliffordGamma`, `exists_clifford_anticommuting`):**
   for every `k ≥ 1`, constructs `2k + 1` Hermitian, traceless, anticommuting unitary matrices
   `γ_i ∈ M_{2^k}(ℂ)` satisfying `γ_i γ_j + γ_j γ_i = 2 δ_{ij} I`.
2. **Spherical COPE quantum realisability (`clifford_quantum_realisable`):**
   every full-rank binary spherical COPE matrix `C_{(k,x), j} = (1 + (-1)^k s (a_x · v_j)) / 2`
   (`d ≥ 1`, `‖v_j‖₂ = ‖a_x‖₂ = 1`, `0 < s ≤ 1`) satisfies `C.IsQuantumRealisable` in dimension
   `2 ^ max 1 (d / 2)`.
3. **Control 1 (`rational_d4_fragment_control`):**
   exact rational `d = 4`, `nP = 6`, `nM = 6`, `s = 1/20` COPE matrix on `S³` has `rank = 5`,
   `C.entry ∈ C.NoncontextualClass`, `dNC = 0`, and `IsQuantumRealisable`.
4. **Control 2 (`chsh_square_contextual_control`):**
   explicit 4-preparation, 2-binary-measurement COPE matrix has `rank = 3` and
   `1 / 4 ≤ dNC` (in particular `0 < dNC`), confirming `dNC` genuinely certifies contextuality.
5. **Control 3 (`qubit_clifford_d3_control`):**
   at `k = 1`, `cliffordGamma 1` equals the `2 × 2` Pauli matrices `σ_x, σ_y, σ_z`, giving an
   explicit `IsQuantumRealisable` witness on `ℂ²` for the `d = 3` Bloch-ball octahedron (`s = 1/2`)
   with exact Born probabilities `1/2 ± 1/4` and `1/2`.
-/

@[expose] public section

noncomputable section

namespace Contextuality

open scoped BigOperators ComplexOrder Kronecker Matrix

/-! ### Part 1: Pauli Matrices and Jordan–Wigner Clifford Spinors -/

section CliffordSpinors

/-- Pauli matrix `σ_x = !![0, 1; 1, 0]` on `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y = !![0, -I; I, 0]` on `ℂ²`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ_z = !![1, 0; 0, -1]` on `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

private lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

private lemma pauliX_trace : pauliX.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliX]

private lemma pauliY_trace : pauliY.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliY]

private lemma pauliZ_trace : pauliZ.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliZ]

private lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliX_anticomm_Y : pauliX * pauliY + pauliY * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY]

private lemma pauliX_anticomm_Z : pauliX * pauliZ + pauliZ * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]

private lemma pauliY_anticomm_Z : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ]

/-- Equivalence `Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))` used in the Jordan–Wigner step. -/
def jwEquiv (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ']))

private lemma jwEquiv_zero_symm (i : Fin (2 ^ 1)) : (jwEquiv 0).symm i = (i, 0) := by
  apply (jwEquiv 0).injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

private lemma trace_reindex_self {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (M : Matrix m m R) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private lemma isHermitian_reindex_self {m n : Type*} (e : m ≃ n) {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : (Matrix.reindex e e M).IsHermitian := by
  change (Matrix.reindex e e M)ᴴ = Matrix.reindex e e M
  rw [Matrix.conjTranspose_reindex, hM.eq]

private lemma isHermitian_kronecker {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

/-- Jordan–Wigner recursive construction of `2k + 1` Hermitian anticommuting involutions in
`Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ`:
- at `k = 0`: `γ_0 = 1`;
- at `k + 1`: `σ_x ⊗ I`, `σ_y ⊗ I`, and `σ_z ⊗ γ_i` (`0 ≤ i < 2k + 1`).

For every `k ≥ 1`, all `2k + 1` matrices are additionally traceless; at `k = 1`, they equal
`pauliX`, `pauliY`, `pauliZ` on the nose. -/
def cliffordGamma : (k : ℕ) → Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  | 0, _ => 1
  | k + 1, idx =>
      let e := jwEquiv k
      if idx.val = 0 then
        Matrix.reindex e e (pauliX ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ))
      else if idx.val = 1 then
        Matrix.reindex e e (pauliY ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ))
      else
        Matrix.reindex e e (pauliZ ⊗ₖ cliffordGamma k ⟨idx.val - 2, by omega⟩)

/-- Every Jordan–Wigner Clifford matrix `cliffordGamma k i` is Hermitian. -/
theorem cliffordGamma_isHermitian (k : ℕ) (i : Fin (2 * k + 1)) :
    (cliffordGamma k i).IsHermitian := by
  induction k with
  | zero =>
    simp [cliffordGamma]
  | succ k ih =>
    unfold cliffordGamma
    split_ifs
    · exact isHermitian_reindex_self _ (isHermitian_kronecker pauliX_isHermitian Matrix.isHermitian_one)
    · exact isHermitian_reindex_self _ (isHermitian_kronecker pauliY_isHermitian Matrix.isHermitian_one)
    · exact isHermitian_reindex_self _ (isHermitian_kronecker pauliZ_isHermitian (ih _))

/-- For every `k ≥ 1`, every Jordan–Wigner Clifford matrix `cliffordGamma k i` is traceless. -/
theorem cliffordGamma_trace (k : ℕ) (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (cliffordGamma k i).trace = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold cliffordGamma
  split_ifs
  · rw [trace_reindex_self, Matrix.trace_kronecker, pauliX_trace, zero_mul]
  · rw [trace_reindex_self, Matrix.trace_kronecker, pauliY_trace, zero_mul]
  · rw [trace_reindex_self, Matrix.trace_kronecker, pauliZ_trace, zero_mul]

/-- The Jordan–Wigner matrices obey the Clifford anticommutation relations
`γ_i γ_j + γ_j γ_i = 2 δ_{ij} I`. -/
theorem cliffordGamma_anticomm (k : ℕ) (i j : Fin (2 * k + 1)) :
    cliffordGamma k i * cliffordGamma k j + cliffordGamma k j * cliffordGamma k i =
      if i = j then (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0 := by
  induction k with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [cliffordGamma, two_smul]
  | succ k ih =>
    let e := jwEquiv k
    let φ := Matrix.reindexAlgEquiv ℂ ℂ e
    have hre : ∀ M : Matrix (Fin 2 × Fin (2 ^ k)) (Fin 2 × Fin (2 ^ k)) ℂ,
        Matrix.reindex e e M = φ M := fun _ => rfl
    have hmul : ∀ A B : Matrix (Fin 2 × Fin (2 ^ k)) (Fin 2 × Fin (2 ^ k)) ℂ,
        Matrix.reindex e e A * Matrix.reindex e e B + Matrix.reindex e e B * Matrix.reindex e e A =
          Matrix.reindex e e (A * B + B * A) := fun A B => by
      simp only [hre, ← map_mul, ← map_add]
    have hzero : Matrix.reindex e e (0 : Matrix (Fin 2 × Fin (2 ^ k)) (Fin 2 × Fin (2 ^ k)) ℂ) = 0 := by
      simp [hre]
    have hone : Matrix.reindex e e ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) = 1 := by
      rw [Matrix.one_kronecker_one, hre, map_one]
    have htwo : Matrix.reindex e e ((2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ))) =
        (2 : ℂ) • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ) := by
      rw [hre, map_smul, ← hre, hone]
    have hval0 : ∀ (idx : Fin (2 * (k + 1) + 1)), idx.val = 0 →
        cliffordGamma (k + 1) idx = Matrix.reindex e e (pauliX ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) := by
      intro idx h; simp [cliffordGamma, h, e]
    have hval1 : ∀ (idx : Fin (2 * (k + 1) + 1)), idx.val = 1 →
        cliffordGamma (k + 1) idx = Matrix.reindex e e (pauliY ⊗ₖ (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) := by
      intro idx h; simp [cliffordGamma, h, e]
    have hval2 : ∀ (idx : Fin (2 * (k + 1) + 1)), idx.val ≠ 0 → idx.val ≠ 1 →
        cliffordGamma (k + 1) idx =
          Matrix.reindex e e (pauliZ ⊗ₖ cliffordGamma k ⟨idx.val - 2, by omega⟩) := by
      intro idx h0 h1; simp [cliffordGamma, h0, h1, e]
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hij, ↓reduceIte]
        rw [hval0 j hj0, hmul, ← Matrix.mul_kronecker_mul,
          pauliX_mul_self, Matrix.one_mul, ← two_smul ℂ]
        exact htwo
      · by_cases hj1 : j.val = 1
        · have hij : i ≠ j := fun h => by omega
          simp only [hij, ↓reduceIte]
          rw [hval0 i hi0, hval1 j hj1, hmul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.add_kronecker,
            pauliX_anticomm_Y, Matrix.zero_kronecker, hzero]
        · have hij : i ≠ j := fun h => by omega
          simp only [hij, ↓reduceIte]
          rw [hval0 i hi0, hval2 j hj0 hj1, hmul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker,
            pauliX_anticomm_Z, Matrix.zero_kronecker, hzero]
    · by_cases hi1 : i.val = 1
      · by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => by omega
          simp only [hij, ↓reduceIte]
          rw [hval1 i hi1, hval0 j hj0, hmul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.add_kronecker,
            add_comm (pauliY * pauliX), pauliX_anticomm_Y, Matrix.zero_kronecker, hzero]
        · by_cases hj1 : j.val = 1
          · have hij : i = j := Fin.ext (by omega)
            simp only [hij, ↓reduceIte]
            rw [hval1 j hj1, hmul, ← Matrix.mul_kronecker_mul,
              pauliY_mul_self, Matrix.one_mul, ← two_smul ℂ]
            exact htwo
          · have hij : i ≠ j := fun h => by omega
            simp only [hij, ↓reduceIte]
            rw [hval1 i hi1, hval2 j hj0 hj1, hmul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker,
              pauliY_anticomm_Z, Matrix.zero_kronecker, hzero]
      · by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => by omega
          simp only [hij, ↓reduceIte]
          rw [hval2 i hi0 hi1, hval0 j hj0, hmul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.add_kronecker,
            add_comm (pauliZ * pauliX), pauliX_anticomm_Z, Matrix.zero_kronecker, hzero]
        · by_cases hj1 : j.val = 1
          · have hij : i ≠ j := fun h => by omega
            simp only [hij, ↓reduceIte]
            rw [hval2 i hi0 hi1, hval1 j hj1, hmul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.add_kronecker,
              add_comm (pauliZ * pauliY), pauliY_anticomm_Z, Matrix.zero_kronecker, hzero]
          · rw [hval2 i hi0 hi1, hval2 j hj0 hj1, hmul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, pauliZ_mul_self, ← Matrix.kronecker_add, ih]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, Matrix.kronecker_smul]
              exact htwo
            · have hne : (⟨i.val - 2, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨j.val - 2, by omega⟩ := by
                intro h
                apply hij
                exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
              simp only [hij, hne, ↓reduceIte, Matrix.kronecker_zero, hzero]

/-- **Jordan–Wigner Clifford Spinor Existence:** for every `k ≥ 1`, there exist `2k + 1`
Hermitian, traceless, anticommuting unitary matrices in `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ`. -/
theorem exists_clifford_anticommuting (k : ℕ) (hk : 1 ≤ k) :
    ∃ (γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ),
      (∀ i, (γ i).IsHermitian) ∧
      (∀ i, (γ i).trace = 0) ∧
      (∀ i j, γ i * γ j + γ j * γ i =
        if i = j then (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0) :=
  ⟨cliffordGamma k, cliffordGamma_isHermitian k, cliffordGamma_trace k hk, cliffordGamma_anticomm k⟩

/-- At `k = 1`, the three Jordan–Wigner Clifford matrices equal the `2 × 2` Pauli matrices
`pauliX`, `pauliY`, and `pauliZ`. -/
theorem cliffordGamma_one_eq_pauli :
    cliffordGamma 1 0 = pauliX ∧ cliffordGamma 1 1 = pauliY ∧ cliffordGamma 1 2 = pauliZ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [cliffordGamma, Fin.val_zero, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [jwEquiv_zero_symm i, jwEquiv_zero_symm j]
    simp
  · ext i j
    simp only [cliffordGamma, Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [jwEquiv_zero_symm i, jwEquiv_zero_symm j]
    simp
  · ext i j
    simp only [cliffordGamma, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [jwEquiv_zero_symm i, jwEquiv_zero_symm j]
    simp

end CliffordSpinors

/-! ### Part 2: Quantum Realisability of Spherical COPE Matrices -/

section CliffordQuantumRealisable

private lemma clifford_trace_mul {k : ℕ} {γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hanti : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0)
    (i j : Fin (2 * k + 1)) :
    (γ i * γ j).trace = if i = j then (2 ^ k : ℂ) else 0 := by
  have h2 : (2 : ℂ) * (γ i * γ j).trace = (γ i * γ j + γ j * γ i).trace := by
    rw [Matrix.trace_add, Matrix.trace_mul_comm (γ j) (γ i)]
    ring
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [hanti i i] at h2
    simp only [↓reduceIte, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul] at h2
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2
  · simp only [hij, ↓reduceIte]
    rw [hanti i j] at h2
    simp only [hij, ↓reduceIte, Matrix.trace_zero] at h2
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa using h2)

/-- Linear combination `∑ i : Fin d, (u i : ℂ) • γ i` of Clifford spinors. -/
private def cliffordComb {d k : ℕ} (hdk : d ≤ 2 * k + 1)
    (γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (u : Fin d → ℝ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  ∑ i : Fin d, (u i : ℂ) • γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩

private lemma cliffordComb_isHermitian {d k : ℕ} (hdk : d ≤ 2 * k + 1)
    {γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hherm : ∀ i, (γ i).IsHermitian) (u : Fin d → ℝ) :
    (cliffordComb hdk γ u).IsHermitian := by
  change (cliffordComb hdk γ u)ᴴ = cliffordComb hdk γ u
  simp only [cliffordComb, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hherm _).eq]

private lemma cliffordComb_mul_self {d k : ℕ} (hdk : d ≤ 2 * k + 1)
    {γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hanti : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0)
    (u : Fin d → ℝ) (hu : ∑ i, (u i) ^ 2 = 1) :
    cliffordComb hdk γ u * cliffordComb hdk γ u = 1 := by
  set G := cliffordComb hdk γ u
  have h2G : (2 : ℂ) • (G * G) = (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
    rw [two_smul ℂ (G * G)]
    have hexpand : G * G =
        ∑ i : Fin d, ∑ j : Fin d,
          ((u i : ℂ) * (u j : ℂ)) •
            (γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ * γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩) := by
      dsimp only [G, cliffordComb]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hswap : G * G =
        ∑ i : Fin d, ∑ j : Fin d,
          ((u i : ℂ) * (u j : ℂ)) •
            (γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ * γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩) := by
      calc G * G
          = ∑ i : Fin d, ∑ j : Fin d,
              ((u i : ℂ) * (u j : ℂ)) •
                (γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ * γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩) := hexpand
        _ = ∑ j : Fin d, ∑ i : Fin d,
              ((u i : ℂ) * (u j : ℂ)) •
                (γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ * γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩) :=
              Finset.sum_comm
        _ = ∑ i : Fin d, ∑ j : Fin d,
              ((u i : ℂ) * (u j : ℂ)) •
                (γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ * γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_comm (u j : ℂ) (u i : ℂ)]
    calc G * G + G * G
        = (∑ i : Fin d, ∑ j : Fin d,
            ((u i : ℂ) * (u j : ℂ)) •
              (γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ * γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩)) +
          (∑ i : Fin d, ∑ j : Fin d,
            ((u i : ℂ) * (u j : ℂ)) •
              (γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ * γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩)) := by
            conv_lhs => arg 1; rw [hexpand]
            conv_lhs => arg 2; rw [hswap]
      _ = ∑ i : Fin d, (((u i : ℂ) ^ 2) * (2 : ℂ)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            have hterm : ∀ j : Fin d,
                ((u i : ℂ) * (u j : ℂ)) •
                    (γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ * γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩) +
                ((u i : ℂ) * (u j : ℂ)) •
                    (γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ * γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩) =
                if j = i then (((u i : ℂ) ^ 2) * (2 : ℂ)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
                else 0 := by
              intro j
              rw [← smul_add, hanti]
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, smul_smul, sq]
              · have hne : (⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ : Fin (2 * k + 1)) ≠
                    ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ := by
                  intro h
                  exact hji (Fin.ext (congr_arg Fin.val h).symm)
                simp [hji, hne]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
            rw [← Finset.sum_smul, ← Finset.sum_mul]
            have huC : (∑ i : Fin d, (u i : ℂ) ^ 2) = 1 := by
              rw [← Complex.ofReal_one, ← hu]
              push_cast
              rfl
            rw [huC, one_mul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2G

private lemma posSemidef_one_add_smul_of_invol {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hherm : G.IsHermitian) (hsq : G * G = 1)
    {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    (1 + (r : ℂ) • G).PosSemidef := by
  have hA : (1 + G)ᴴ * (1 + G) = (2 : ℂ) • (1 + G) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hherm.eq, add_mul, mul_add, mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, hsq, two_smul]
    abel
  have hB : (1 - G)ᴴ * (1 - G) = (2 : ℂ) • (1 - G) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hherm.eq, sub_mul, mul_sub, mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, hsq, two_smul]
    abel
  have hdecomp :
      (((1 + r) / 4 : ℝ) : ℂ) • ((1 + G)ᴴ * (1 + G)) +
      (((1 - r) / 4 : ℝ) : ℂ) • ((1 - G)ᴴ * (1 - G)) = 1 + (r : ℂ) • G := by
    rw [hA, hB, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [← hdecomp]
  have hc1 : (0 : ℂ) ≤ (((1 + r) / 4 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
  have hc2 : (0 : ℂ) ≤ (((1 - r) / 4 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
  exact ((Matrix.posSemidef_conjTranspose_mul_self (1 + G)).smul hc1).add
    ((Matrix.posSemidef_conjTranspose_mul_self (1 - G)).smul hc2)

private lemma cliffordComb_trace {d k : ℕ} (hdk : d ≤ 2 * k + 1)
    {γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (htr : ∀ i, (γ i).trace = 0) (u : Fin d → ℝ) :
    (cliffordComb hdk γ u).trace = 0 := by
  simp [cliffordComb, Matrix.trace_sum, Matrix.trace_smul, htr]

private lemma cliffordComb_trace_mul {d k : ℕ} (hdk : d ≤ 2 * k + 1)
    {γ : Fin (2 * k + 1) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hanti : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) else 0)
    (u w : Fin d → ℝ) :
    (cliffordComb hdk γ u * cliffordComb hdk γ w).trace =
      (2 ^ k : ℂ) * ∑ i : Fin d, (u i : ℂ) * (w i : ℂ) := by
  unfold cliffordComb
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  have hinner : ∀ j : Fin d,
      ((u i : ℂ) • γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ *
        (w j : ℂ) • γ ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩).trace =
      if j = i then (2 ^ k : ℂ) * ((u i : ℂ) * (w i : ℂ)) else 0 := by
    intro j
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      clifford_trace_mul hanti]
    by_cases hji : j = i
    · subst hji; simp [mul_comm]
    · have hne : (⟨i.val, lt_of_lt_of_le i.isLt hdk⟩ : Fin (2 * k + 1)) ≠
          ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩ := by
        intro h
        exact hji (Fin.ext (congr_arg Fin.val h).symm)
      simp [hji, hne]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Quantum Realisability of Spherical COPE Matrices via Clifford Spinors:**
Every binary COPE matrix `C` with entries `C_{(k,x), j} = (1 + (-1)^k s (a_x · v_j)) / 2`
built from unit vectors `v_j, a_x ∈ S^{d-1}` (`d ≥ 1`, `0 < s ≤ 1`), where `v` affinely spans `ℝ^d`
and `a` linearly spans `ℝ^d`, admits an exact finite-dimensional quantum realisation in dimension
`2 ^ max 1 (d / 2)` obeying all operational equivalences of `C` as exact operator identities. -/
theorem clifford_quantum_realisable {d : ℕ} (hd : 1 ≤ d)
    (C : COPEMatrix) (hbin : ∀ x, C.o x = 2)
    (v : Fin C.nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin C.nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hC : ∀ (x : Fin C.nM) (k : Fin (C.o x)) (j : Fin C.nP),
      C.entry ⟨x, k⟩ j = if k.val = 0 then (1 + s * ∑ i, a x i * v j i) / 2
                         else (1 - s * ∑ i, a x i * v j i) / 2)
    (hv_aff : ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0)
    (ha_span : Submodule.span ℝ (Set.range a) = ⊤) :
    C.IsQuantumRealisable := by
  let k : ℕ := max 1 (d / 2)
  have hk : 1 ≤ k := le_max_left 1 (d / 2)
  have hdk : d ≤ 2 * k + 1 := by have _ := hd; omega
  obtain ⟨γ, hherm, htr, hanti⟩ := exists_clifford_anticommuting k hk
  let D : ℕ := 2 ^ k
  have hD_pos : 0 < D := by positivity
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let ρ : Fin C.nP → Matrix (Fin D) (Fin D) ℂ := fun j =>
    ((D : ℂ)⁻¹) • (1 + (s : ℂ) • cliffordComb hdk γ (v j))
  let sgn : ∀ {x : Fin C.nM}, Fin (C.o x) → ℝ := fun m => if m.val = 0 then 1 else -1
  let E : C.RowIdx → Matrix (Fin D) (Fin D) ℂ := fun ⟨x, m⟩ =>
    ((2 : ℂ)⁻¹) • (1 + (sgn m : ℂ) • cliffordComb hdk γ (a x))
  refine ⟨D, hD_pos, ρ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) ρ j is positive semidefinite
    intro j
    have hpsd : (1 + (s : ℂ) • cliffordComb hdk γ (v j)).PosSemidef :=
      posSemidef_one_add_smul_of_invol (cliffordComb_isHermitian hdk hherm (v j))
        (cliffordComb_mul_self hdk hanti (v j) (hv j)) (by linarith) hs1
    have hinv : (0 : ℂ) ≤ ((D : ℂ)⁻¹) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg D))
    exact hpsd.smul hinv
  · -- (2) trace (ρ j) = 1
    intro j
    simp only [ρ, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      cliffordComb_trace hdk htr, smul_eq_mul, mul_zero, add_zero]
    exact inv_mul_cancel₀ hD_ne
  · -- (3) Preparation equivalences: ker C ⊆ ker ρ
    intro z hz
    have hz_sum : ∑ j : Fin C.nP, z j = 0 := by
      let x₀ : Fin C.nM := ⟨0, C.hnM⟩
      have h0 : ∑ m : Fin (C.o x₀), ∑ j : Fin C.nP, C.entry ⟨x₀, m⟩ j * z j = 0 :=
        Finset.sum_eq_zero fun m _ => hz ⟨x₀, m⟩
      rw [Finset.sum_comm] at h0
      simp_rw [← Finset.sum_mul, C.norm x₀, one_mul] at h0
      exact h0
    have hdot_zero : ∀ x : Fin C.nM, ∑ i : Fin d, a x i * (∑ j : Fin C.nP, v j i * z j) = 0 := by
      intro x
      let m₀ : Fin (C.o x) := ⟨0, C.ho x⟩
      have h0 := hz ⟨x, m₀⟩
      have hexp : ∑ j : Fin C.nP, C.entry ⟨x, m₀⟩ j * z j =
          (1 / 2) * (∑ j : Fin C.nP, z j) +
          (s / 2) * ∑ i : Fin d, a x i * (∑ j : Fin C.nP, v j i * z j) := by
        have hstep : ∀ j : Fin C.nP, C.entry ⟨x, m₀⟩ j * z j =
            (1 / 2) * z j + (s / 2) * ∑ i : Fin d, a x i * (v j i * z j) := by
          intro j
          rw [hC x m₀ j]
          simp only [m₀, ↓reduceIte]
          have h1 : ∑ i : Fin d, a x i * (v j i * z j) =
              (∑ i : Fin d, a x i * v j i) * z j := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hexp, hz_sum, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    let w : Fin d → ℝ := fun i => ∑ j : Fin C.nP, v j i * z j
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ i : Fin d, u i * w i
        map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    have hker : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hdot_zero x
    rw [ha_span, top_le_iff] at hker
    have hw_zero : ∀ i : Fin d, ∑ j : Fin C.nP, v j i * z j = 0 := by
      intro i
      have hfi : f (Pi.single i (1 : ℝ)) = 0 := by
        have : Pi.single i (1 : ℝ) ∈ LinearMap.ker f := by rw [hker]; trivial
        exact this
      simpa [f, Pi.single_apply] using hfi
    have hz_sumC : (∑ j : Fin C.nP, (z j : ℂ)) = 0 := by
      rw [← Complex.ofReal_zero, ← hz_sum]; push_cast; rfl
    have hw_zeroC : ∀ i : Fin d, (∑ j : Fin C.nP, (z j : ℂ) * (v j i : ℂ)) = 0 := by
      intro i
      have hcomm : ∑ j : Fin C.nP, z j * v j i = 0 := by
        simpa [mul_comm] using hw_zero i
      rw [← Complex.ofReal_zero, ← hcomm]; push_cast; rfl
    calc ∑ j : Fin C.nP, (z j : ℂ) • ρ j
        = ((D : ℂ)⁻¹) • ((∑ j : Fin C.nP, (z j : ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ) +
            (s : ℂ) • ∑ i : Fin d, (∑ j : Fin C.nP, (z j : ℂ) * (v j i : ℂ)) •
              γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩) := by
          simp only [ρ, cliffordComb, smul_add, Finset.smul_sum, smul_smul,
            Finset.sum_add_distrib, Finset.sum_smul]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            ring_nf
      _ = 0 := by simp [hz_sumC, hw_zeroC]
  · -- (4) E e is positive semidefinite
    rintro ⟨x, m⟩
    have hsgn_le : -1 ≤ sgn m ∧ sgn m ≤ 1 := by
      dsimp only [sgn]; split_ifs <;> norm_num
    have hpsd : (1 + (sgn m : ℂ) • cliffordComb hdk γ (a x)).PosSemidef :=
      posSemidef_one_add_smul_of_invol (cliffordComb_isHermitian hdk hherm (a x))
        (cliffordComb_mul_self hdk hanti (a x) (ha x)) hsgn_le.1 hsgn_le.2
    have hhalf : (0 : ℂ) ≤ ((2 : ℂ)⁻¹) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by norm_num)
    exact hpsd.smul hhalf
  · -- (5) POVM normalisation: ∑ m, E ⟨x, m⟩ = 1
    intro x
    let e2 : Fin 2 ≃ Fin (C.o x) := finCongr (hbin x).symm
    rw [← Equiv.sum_comp e2, Fin.sum_univ_two]
    have h0 : (e2 0).val = 0 := rfl
    have h1 : (e2 1).val = 1 := rfl
    simp only [E, sgn, h0, h1, ↓reduceIte, one_ne_zero]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul]
    ring
  · -- (6) Measurement equivalences: ker Cᵀ ⊆ ker Eᵀ
    intro η hη
    let c₀ : ℝ := (1 / 2) * ∑ e : C.RowIdx, η e
    let b : Fin d → ℝ := fun i => (s / 2) * ∑ e : C.RowIdx, η e * sgn e.2 * a e.1 i
    have haff : ∀ j : Fin C.nP, c₀ + ∑ i : Fin d, b i * v j i = 0 := by
      intro j
      have h0 := hη j
      have hrew : ∑ e : C.RowIdx, η e * C.entry e j = c₀ + ∑ i : Fin d, b i * v j i := by
        have hterm : ∀ e : C.RowIdx, η e * C.entry e j =
            (1 / 2) * η e + (s / 2) * ∑ i : Fin d, (η e * sgn e.2 * a e.1 i) * v j i := by
          rintro ⟨x, m⟩
          rw [hC x m j]
          have h1 : ∑ i : Fin d, (η ⟨x, m⟩ * sgn m * a x i) * v j i =
              (η ⟨x, m⟩ * sgn m) * ∑ i : Fin d, a x i * v j i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          dsimp only [sgn]
          split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b]
        rw [← Finset.sum_mul, mul_assoc]
      rw [← hrew]
      exact h0
    obtain ⟨hc₀, hb⟩ := hv_aff c₀ b haff
    have hη_sum : ∑ e : C.RowIdx, η e = 0 := by
      dsimp only [c₀] at hc₀; linarith
    have hη_vec : ∀ i : Fin d, ∑ e : C.RowIdx, η e * sgn e.2 * a e.1 i = 0 := by
      intro i
      have hbi : b i = 0 := congr_fun hb i
      dsimp only [b] at hbi
      exact (mul_eq_zero.mp hbi).resolve_left (by positivity)
    have hη_sumC : (∑ e : C.RowIdx, (η e : ℂ)) = 0 := by
      rw [← Complex.ofReal_zero, ← hη_sum]; push_cast; rfl
    have hη_vecC : ∀ i : Fin d,
        (∑ e : C.RowIdx, (η e : ℂ) * (sgn e.2 : ℂ) * (a e.1 i : ℂ)) = 0 := by
      intro i
      rw [← Complex.ofReal_zero, ← hη_vec i]; push_cast; rfl
    calc ∑ e : C.RowIdx, (η e : ℂ) • E e
        = ((2 : ℂ)⁻¹) • ((∑ e : C.RowIdx, (η e : ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ) +
            ∑ i : Fin d, (∑ e : C.RowIdx, (η e : ℂ) * (sgn e.2 : ℂ) * (a e.1 i : ℂ)) •
              γ ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩) := by
          simp only [E, cliffordComb, smul_add, Finset.smul_sum, smul_smul,
            Finset.sum_add_distrib, Finset.sum_smul]
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            rw [mul_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
            ring_nf
      _ = 0 := by simp [hη_sumC, hη_vecC]
  · -- (7) Born rule: (C.entry e j : ℂ) = ((ρ j) * (E e)).trace
    rintro ⟨x, m⟩ j
    have hmul : ρ j * E ⟨x, m⟩ =
        ((D : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          (1 + (s : ℂ) • cliffordComb hdk γ (v j) +
           (sgn m : ℂ) • cliffordComb hdk γ (a x) +
           ((s : ℂ) * (sgn m : ℂ)) • (cliffordComb hdk γ (v j) * cliffordComb hdk γ (a x))) := by
      simp only [ρ, E, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (2 : ℂ)⁻¹ (D : ℂ)⁻¹]
      congr 1
      rw [add_mul, mul_add, mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (sgn m : ℂ) (s : ℂ)]
      abel
    rw [hmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      cliffordComb_trace hdk htr, cliffordComb_trace hdk htr, cliffordComb_trace_mul hdk hanti]
    simp only [smul_eq_mul, mul_zero, add_zero]
    have hcomm : ∑ i : Fin d, (v j i : ℂ) * (a x i : ℂ) =
        ∑ i : Fin d, (a x i : ℂ) * (v j i : ℂ) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hC x m j]
    have hD_cast : ((2 ^ k : ℂ)) = (D : ℂ) := by simp [D]
    rw [hD_cast]
    dsimp only [sgn]
    split_ifs
    · push_cast
      field_simp [hD_ne]
    · push_cast
      field_simp [hD_ne]
      ring

end CliffordQuantumRealisable

/-! ### Part 3: Private COPE Helpers for Controls -/

section PrivateCOPEHelpers

private lemma t4_noncontextualClass_nonempty (C : COPEMatrix) : C.NoncontextualClass.Nonempty := by
  let j₀ : Fin C.nP := ⟨0, C.hnP⟩
  let D : C.RowIdx → Fin C.nP → ℝ := fun e _ => C.entry e j₀
  refine ⟨D, 1, fun e _ => C.entry e j₀, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e _; exact C.nonneg e j₀
  · intro x _; exact C.norm x j₀
  · intro _ _; norm_num
  · intro _; simp
  · intro z hz _
    let x₀ : Fin C.nM := ⟨0, C.hnM⟩
    have h0 : ∑ k : Fin (C.o x₀), ∑ j : Fin C.nP, C.entry ⟨x₀, k⟩ j * z j = 0 :=
      Finset.sum_eq_zero fun k _ => hz ⟨x₀, k⟩
    rw [Finset.sum_comm] at h0
    simp_rw [← Finset.sum_mul, C.norm x₀, one_mul] at h0
    simpa using h0
  · intro η hη _
    exact hη j₀
  · intro e j; simp [D]

private lemma t4_tvDist_nonneg (C : COPEMatrix) (D : C.RowIdx → Fin C.nP → ℝ) :
    0 ≤ C.tvDist D := by
  unfold COPEMatrix.tvDist
  refine le_trans ?_ (Finset.le_sup'
    (f := fun p : Fin C.nP × Fin C.nM =>
      (1 / 2 : ℝ) * ∑ k : Fin (C.o p.2), |C.entry ⟨p.2, k⟩ p.1 - D ⟨p.2, k⟩ p.1|)
    (Finset.mem_univ (⟨0, C.hnP⟩, ⟨0, C.hnM⟩)))
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma t4_tvDist_self (C : COPEMatrix) : C.tvDist C.entry = 0 := by
  apply le_antisymm _ (t4_tvDist_nonneg C C.entry)
  unfold COPEMatrix.tvDist
  refine Finset.sup'_le _ _ fun p _ => ?_
  simp

private lemma t4_dNC_eq_zero_of_mem {C : COPEMatrix} (h : C.entry ∈ C.NoncontextualClass) :
    C.dNC = 0 := by
  let S : Set ℝ := {t : ℝ | ∃ D ∈ C.NoncontextualClass, t = C.tvDist D}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨D, _, rfl⟩; exact t4_tvDist_nonneg C D⟩
  have hmem : (0 : ℝ) ∈ S := ⟨C.entry, h, (t4_tvDist_self C).symm⟩
  exact le_antisymm (csInf_le hbdd hmem)
    (le_csInf ⟨0, hmem⟩ (by rintro _ ⟨D, _, rfl⟩; exact t4_tvDist_nonneg C D))

private lemma t4_rank_eq_of_factor_inverses {C : COPEMatrix} {r : ℕ}
    (A : Matrix C.RowIdx (Fin r) ℝ) (E : Matrix (Fin r) (Fin C.nP) ℝ)
    (L : Matrix (Fin r) C.RowIdx ℝ) (R : Matrix (Fin C.nP) (Fin r) ℝ)
    (hAE : C.toMatrix = A * E)
    (hLA : L * A = 1) (hER : E * R = 1) :
    C.rank = r := by
  apply le_antisymm
  · rw [COPEMatrix.rank, hAE]
    calc (A * E).rank ≤ E.rank := Matrix.rank_mul_le_right A E
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_height E
      _ = r := Fintype.card_fin r
  · have h1 : L * C.toMatrix * R = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [hAE, ← Matrix.mul_assoc, hLA, Matrix.one_mul, hER]
    calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by simp
      _ = (L * C.toMatrix * R).rank := by rw [h1]
      _ ≤ (L * C.toMatrix).rank := Matrix.rank_mul_le_left _ R
      _ ≤ C.toMatrix.rank := Matrix.rank_mul_le_right L _
      _ = C.rank := rfl

end PrivateCOPEHelpers

/-! ### Part 4: Control 1 — Exact Rational `d = 4`, Rank-5 Fragment (`s = 1/20`) -/

section Control1RationalD4

/-- The six unit preparation vectors in `S³ ⊂ ℝ⁴` for Control 1. -/
def rationalD4Prep : Fin 6 → (Fin 4 → ℝ)
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  | 5 => ![3 / 5, 4 / 5, 0, 0]

/-- The six unit measurement vectors in `S³ ⊂ ℝ⁴` for Control 1. -/
def rationalD4Meas : Fin 6 → (Fin 4 → ℝ)
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  | 5 => ![0, 0, 3 / 5, 4 / 5]

private lemma rationalD4Prep_unit (j : Fin 6) : ∑ i : Fin 4, (rationalD4Prep j i) ^ 2 = 1 := by
  fin_cases j <;> simp [rationalD4Prep, Fin.sum_univ_four] <;> norm_num

private lemma rationalD4Meas_unit (x : Fin 6) : ∑ i : Fin 4, (rationalD4Meas x i) ^ 2 = 1 := by
  fin_cases x <;> simp [rationalD4Meas, Fin.sum_univ_four] <;> norm_num

private lemma rationalD4_dot_abs_le_one (x j : Fin 6) :
    |∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i| ≤ 1 := by
  fin_cases x <;> fin_cases j <;>
    simp [rationalD4Meas, rationalD4Prep, Fin.sum_univ_four] <;> norm_num

/-- Control 1 COPE matrix: exact rational `d = 4`, `nP = 6`, `nM = 6`, binary-outcome spherical
COPE matrix with visibility `s = 1 / 20` (matching `problems/problem43/verify_controls.py`). -/
def rationalD4COPE : COPEMatrix where
  nP := 6
  hnP := by omega
  nM := 6
  hnM := by omega
  o := fun _ => 2
  ho := fun _ => by omega
  entry := fun ⟨x, k⟩ j =>
    if k.val = 0 then (1 + (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2
    else (1 - (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2
  nonneg := fun ⟨x, k⟩ j => by
    dsimp only
    have h := abs_le.mp (rationalD4_dot_abs_le_one x j)
    split_ifs <;> linarith
  norm := fun x j => by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    ring

/-- Sign vector `ε_l ∈ {-1, +1}⁴` indexed by `l : Fin 16`. -/
private def rademacherSign4 (l : Fin 16) (i : Fin 4) : ℝ :=
  if (l.val / 2 ^ i.val) % 2 = 1 then 1 else -1

private lemma rademacherSign4_sum (i : Fin 4) :
    ∑ l : Fin 16, rademacherSign4 l i = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_succ, rademacherSign4]

private lemma rademacherSign4_orth (i i' : Fin 4) :
    ∑ l : Fin 16, rademacherSign4 l i * rademacherSign4 l i' = if i = i' then 16 else 0 := by
  fin_cases i <;> fin_cases i' <;> simp [Fin.sum_univ_succ, rademacherSign4] <;> norm_num

private lemma rationalD4Prep_l1_le_two (j : Fin 6) :
    ∑ i : Fin 4, |rationalD4Prep j i| ≤ 2 := by
  fin_cases j <;> simp [rationalD4Prep, Fin.sum_univ_four] <;> norm_num

private lemma rationalD4Meas_l1_le_two (x : Fin 6) :
    ∑ i : Fin 4, |rationalD4Meas x i| ≤ 2 := by
  fin_cases x <;> simp [rationalD4Meas, Fin.sum_univ_four] <;> norm_num

private lemma sum_sign4_mul_le (u : Fin 4 → ℝ) (l : Fin 16) :
    |∑ i : Fin 4, rademacherSign4 l i * u i| ≤ ∑ i : Fin 4, |u i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have h1 : |rademacherSign4 l i| = 1 := by
    dsimp only [rademacherSign4]; split_ifs <;> norm_num
  rw [h1, one_mul]

/-- Factorisation matrices `A_M` (`12 × 5`) and `E_P` (`5 × 6`) for `rationalD4COPE`. -/
private def rationalD4_E : Matrix (Fin 5) (Fin rationalD4COPE.nP) ℝ :=
  !![1, 1, 1, 1, 1, 1;
     1, 0, 0, 0, 1 / 2, 3 / 5;
     0, 1, 0, 0, 1 / 2, 4 / 5;
     0, 0, 1, 0, 1 / 2, 0;
     0, 0, 0, 1, 1 / 2, 0]

private lemma rationalD4_E_zero (j : Fin rationalD4COPE.nP) : rationalD4_E 0 j = 1 := by
  fin_cases j <;> rfl

private lemma rationalD4_E_succ (i : Fin 4) (j : Fin rationalD4COPE.nP) :
    rationalD4_E i.succ j = rationalD4Prep j i := by
  fin_cases i <;> fin_cases j <;> rfl

private def rationalD4_A : Matrix rationalD4COPE.RowIdx (Fin 5) ℝ :=
  Matrix.of fun ⟨x, k⟩ r =>
    match r.val with
    | 0 => 1 / 2
    | 1 => (if k.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) * rationalD4Meas x 0
    | 2 => (if k.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) * rationalD4Meas x 1
    | 3 => (if k.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) * rationalD4Meas x 2
    | _ => (if k.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) * rationalD4Meas x 3

private lemma rationalD4_A_zero (e : rationalD4COPE.RowIdx) : rationalD4_A e 0 = 1 / 2 := rfl

private lemma rationalD4_A_succ (e : rationalD4COPE.RowIdx) (i : Fin 4) :
    rationalD4_A e i.succ =
      (if e.2.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) * rationalD4Meas e.1 i := by
  rcases e with ⟨x, k⟩
  fin_cases i <;> rfl

private def rationalD4_L : Matrix (Fin 5) rationalD4COPE.RowIdx ℝ :=
  Matrix.of fun r ⟨x, k⟩ =>
    match r.val with
    | 0 => if x.val = 0 then 1 else 0
    | 1 => if x.val = 0 then (if k.val = 0 then 20 else -20) else 0
    | 2 => if x.val = 1 then (if k.val = 0 then 20 else -20) else 0
    | 3 => if x.val = 2 then (if k.val = 0 then 20 else -20) else 0
    | _ => if x.val = 3 then (if k.val = 0 then 20 else -20) else 0

private def rationalD4_R : Matrix (Fin rationalD4COPE.nP) (Fin 5) ℝ :=
  !![1 / 2,  1 / 2, -1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2,  1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2,  1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, -1 / 2,  1 / 2;
        -1,      1,      1,      1,      1;
         0,      0,      0,      0,      0]

private lemma rationalD4_factor : rationalD4COPE.toMatrix = rationalD4_A * rationalD4_E := by
  ext ⟨x, k⟩ j
  change rationalD4COPE.entry ⟨x, k⟩ j = ∑ r : Fin 5, rationalD4_A ⟨x, k⟩ r * rationalD4_E r j
  rw [Fin.sum_univ_succ]
  rw [rationalD4_A_zero, rationalD4_E_zero]
  simp_rw [rationalD4_A_succ, rationalD4_E_succ]
  change (if k.val = 0 then (1 + (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2
          else (1 - (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2) = _
  split_ifs
  · simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  · simp_rw [mul_assoc, ← Finset.mul_sum]; ring

private lemma rationalD4_LA : rationalD4_L * rationalD4_A = 1 := by
  ext r r'
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  change ∑ x : Fin 6, ∑ k : Fin 2, rationalD4_L r ⟨x, k⟩ * rationalD4_A ⟨x, k⟩ r' =
    (1 : Matrix (Fin 5) (Fin 5) ℝ) r r'
  fin_cases r <;> fin_cases r' <;>
    simp [rationalD4_L, rationalD4_A, rationalD4Meas, Fin.sum_univ_six, Fin.sum_univ_two] <;>
    norm_num

private lemma rationalD4_ER : rationalD4_E * rationalD4_R = 1 := by
  ext r r'
  rw [Matrix.mul_apply]
  change ∑ j : Fin 6, rationalD4_E r j * rationalD4_R j r' = (1 : Matrix (Fin 5) (Fin 5) ℝ) r r'
  rw [Fin.sum_univ_six]
  fin_cases r <;> fin_cases r' <;> simp [rationalD4_E, rationalD4_R] <;> norm_num

private lemma rationalD4_ker_E {z : Fin rationalD4COPE.nP → ℝ}
    (hz : ∀ e, ∑ j : Fin rationalD4COPE.nP, rationalD4COPE.entry e j * z j = 0) (r : Fin 5) :
    ∑ j : Fin rationalD4COPE.nP, rationalD4_E r j * z j = 0 := by
  have hCz : Matrix.mulVec rationalD4COPE.toMatrix z = 0 := by
    ext e; exact hz e
  have hLAz : Matrix.mulVec (rationalD4_L * rationalD4COPE.toMatrix) z = 0 := by
    rw [← Matrix.mulVec_mulVec, hCz, Matrix.mulVec_zero]
  rw [rationalD4_factor, ← Matrix.mul_assoc, rationalD4_LA, Matrix.one_mul] at hLAz
  exact congr_fun hLAz r

private lemma rationalD4_ker_AT {η : rationalD4COPE.RowIdx → ℝ}
    (hη : ∀ j : Fin rationalD4COPE.nP, ∑ e : rationalD4COPE.RowIdx, η e * rationalD4COPE.entry e j = 0)
    (r : Fin 5) :
    ∑ e : rationalD4COPE.RowIdx, η e * rationalD4_A e r = 0 := by
  have hηC : Matrix.vecMul η rationalD4COPE.toMatrix = 0 := by
    ext j; exact hη j
  have hηCR : Matrix.vecMul η (rationalD4COPE.toMatrix * rationalD4_R) = 0 := by
    rw [← Matrix.vecMul_vecMul, hηC, Matrix.zero_vecMul]
  rw [rationalD4_factor, Matrix.mul_assoc, rationalD4_ER, Matrix.mul_one] at hηCR
  exact congr_fun hηCR r

/-- **Control 1 (`rational_d4_fragment_control`):**
Standalone explicit-factorisation control for the exact rational `d = 4`, `nP = 6`, `nM = 6`,
`s = 1/20` COPE matrix on `S³`: proves `rank = 5`, constructs an explicit 16-element Rademacher
factorisation witnessing `rationalD4COPE.entry ∈ rationalD4COPE.NoncontextualClass` and `dNC = 0`,
and proves quantum realisability in dimension `2 ^ 2 = 4`. (For the complementary end-to-end
control embedding `rationalD4COPE` as a strict `6 × 6` fragment of a `7 × 7` spherical COPE matrix
and deriving `dNC = 0` via `sphericalCOPE_small_fragment_noncontextual`, see
`control_rational_d4_via_small_fragment_theorem` in `T3_FragmentNoncontextual.lean`.) -/
theorem rational_d4_fragment_control :
    rationalD4COPE.rank = 5 ∧
    rationalD4COPE.entry ∈ rationalD4COPE.NoncontextualClass ∧
    rationalD4COPE.dNC = 0 ∧
    rationalD4COPE.IsQuantumRealisable := by
  have hrank : rationalD4COPE.rank = 5 :=
    t4_rank_eq_of_factor_inverses rationalD4_A rationalD4_E rationalD4_L rationalD4_R
      rationalD4_factor rationalD4_LA rationalD4_ER
  have hmem : rationalD4COPE.entry ∈ rationalD4COPE.NoncontextualClass := by
    let R' : rationalD4COPE.RowIdx → Fin 16 → ℝ := fun ⟨x, k⟩ l =>
      (1 + (if k.val = 0 then (1 : ℝ) else -1) * (1 / 10 : ℝ) *
        ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i) / 2
    let P' : Fin 16 → Fin rationalD4COPE.nP → ℝ := fun l j =>
      (1 / 16 : ℝ) * (1 + (1 / 2 : ℝ) * ∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i)
    refine ⟨16, R', P', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- R' ≥ 0
      rintro ⟨x, k⟩ l
      have hbd : |∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i| ≤ 2 := by
        have hcomm : ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i =
            ∑ i : Fin 4, rademacherSign4 l i * rationalD4Meas x i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm]
        exact (sum_sign4_mul_le (rationalD4Meas x) l).trans (rationalD4Meas_l1_le_two x)
      have habs := abs_le.mp hbd
      dsimp only [R']
      split_ifs <;> linarith
    · -- ∑ k, R' ⟨x, k⟩ l = 1
      intro x l
      change ∑ k : Fin 2, R' ⟨x, k⟩ l = 1
      rw [Fin.sum_univ_two]
      simp only [R', Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      ring
    · -- P' ≥ 0
      intro l j
      have hbd : |∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i| ≤ 2 :=
        (sum_sign4_mul_le (rationalD4Prep j) l).trans (rationalD4Prep_l1_le_two j)
      have habs := abs_le.mp hbd
      dsimp only [P']
      linarith
    · -- ∑ l, P' l j = 1
      intro j
      simp only [P', ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h0 : ∑ l : Fin 16, ∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, rademacherSign4_sum i, zero_mul]
      rw [h0]
      norm_num
    · -- ker C ⊆ ker P'
      intro z hz l
      have hE := rationalD4_ker_E hz
      have h0 : ∑ j : Fin rationalD4COPE.nP, z j = 0 := by
        have := hE 0
        simp_rw [rationalD4_E_zero, one_mul] at this
        exact this
      have hi : ∀ i : Fin 4, ∑ j : Fin rationalD4COPE.nP, rationalD4Prep j i * z j = 0 := fun i => by
        have := hE i.succ
        simp_rw [rationalD4_E_succ] at this
        exact this
      have hexp : ∑ j : Fin rationalD4COPE.nP, P' l j * z j =
          (1 / 16 : ℝ) * (∑ j : Fin rationalD4COPE.nP, z j) +
          (1 / 32 : ℝ) * ∑ i : Fin 4, rademacherSign4 l i *
            (∑ j : Fin rationalD4COPE.nP, rationalD4Prep j i * z j) := by
        have hstep : ∀ j : Fin rationalD4COPE.nP, P' l j * z j =
            (1 / 16 : ℝ) * z j +
            (1 / 32 : ℝ) * ∑ i : Fin 4, rademacherSign4 l i * (rationalD4Prep j i * z j) := by
          intro j
          dsimp only [P']
          have : ∑ i : Fin 4, rademacherSign4 l i * (rationalD4Prep j i * z j) =
              (∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i) * z j := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hexp, h0, mul_zero, zero_add]
      simp_rw [hi, mul_zero, Finset.sum_const_zero, mul_zero]
    · -- ker Cᵀ ⊆ ker (R')ᵀ
      intro η hη l
      have hA := rationalD4_ker_AT hη
      have h0 : ∑ e : rationalD4COPE.RowIdx, η e * (1 / 2 : ℝ) = 0 := by
        simpa [rationalD4_A_zero] using hA 0
      have hi : ∀ i : Fin 4,
          ∑ e : rationalD4COPE.RowIdx,
            η e * ((if e.2.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) *
              rationalD4Meas e.1 i) = 0 := fun i => by
        simpa [rationalD4_A_succ] using hA i.succ
      have hexp : ∑ e : rationalD4COPE.RowIdx, η e * R' e l =
          (∑ e : rationalD4COPE.RowIdx, η e * (1 / 2 : ℝ)) +
          ∑ i : Fin 4, (2 * rademacherSign4 l i) *
            ∑ e : rationalD4COPE.RowIdx,
              η e * ((if e.2.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) *
                rationalD4Meas e.1 i) := by
        have hstep : ∀ e : rationalD4COPE.RowIdx, η e * R' e l =
            η e * (1 / 2 : ℝ) +
            ∑ i : Fin 4, (2 * rademacherSign4 l i) *
              (η e * ((if e.2.val = 0 then (1 / 40 : ℝ) else -(1 / 40 : ℝ)) *
                rationalD4Meas e.1 i)) := by
          rintro ⟨x, k⟩
          dsimp only [R']
          split_ifs
          · have : ∑ i : Fin 4, 2 * rademacherSign4 l i *
                (η ⟨x, k⟩ * (1 / 40 * rationalD4Meas x i)) =
                (1 / 20 : ℝ) * η ⟨x, k⟩ *
                  ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [this]; ring
          · have : ∑ i : Fin 4, 2 * rademacherSign4 l i *
                (η ⟨x, k⟩ * (-(1 / 40) * rationalD4Meas x i)) =
                -(1 / 20 : ℝ) * η ⟨x, k⟩ *
                  ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [this]; ring
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hexp, h0, zero_add]
      simp_rw [hi, mul_zero, Finset.sum_const_zero]
    · -- C = R' P'
      rintro ⟨x, k⟩ j
      let sgnk : ℝ := if k.val = 0 then 1 else -1
      have hterm : ∀ l : Fin 16, R' ⟨x, k⟩ l * P' l j =
          (1 / 32 : ℝ) +
          (1 / 64 : ℝ) * ∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i +
          (sgnk / 320 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i +
          (sgnk / 640 : ℝ) *
            ∑ i : Fin 4, ∑ i' : Fin 4,
              rationalD4Meas x i * rationalD4Prep j i' *
                (rademacherSign4 l i * rademacherSign4 l i') := by
        intro l
        dsimp only [R', P', sgnk]
        have hprod :
            (∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i) *
            (∑ i' : Fin 4, rademacherSign4 l i' * rationalD4Prep j i') =
            ∑ i : Fin 4, ∑ i' : Fin 4,
              rationalD4Meas x i * rationalD4Prep j i' *
                (rademacherSign4 l i * rademacherSign4 l i') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ => by ring
        rw [← hprod]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS1 : ∑ _l : Fin 16, (1 / 32 : ℝ) = 1 / 2 := by norm_num
      have hS2 : ∑ l : Fin 16, ∑ i : Fin 4, rademacherSign4 l i * rationalD4Prep j i = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_mul, rademacherSign4_sum i, zero_mul]
      have hS3 : ∑ l : Fin 16, ∑ i : Fin 4, rationalD4Meas x i * rademacherSign4 l i = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, rademacherSign4_sum i, mul_zero]
      have hS4 : ∑ l : Fin 16, ∑ i : Fin 4, ∑ i' : Fin 4,
          rationalD4Meas x i * rationalD4Prep j i' *
            (rademacherSign4 l i * rademacherSign4 l i') =
          16 * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        have hinner : ∀ i' : Fin 4,
            ∑ l : Fin 16, rationalD4Meas x i * rationalD4Prep j i' *
              (rademacherSign4 l i * rademacherSign4 l i') =
            if i' = i then 16 * (rationalD4Meas x i * rationalD4Prep j i) else 0 := by
          intro i'
          rw [← Finset.mul_sum, rademacherSign4_orth i i']
          by_cases h : i' = i
          · subst h; simp [mul_comm]
          · have hne : i ≠ i' := Ne.symm h
            simp [h, hne]
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hS1, hS2, hS3, hS4]
      change (if k.val = 0 then (1 + (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2
              else (1 - (1 / 20 : ℝ) * ∑ i : Fin 4, rationalD4Meas x i * rationalD4Prep j i) / 2) = _
      dsimp only [sgnk]
      split_ifs <;> ring
  have hdNC : rationalD4COPE.dNC = 0 := t4_dNC_eq_zero_of_mem hmem
  have hQ : rationalD4COPE.IsQuantumRealisable := by
    refine clifford_quantum_realisable (by omega : 1 ≤ 4) rationalD4COPE (fun _ => rfl)
      rationalD4Prep rationalD4Prep_unit rationalD4Meas rationalD4Meas_unit
      (1 / 20) (by norm_num) (by norm_num) (fun _ _ _ => rfl) ?_ ?_
    · intro c₀ b hb
      have h0 := hb (0 : Fin 6); have h1 := hb (1 : Fin 6)
      have h2 := hb (2 : Fin 6); have h3 := hb (3 : Fin 6); have h4 := hb (4 : Fin 6)
      simp only [rationalD4Prep, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 h2 h3 h4
      have hc₀ : c₀ = 0 := by linarith
      refine ⟨hc₀, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · rw [eq_top_iff]
      intro u _
      have hu : u = u 0 • rationalD4Meas 0 + u 1 • rationalD4Meas 1 +
          u 2 • rationalD4Meas 2 + u 3 • rationalD4Meas 3 := by
        ext i; fin_cases i <;> simp [rationalD4Meas]
      rw [hu]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0 : Fin 6), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Fin 6), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(2 : Fin 6), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(3 : Fin 6), rfl⟩))
  exact ⟨hrank, hmem, hdNC, hQ⟩

end Control1RationalD4

/-! ### Part 5: Control 2 — Contextual 4-Preparation, 2-Measurement CHSH Square -/

section Control2CHSHSquare

/-- Explicit 4-preparation, 2-binary-measurement PR-box / CHSH square COPE matrix:
- `(x = 0, k = 0)` gives `![1, 0, 1, 0]`
- `(x = 0, k = 1)` gives `![0, 1, 0, 1]`
- `(x = 1, k = 0)` gives `![1, 0, 0, 1]`
- `(x = 1, k = 1)` gives `![0, 1, 1, 0]`

Obeys the single preparation operational equivalence `(P_0 + P_1) / 2 ≃ (P_2 + P_3) / 2`. -/
def chshSquareCOPE : COPEMatrix where
  nP := 4
  hnP := by omega
  nM := 2
  hnM := by omega
  o := fun _ => 2
  ho := fun _ => by omega
  entry := fun ⟨x, k⟩ j =>
    match x.val, k.val, j.val with
    | 0, 0, 0 => 1 | 0, 0, 2 => 1
    | 0, 1, 1 => 1 | 0, 1, 3 => 1
    | 1, 0, 0 => 1 | 1, 0, 3 => 1
    | 1, 1, 1 => 1 | 1, 1, 2 => 1
    | _, _, _ => 0
  nonneg := fun ⟨x, k⟩ j => by
    fin_cases x <;> fin_cases k <;> fin_cases j <;> norm_num
  norm := fun x j => by
    fin_cases x <;> fin_cases j <;> simp [Fin.sum_univ_two]

private def chsh_A : Matrix chshSquareCOPE.RowIdx (Fin 3) ℝ :=
  fun ⟨x, k⟩ r =>
    match x.val, k.val, r.val with
    | 0, 0, 0 => 1 / 2 | 0, 0, 1 => 1 / 2
    | 0, 1, 0 => 1 / 2 | 0, 1, 1 => -1 / 2
    | 1, 0, 0 => 1 / 2 | 1, 0, 2 => 1 / 2
    | 1, 1, 0 => 1 / 2 | 1, 1, 2 => -1 / 2
    | _, _, _ => 0

private def chsh_E : Matrix (Fin 3) (Fin chshSquareCOPE.nP) ℝ :=
  !![1,  1,  1,  1;
     1, -1,  1, -1;
     1, -1, -1,  1]

private def chsh_L : Matrix (Fin 3) chshSquareCOPE.RowIdx ℝ :=
  Matrix.of fun r ⟨x, k⟩ =>
    match r.val, x.val, k.val with
    | 0, 0, 0 => 1 | 0, 0, 1 => 1
    | 1, 0, 0 => 1 | 1, 0, 1 => -1
    | 2, 1, 0 => 1 | 2, 1, 1 => -1
    | _, _, _ => 0

private def chsh_R : Matrix (Fin chshSquareCOPE.nP) (Fin 3) ℝ :=
  !![1 / 2,  1 / 4,  1 / 4;
     1 / 2, -1 / 4, -1 / 4;
         0,  1 / 4, -1 / 4;
         0, -1 / 4,  1 / 4]

private lemma chsh_factor : chshSquareCOPE.toMatrix = chsh_A * chsh_E := by
  ext ⟨x, k⟩ j
  change chshSquareCOPE.entry ⟨x, k⟩ j = ∑ r : Fin 3, chsh_A ⟨x, k⟩ r * chsh_E r j
  rw [Fin.sum_univ_three]
  fin_cases x <;> fin_cases k <;> fin_cases j <;>
    dsimp only [chshSquareCOPE, chsh_A, chsh_E] <;> norm_num

private lemma chsh_LA : chsh_L * chsh_A = 1 := by
  ext r r'
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  change ∑ x : Fin 2, ∑ k : Fin 2, chsh_L r ⟨x, k⟩ * chsh_A ⟨x, k⟩ r' =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) r r'
  fin_cases r <;> fin_cases r' <;>
    simp [chsh_L, chsh_A, Fin.sum_univ_two] <;> norm_num

private lemma chsh_ER : chsh_E * chsh_R = 1 := by
  ext r r'
  rw [Matrix.mul_apply]
  change ∑ j : Fin 4, chsh_E r j * chsh_R j r' = (1 : Matrix (Fin 3) (Fin 3) ℝ) r r'
  rw [Fin.sum_univ_four]
  fin_cases r <;> fin_cases r' <;> simp [chsh_E, chsh_R] <;> norm_num

/-- **Control 2 (`chsh_square_contextual_control`):**
The 4-preparation, 2-binary-measurement CHSH square COPE matrix has `rank = 3` and
`1 / 4 ≤ dNC` (in particular `0 < dNC`), confirming that `COPEMatrix.dNC` genuinely certifies
contextuality and is not vacuously zero. -/
theorem chsh_square_contextual_control :
    chshSquareCOPE.rank = 3 ∧
    (1 / 4 : ℝ) ≤ chshSquareCOPE.dNC ∧
    0 < chshSquareCOPE.dNC := by
  have hrank : chshSquareCOPE.rank = 3 :=
    t4_rank_eq_of_factor_inverses chsh_A chsh_E chsh_L chsh_R chsh_factor chsh_LA chsh_ER
  have hdNC_ge : (1 / 4 : ℝ) ≤ chshSquareCOPE.dNC := by
    let S : Set ℝ := {t : ℝ | ∃ D ∈ chshSquareCOPE.NoncontextualClass, t = chshSquareCOPE.tvDist D}
    have hne : S.Nonempty := by
      obtain ⟨D, hD⟩ := t4_noncontextualClass_nonempty chshSquareCOPE
      exact ⟨chshSquareCOPE.tvDist D, D, hD, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨D, ⟨Λ, R', P', hR_nn, hR_sum, hP_nn, hP_sum, hkerP, _, hD⟩, rfl⟩
    let p0 : Fin chshSquareCOPE.nP := (0 : Fin 4)
    let p1 : Fin chshSquareCOPE.nP := (1 : Fin 4)
    let p2 : Fin chshSquareCOPE.nP := (2 : Fin 4)
    let p3 : Fin chshSquareCOPE.nP := (3 : Fin 4)
    let m0 : Fin chshSquareCOPE.nM := (0 : Fin 2)
    let m1 : Fin chshSquareCOPE.nM := (1 : Fin 2)
    let e00 : chshSquareCOPE.RowIdx := ⟨m0, (0 : Fin 2)⟩
    let e01 : chshSquareCOPE.RowIdx := ⟨m0, (1 : Fin 2)⟩
    let e10 : chshSquareCOPE.RowIdx := ⟨m1, (0 : Fin 2)⟩
    let e11 : chshSquareCOPE.RowIdx := ⟨m1, (1 : Fin 2)⟩
    have hz_ker : ∀ e : chshSquareCOPE.RowIdx,
        ∑ j : Fin 4, chshSquareCOPE.entry e j * (![1, 1, -1, -1] : Fin 4 → ℝ) j = 0 := by
      rintro ⟨x, k⟩
      fin_cases x <;> fin_cases k <;> simp [chshSquareCOPE, Fin.sum_univ_four]
    have hP_eq : ∀ l : Fin Λ, P' l p0 + P' l p1 = P' l p2 + P' l p3 := by
      intro l
      have h0 : ∑ j : Fin 4, P' l j * (![1, 1, -1, -1] : Fin 4 → ℝ) j = 0 :=
        hkerP ![1, 1, -1, -1] hz_ker l
      rw [Fin.sum_univ_four] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      linarith
    have hWC : chshSquareCOPE.entry e00 p0 + chshSquareCOPE.entry e10 p0 +
        chshSquareCOPE.entry e01 p1 + chshSquareCOPE.entry e11 p1 +
        chshSquareCOPE.entry e00 p2 + chshSquareCOPE.entry e11 p2 +
        chshSquareCOPE.entry e01 p3 + chshSquareCOPE.entry e10 p3 = 8 := by
      simp [chshSquareCOPE, e00, e01, e10, e11, m0, m1, p0, p1, p2, p3]
      norm_num
    have hWD : D e00 p0 + D e10 p0 + D e01 p1 + D e11 p1 +
        D e00 p2 + D e11 p2 + D e01 p3 + D e10 p3 ≤ 6 := by
      have hWD_sum : D e00 p0 + D e10 p0 + D e01 p1 + D e11 p1 +
          D e00 p2 + D e11 p2 + D e01 p3 + D e10 p3 =
          ∑ l : Fin Λ,
            (P' l p0 * (R' e00 l + R' e10 l) +
             P' l p1 * (R' e01 l + R' e11 l) +
             P' l p2 * (R' e00 l + R' e11 l) +
             P' l p3 * (R' e01 l + R' e10 l)) := by
        simp only [hD, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hWD_sum]
      have hterm : ∀ l : Fin Λ,
          P' l p0 * (R' e00 l + R' e10 l) +
          P' l p1 * (R' e01 l + R' e11 l) +
          P' l p2 * (R' e00 l + R' e11 l) +
          P' l p3 * (R' e01 l + R' e10 l) ≤ 3 * (P' l p0 + P' l p1) := by
        intro l
        set a := R' e00 l
        set b := R' e10 l
        have ha0 : 0 ≤ a := hR_nn e00 l
        have hb0 : 0 ≤ b := hR_nn e10 l
        have hR0 : R' e01 l = 1 - a := by
          have h := hR_sum m0 l
          change ∑ k : Fin 2, R' ⟨m0, k⟩ l = 1 at h
          rw [Fin.sum_univ_two] at h
          change R' e00 l + R' e01 l = 1 at h
          linarith
        have hR1 : R' e11 l = 1 - b := by
          have h := hR_sum m1 l
          change ∑ k : Fin 2, R' ⟨m1, k⟩ l = 1 at h
          rw [Fin.sum_univ_two] at h
          change R' e10 l + R' e11 l = 1 at h
          linarith
        have ha1 : a ≤ 1 := by have := hR_nn e01 l; linarith
        have hb1 : b ≤ 1 := by have := hR_nn e11 l; linarith
        rw [hR0, hR1]
        have hp0 : 0 ≤ P' l p0 := hP_nn l p0
        have hp1 : 0 ≤ P' l p1 := hP_nn l p1
        have hp2 : 0 ≤ P' l p2 := hP_nn l p2
        have hp3 : 0 ≤ P' l p3 := hP_nn l p3
        have hpeq := hP_eq l
        set M1 := max (a + b) (2 - a - b)
        set M2 := max (a + 1 - b) (1 - a + b)
        have h1 : P' l p0 * (a + b) + P' l p1 * (1 - a + (1 - b)) ≤ (P' l p0 + P' l p1) * M1 := by
          have ha_le : a + b ≤ M1 := le_max_left _ _
          have hb_le : 1 - a + (1 - b) ≤ M1 := by
            have := le_max_right (a + b) (2 - a - b); linarith
          nlinarith
        have h2 : P' l p2 * (a + (1 - b)) + P' l p3 * (1 - a + b) ≤ (P' l p0 + P' l p1) * M2 := by
          rw [hpeq]
          have ha_le : a + (1 - b) ≤ M2 := by
            have := le_max_left (a + 1 - b) (1 - a + b); linarith
          have hb_le : 1 - a + b ≤ M2 := le_max_right _ _
          nlinarith
        have hM : M1 + M2 ≤ 3 := by
          dsimp only [M1, M2]
          rcases le_total (a + b) (2 - a - b) with h1' | h1' <;>
          rcases le_total (a + 1 - b) (1 - a + b) with h2' | h2' <;>
          simp only [max_eq_right, max_eq_left, h1', h2'] <;> linarith
        have hsum_nn : 0 ≤ P' l p0 + P' l p1 := add_nonneg hp0 hp1
        nlinarith
      calc ∑ l : Fin Λ,
            (P' l p0 * (R' e00 l + R' e10 l) +
             P' l p1 * (R' e01 l + R' e11 l) +
             P' l p2 * (R' e00 l + R' e11 l) +
             P' l p3 * (R' e01 l + R' e10 l))
          ≤ ∑ l : Fin Λ, 3 * (P' l p0 + P' l p1) := Finset.sum_le_sum fun l _ => hterm l
        _ = 3 * (∑ l : Fin Λ, P' l p0 + ∑ l : Fin Λ, P' l p1) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 6 := by rw [hP_sum p0, hP_sum p1]; norm_num
    have hdiff_le : ∀ (x : Fin chshSquareCOPE.nM) (k : Fin (chshSquareCOPE.o x))
        (j : Fin chshSquareCOPE.nP),
        chshSquareCOPE.entry ⟨x, k⟩ j - D ⟨x, k⟩ j ≤ chshSquareCOPE.tvDist D := by
      intro x k j
      let k0 : Fin (chshSquareCOPE.o x) := (0 : Fin 2)
      let k1 : Fin (chshSquareCOPE.o x) := (1 : Fin 2)
      have hsup : (1 / 2 : ℝ) * (|chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j| +
          |chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j|) ≤ chshSquareCOPE.tvDist D := by
        have hle := Finset.le_sup'
          (f := fun p : Fin chshSquareCOPE.nP × Fin chshSquareCOPE.nM =>
            (1 / 2 : ℝ) * ∑ m : Fin (chshSquareCOPE.o p.2),
              |chshSquareCOPE.entry ⟨p.2, m⟩ p.1 - D ⟨p.2, m⟩ p.1|)
          (Finset.mem_univ (j, x))
        exact le_trans (le_of_eq (by
          congr 1
          change |chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j| +
            |chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j| =
            ∑ m : Fin 2, |chshSquareCOPE.entry ⟨x, m⟩ j - D ⟨x, m⟩ j|
          rw [Fin.sum_univ_two])) hle
      have hCn : chshSquareCOPE.entry ⟨x, k0⟩ j + chshSquareCOPE.entry ⟨x, k1⟩ j = 1 := by
        have := chshSquareCOPE.norm x j
        change ∑ m : Fin 2, chshSquareCOPE.entry ⟨x, m⟩ j = 1 at this
        rwa [Fin.sum_univ_two] at this
      have hDn : D ⟨x, k0⟩ j + D ⟨x, k1⟩ j = 1 := by
        rw [hD, hD, ← Finset.sum_add_distrib]
        have hR : ∀ l : Fin Λ, R' ⟨x, k0⟩ l + R' ⟨x, k1⟩ l = 1 := fun l => by
          have := hR_sum x l
          change ∑ m : Fin 2, R' ⟨x, m⟩ l = 1 at this
          rwa [Fin.sum_univ_two] at this
        simp_rw [← add_mul, hR, one_mul]
        exact hP_sum j
      have heq_abs : |chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j| =
          |chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j| := by
        have : chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j =
            -(chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j) := by linarith
        rw [this, abs_neg]
      have hk_cases : k = k0 ∨ k = k1 := by
        have hklt : k.val < 2 := k.isLt
        have hval : k.val = 0 ∨ k.val = 1 := by omega
        rcases hval with hv | hv
        · left; exact Fin.ext hv
        · right; exact Fin.ext hv
      rcases hk_cases with rfl | rfl
      · have hle : chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j ≤
            |chshSquareCOPE.entry ⟨x, k0⟩ j - D ⟨x, k0⟩ j| := le_abs_self _
        linarith
      · have hle : chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j ≤
            |chshSquareCOPE.entry ⟨x, k1⟩ j - D ⟨x, k1⟩ j| := le_abs_self _
        linarith
    have h1 := hdiff_le m0 (0 : Fin 2) p0
    have h2 := hdiff_le m1 (0 : Fin 2) p0
    have h3 := hdiff_le m0 (1 : Fin 2) p1
    have h4 := hdiff_le m1 (1 : Fin 2) p1
    have h5 := hdiff_le m0 (0 : Fin 2) p2
    have h6 := hdiff_le m1 (1 : Fin 2) p2
    have h7 := hdiff_le m0 (1 : Fin 2) p3
    have h8 := hdiff_le m1 (0 : Fin 2) p3
    change chshSquareCOPE.entry e00 p0 - D e00 p0 ≤ chshSquareCOPE.tvDist D at h1
    change chshSquareCOPE.entry e10 p0 - D e10 p0 ≤ chshSquareCOPE.tvDist D at h2
    change chshSquareCOPE.entry e01 p1 - D e01 p1 ≤ chshSquareCOPE.tvDist D at h3
    change chshSquareCOPE.entry e11 p1 - D e11 p1 ≤ chshSquareCOPE.tvDist D at h4
    change chshSquareCOPE.entry e00 p2 - D e00 p2 ≤ chshSquareCOPE.tvDist D at h5
    change chshSquareCOPE.entry e11 p2 - D e11 p2 ≤ chshSquareCOPE.tvDist D at h6
    change chshSquareCOPE.entry e01 p3 - D e01 p3 ≤ chshSquareCOPE.tvDist D at h7
    change chshSquareCOPE.entry e10 p3 - D e10 p3 ≤ chshSquareCOPE.tvDist D at h8
    linarith
  exact ⟨hrank, hdNC_ge, by linarith⟩

end Control2CHSHSquare

/-! ### Part 6: Control 3 — Explicit `d = 3` Qubit Clifford Spinors & Bloch-Ball Octahedron -/

section Control3QubitClifford

/-- Six octahedron unit vectors `±e_0, ±e_1, ±e_2` on `S² ⊂ ℝ³`. -/
def qubitOctahedronPrep : Fin 6 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- Three orthogonal Pauli measurement axes `e_0, e_1, e_2` on `S² ⊂ ℝ³`. -/
def qubitOctahedronMeas : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]

private lemma qubitOctahedronPrep_unit (j : Fin 6) :
    ∑ i : Fin 3, (qubitOctahedronPrep j i) ^ 2 = 1 := by
  fin_cases j <;> simp [qubitOctahedronPrep, Fin.sum_univ_three]

private lemma qubitOctahedronMeas_unit (x : Fin 3) :
    ∑ i : Fin 3, (qubitOctahedronMeas x i) ^ 2 = 1 := by
  fin_cases x <;> simp [qubitOctahedronMeas, Fin.sum_univ_three]

private lemma qubitOctahedron_dot_abs_le_one (x : Fin 3) (j : Fin 6) :
    |∑ i : Fin 3, qubitOctahedronMeas x i * qubitOctahedronPrep j i| ≤ 1 := by
  fin_cases x <;> fin_cases j <;>
    simp [qubitOctahedronMeas, qubitOctahedronPrep, Fin.sum_univ_three]

/-- Control 3 COPE matrix: `d = 3` Bloch-ball octahedron (`±e_0, ±e_1, ±e_2`) measured along the
three Pauli axes `X, Y, Z` with visibility `s = 1/2`, giving Born probabilities `3/4, 1/4, 1/2`. -/
def qubitOctahedronCOPE : COPEMatrix where
  nP := 6
  hnP := by omega
  nM := 3
  hnM := by omega
  o := fun _ => 2
  ho := fun _ => by omega
  entry := fun ⟨x, k⟩ j =>
    if k.val = 0 then
      (1 + (1 / 2 : ℝ) * ∑ i : Fin 3, qubitOctahedronMeas x i * qubitOctahedronPrep j i) / 2
    else
      (1 - (1 / 2 : ℝ) * ∑ i : Fin 3, qubitOctahedronMeas x i * qubitOctahedronPrep j i) / 2
  nonneg := fun ⟨x, k⟩ j => by
    dsimp only
    have h := abs_le.mp (qubitOctahedron_dot_abs_le_one x j)
    split_ifs <;> linarith
  norm := fun x j => by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    ring

/-- Explicit `2 × 2` qubit density matrix `ρ_j = (1/2)(I + (1/2) ∑_i v_{j,i} σ_i)` for Control 3. -/
def qubitOctahedronState (j : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (1 + ((1 / 2 : ℝ) : ℂ) •
    ((qubitOctahedronPrep j 0 : ℂ) • pauliX +
     (qubitOctahedronPrep j 1 : ℂ) • pauliY +
     (qubitOctahedronPrep j 2 : ℂ) • pauliZ))

/-- Explicit `2 × 2` Pauli POVM effect `E_{k|x} = (1/2)(I + (-1)^k σ_x)` for Control 3. -/
def qubitOctahedronEffect (e : qubitOctahedronCOPE.RowIdx) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (1 + ((if e.2.val = 0 then (1 : ℝ) else -1) : ℂ) •
    ((qubitOctahedronMeas e.1 0 : ℂ) • pauliX +
     (qubitOctahedronMeas e.1 1 : ℂ) • pauliY +
     (qubitOctahedronMeas e.1 2 : ℂ) • pauliZ))

/-- **Control 3 (`qubit_clifford_d3_control`):**
The `k = 1` Jordan–Wigner Clifford spinors equal the `2 × 2` Pauli matrices `σ_x, σ_y, σ_z`,
`qubitOctahedronCOPE` is quantum realisable on `ℂ²`, and the explicit `2 × 2` Pauli states and
effects reproduce the exact Bloch-ball Born probabilities (`3/4`, `1/4`, and `1/2`). -/
theorem qubit_clifford_d3_control :
    cliffordGamma 1 0 = pauliX ∧
    cliffordGamma 1 1 = pauliY ∧
    cliffordGamma 1 2 = pauliZ ∧
    qubitOctahedronCOPE.IsQuantumRealisable ∧
    (∀ (x : Fin 3) (k : Fin 2) (j : Fin 6),
      (qubitOctahedronCOPE.entry ⟨x, k⟩ j : ℂ) =
        ((qubitOctahedronState j) * (qubitOctahedronEffect ⟨x, k⟩)).trace) ∧
    qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (0 : Fin 6) = 3 / 4 ∧
    qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (1 : Fin 6) = 1 / 4 ∧
    qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (2 : Fin 6) = 1 / 2 := by
  obtain ⟨hX, hY, hZ⟩ := cliffordGamma_one_eq_pauli
  have hQ : qubitOctahedronCOPE.IsQuantumRealisable := by
    refine clifford_quantum_realisable (by omega : 1 ≤ 3) qubitOctahedronCOPE (fun _ => rfl)
      qubitOctahedronPrep qubitOctahedronPrep_unit qubitOctahedronMeas qubitOctahedronMeas_unit
      (1 / 2) (by norm_num) (by norm_num) (fun _ _ _ => rfl) ?_ ?_
    · intro c₀ b hb
      have h0 := hb (0 : Fin 6); have h1 := hb (1 : Fin 6); have h2 := hb (2 : Fin 6)
      have h3 := hb (3 : Fin 6); have h4 := hb (4 : Fin 6); have h5 := hb (5 : Fin 6)
      simp only [qubitOctahedronPrep, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
      have hc₀ : c₀ = 0 := by linarith
      refine ⟨hc₀, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · rw [eq_top_iff]
      intro u _
      have hu : u = u 0 • qubitOctahedronMeas 0 + u 1 • qubitOctahedronMeas 1 +
          u 2 • qubitOctahedronMeas 2 := by
        ext i; fin_cases i <;> simp [qubitOctahedronMeas]
      rw [hu]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0 : Fin 3), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Fin 3), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(2 : Fin 3), rfl⟩))
  have hBorn : ∀ (x : Fin 3) (k : Fin 2) (j : Fin 6),
      (qubitOctahedronCOPE.entry ⟨x, k⟩ j : ℂ) =
        ((qubitOctahedronState j) * (qubitOctahedronEffect ⟨x, k⟩)).trace := by
    intro x k j
    fin_cases x <;> fin_cases k <;> fin_cases j <;>
      simp [qubitOctahedronCOPE, qubitOctahedronState, qubitOctahedronEffect,
        qubitOctahedronPrep, qubitOctahedronMeas, pauliX, pauliY, pauliZ,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have h34 : qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (0 : Fin 6) = 3 / 4 := by
    simp [qubitOctahedronCOPE, qubitOctahedronMeas, qubitOctahedronPrep, Fin.sum_univ_three]
    norm_num
  have h14 : qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (1 : Fin 6) = 1 / 4 := by
    simp [qubitOctahedronCOPE, qubitOctahedronMeas, qubitOctahedronPrep, Fin.sum_univ_three]
    norm_num
  have h12 : qubitOctahedronCOPE.entry ⟨(0 : Fin 3), (0 : Fin 2)⟩ (2 : Fin 6) = 1 / 2 := by
    simp [qubitOctahedronCOPE, qubitOctahedronMeas, qubitOctahedronPrep, Fin.sum_univ_three]
  exact ⟨hX, hY, hZ, hQ, hBorn, h34, h14, h12⟩

end Control3QubitClifford

end Contextuality

end
