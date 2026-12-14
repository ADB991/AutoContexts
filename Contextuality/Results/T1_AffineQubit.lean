module

public import Contextuality.Scenario.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# T1_AffineQubit: Affine equivalence, simplex factorisation, and real-qubit embedding

This file proves Target T1 of the formalisation of OpenContexts Problem #36:
1. Chain of inclusions `NC(𝕊) ⊆ Q(𝕊) ⊆ C(𝕊)` and `Q_{ℂ²}(𝕊) ⊆ Q(𝕊)`.
2. Canonical bijection `C(𝕊) ≅ Aff(Σ_P, Ξ_M)` (`operational_iff_affineMap`).
3. Simplex-factorisation characterisation of `NC(𝕊)` (`noncontextual_iff_simplex_factor`).
4. Equatorial real-qubit (rebit) Bloch-disk embedding: any behaviour factoring affinely through
   the closed unit disk `D₂` belongs to `Q_{ℂ²}(𝕊)` (`disk_factor_mem_qubitSet`).
5. Sufficiency direction of Problem #36: if `Ξ_M = ∅`, or `Σ_P` is a geometric simplex, or `Ξ_M`
   is a geometric simplex, then `NC(𝕊) = C(𝕊)` (`simplex_or_empty_implies_nc_eq_operational`).
6. Concrete T1 controls: single-qubit state/effect check and 0-simplex control.
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder Matrix

/-! ### Helper lemmas on positive semidefinite matrices and traces -/

private lemma ofReal_nonneg_iff (r : ℝ) : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp [Complex.le_def]

private lemma posSemidef_trace_mul_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hA.isHermitian.spectral_theorem
  have htr : (A * B).trace = (D * (Uᴴ * B * U)).trace := by
    rw [hspec]
    calc
      (U * D * Uᴴ * B).trace = (U * (D * Uᴴ * B)).trace := by simp [Matrix.mul_assoc]
      _ = (D * Uᴴ * B * U).trace := Matrix.trace_mul_comm U (D * Uᴴ * B)
      _ = (D * (Uᴴ * B * U)).trace := by simp [Matrix.mul_assoc]
  rw [htr]
  have hUBU : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hB.conjTranspose_mul_mul_same U
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diag_apply, D, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  have h1 : (0 : ℂ) ≤ (hA.isHermitian.eigenvalues i : ℂ) :=
    (ofReal_nonneg_iff _).mpr (hA.eigenvalues_nonneg i)
  have h2 : (0 : ℂ) ≤ (Uᴴ * B * U) i i := hUBU.diag_nonneg
  exact mul_nonneg h1 h2

/-! ### 1. Inclusion chain `NC(𝕊) ⊆ Q(𝕊) ⊆ C(𝕊)` and `Q_{ℂ²}(𝕊) ⊆ Q(𝕊)` -/

/-- Every generalised-noncontextual behaviour admits a finite-dimensional quantum realisation
using diagonal density matrices and diagonal POVM elements. -/
theorem nc_subset_quantum (S : ContextualityScenario) :
    S.NoncontextualSet ⊆ S.QuantumSet := by
  intro p hp
  rcases hp with ⟨Λ, μ, ξ, hμ0, hμ1, hμP, hξ0, hξ1, hξM, hp⟩
  have hΛ : 0 < Λ := by
    by_contra h
    have hΛ0 : Λ = 0 := Nat.eq_zero_of_not_pos h
    subst hΛ0
    have h1 := hμ1 ⟨0, S.hnP⟩
    simp at h1
  refine ⟨Λ, hΛ,
    fun x => Matrix.diagonal (fun l => (μ x l : ℂ)),
    fun e => Matrix.diagonal (fun l => (ξ l e : ℂ)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Matrix.posSemidef_diagonal_iff]
    intro l
    exact (ofReal_nonneg_iff _).mpr (hμ0 x l)
  · intro x
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hμ1 x, Complex.ofReal_one]
  · intro r
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hμP r i,
        Complex.ofReal_zero]
    · simp [hij]
  · intro e
    rw [Matrix.posSemidef_diagonal_iff]
    intro l
    exact (ofReal_nonneg_iff _).mpr (hξ0 l e)
  · intro y
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_sum, hξ1 i y, Complex.ofReal_one]
    · simp [hij]
  · intro s
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hξM s i,
        Complex.ofReal_zero]
    · simp [hij]
  · intro x e
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, hp x e]
    simp [Complex.ofReal_sum, Complex.ofReal_mul]

/-- Every single-qubit behaviour belongs to the quantum set `Q(𝕊)`. -/
theorem qubit_subset_quantum (S : ContextualityScenario) :
    S.QubitSet ⊆ S.QuantumSet :=
  fun _ hp => ⟨2, hp⟩

/-- Every quantum behaviour satisfies positivity, normalisation, and all operational equivalences,
hence belongs to `C(𝕊)`. -/
theorem quantum_subset_operational (S : ContextualityScenario) :
    S.QuantumSet ⊆ S.OperationalSet := by
  intro p hp
  rcases hp with ⟨d, _hd, ρ, E, hρ_psd, hρ_tr, hρ_eq, hE_psd, hE_sum, hE_eq, hp_tr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x e
    have hnonneg : (0 : ℂ) ≤ (p x e : ℂ) := by
      rw [hp_tr x e]
      exact posSemidef_trace_mul_nonneg (hρ_psd x) (hE_psd e)
    exact (ofReal_nonneg_iff _).mp hnonneg
  · intro x y
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    calc
      ∑ b : Fin (S.o y), (p x ⟨y, b⟩ : ℂ)
          = ∑ b : Fin (S.o y), ((ρ x) * (E ⟨y, b⟩)).trace := by
              refine Finset.sum_congr rfl fun b _ => hp_tr x ⟨y, b⟩
      _ = (∑ b : Fin (S.o y), (ρ x) * (E ⟨y, b⟩)).trace := (Matrix.trace_sum _ _).symm
      _ = ((ρ x) * ∑ b : Fin (S.o y), E ⟨y, b⟩).trace := by
              rw [Finset.mul_sum]
      _ = ((ρ x) * 1).trace := by rw [hE_sum y]
      _ = 1 := by rw [mul_one, hρ_tr x]
  · intro r e
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    calc
      ∑ x : Fin S.nP, ((S.eqP r x * p x e : ℝ) : ℂ)
          = ∑ x : Fin S.nP, (S.eqP r x : ℂ) * ((ρ x) * (E e)).trace := by
              refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul, hp_tr x e]
      _ = ∑ x : Fin S.nP, (((S.eqP r x : ℂ) • ρ x) * (E e)).trace := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (∑ x : Fin S.nP, ((S.eqP r x : ℂ) • ρ x) * (E e)).trace := (Matrix.trace_sum _ _).symm
      _ = ((∑ x : Fin S.nP, (S.eqP r x : ℂ) • ρ x) * (E e)).trace := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [hρ_eq r, Matrix.zero_mul, Matrix.trace_zero]
  · intro s x
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    calc
      ∑ e : S.EffectIdx, ((S.eqM s e * p x e : ℝ) : ℂ)
          = ∑ e : S.EffectIdx, (S.eqM s e : ℂ) * ((ρ x) * (E e)).trace := by
              refine Finset.sum_congr rfl fun e _ => by rw [Complex.ofReal_mul, hp_tr x e]
      _ = ∑ e : S.EffectIdx, ((ρ x) * ((S.eqM s e : ℂ) • E e)).trace := by
              refine Finset.sum_congr rfl fun e _ => by
                rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (∑ e : S.EffectIdx, (ρ x) * ((S.eqM s e : ℂ) • E e)).trace := (Matrix.trace_sum _ _).symm
      _ = ((ρ x) * ∑ e : S.EffectIdx, (S.eqM s e : ℂ) • E e).trace := by
              rw [Finset.mul_sum]
      _ = 0 := by rw [hE_eq s, Matrix.mul_zero, Matrix.trace_zero]

/-! ### Helper lemmas on `SigmaP`, `XiM`, and affine maps -/

/-- `Ξ_M` is a convex subset of `ℝ^{N_E}`. -/
lemma convex_xiM (S : ContextualityScenario) : Convex ℝ S.XiM := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
  rcases h₁ with ⟨h₁_nn, h₁_sum, h₁_eq⟩
  rcases h₂ with ⟨h₂_nn, h₂_sum, h₂_eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact add_nonneg (mul_nonneg ha (h₁_nn e)) (mul_nonneg hb (h₂_nn e))
  · intro y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁_sum y, h₂_sum y, mul_one, hab]
  · intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ e, S.eqM s e * (a * ξ₁ e + b * ξ₂ e)
          = a * (∑ e, S.eqM s e * ξ₁ e) + b * (∑ e, S.eqM s e * ξ₂ e) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by rw [h₁_eq s, h₂_eq s]; ring

/-- Every preparation equivalence vector annihilates the preparation vectors in the quotient space. -/
lemma sum_eqP_smul_prepVec (S : ContextualityScenario) (r : Fin S.rP) :
    ∑ x : Fin S.nP, S.eqP r x • S.prepVec x = 0 := by
  have hsum : ∑ x : Fin S.nP, S.eqP r x • (Pi.single x (1 : ℝ) : Fin S.nP → ℝ) = S.eqP r := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hmk : ∀ x, S.prepVec x = S.prepSubspace.mkQ (Pi.single x (1 : ℝ)) := fun _ => rfl
  calc
    ∑ x : Fin S.nP, S.eqP r x • S.prepVec x
        = ∑ x : Fin S.nP, S.prepSubspace.mkQ (S.eqP r x • Pi.single x (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ => by rw [hmk x, ← map_smul]
    _ = S.prepSubspace.mkQ (∑ x : Fin S.nP, S.eqP r x • Pi.single x (1 : ℝ)) :=
            (map_sum S.prepSubspace.mkQ _ _).symm
    _ = S.prepSubspace.mkQ (S.eqP r) := by rw [hsum]
    _ = 0 := (Submodule.Quotient.mk_eq_zero S.prepSubspace).mpr
        (Submodule.subset_span (Set.mem_range_self r))

/-- Any affine map out of `S.prepQuot` preserves every preparation equivalence `S.eqP r`. -/
lemma affineMap_sum_eqP {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : ContextualityScenario) (f : S.prepQuot →ᵃ[ℝ] E) (r : Fin S.rP) :
    ∑ x : Fin S.nP, S.eqP r x • f (S.prepVec x) = 0 := by
  have hf : ∀ v : S.prepQuot, f v = f.linear v + f 0 := fun v => by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 v
  calc
    ∑ x : Fin S.nP, S.eqP r x • f (S.prepVec x)
        = ∑ x : Fin S.nP, (S.eqP r x • f.linear (S.prepVec x) + S.eqP r x • f 0) := by
            refine Finset.sum_congr rfl fun x _ => by rw [hf (S.prepVec x), smul_add]
    _ = (∑ x : Fin S.nP, S.eqP r x • f.linear (S.prepVec x)) +
          (∑ x : Fin S.nP, S.eqP r x • f 0) := Finset.sum_add_distrib
    _ = f.linear (∑ x : Fin S.nP, S.eqP r x • S.prepVec x) +
          (∑ x : Fin S.nP, S.eqP r x) • f 0 := by
            rw [map_sum, ← Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun x _ => (map_smul f.linear _ _).symm
    _ = 0 := by rw [sum_eqP_smul_prepVec, S.heqP r, map_zero, zero_smul, add_zero]

/-- An affine map preserves affine combinations of two points whose weights sum to `1`. -/
private lemma affineMap_convex_comb {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  have hf : ∀ v : E, f v = f.linear v + f 0 := fun v => by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 v
  rw [hf (a • x + b • y), hf x, hf y, map_add, map_smul, map_smul, smul_add, smul_add]
  have h1 : a • f 0 + b • f 0 = f 0 := by rw [← add_smul, hab, one_smul]
  calc
    a • f.linear x + b • f.linear y + f 0
        = a • f.linear x + b • f.linear y + (a • f 0 + b • f 0) := by rw [h1]
    _ = (a • f.linear x + a • f 0) + (b • f.linear y + b • f 0) := by abel

/-- If an affine map sends every generator of `K = convexHull ℝ s` into a convex set `T`, then
it maps all of `K` into `T`. -/
lemma affineMap_mapsTo_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) {s : Set E} {T : Set F} (hT : Convex ℝ T)
    (hs : ∀ x ∈ s, f x ∈ T) :
    Set.MapsTo f (convexHull ℝ s) T := by
  have hpre : Convex ℝ (f ⁻¹' T) := by
    intro x hx y hy a b ha hb hab
    change f (a • x + b • y) ∈ T
    rw [affineMap_convex_comb f hab]
    exact hT hx hy ha hb hab
  exact convexHull_min (fun x hx => hs x hx) hpre

/-! ### 2. Affine-map characterisation of `OperationalSet` -/

/-- Canonical bijection `C(𝕊) ≅ Aff(Σ_P, Ξ_M)`: a behaviour belongs to `S.OperationalSet` iff it
arises from an affine map `Φ : S.prepQuot →ᵃ[ℝ] (S.EffectIdx → ℝ)` mapping `S.SigmaP` into `S.XiM`
with `Φ (S.prepVec x) = p x`.

Writeup: §2 (behaviours as affine maps Σ_P → Ξ_M). -/
theorem operational_iff_affineMap (S : ContextualityScenario) (p : S.Behavior) :
    p ∈ S.OperationalSet ↔
      ∃ Φ : S.prepQuot →ᵃ[ℝ] (S.EffectIdx → ℝ),
        Set.MapsTo Φ S.SigmaP S.XiM ∧ ∀ x, Φ (S.prepVec x) = p x := by
  constructor
  · rintro ⟨hp_nn, hp_sum, hp_eqP, hp_eqM⟩
    let L0 : (Fin S.nP → ℝ) →ₗ[ℝ] (S.EffectIdx → ℝ) :=
      { toFun := fun v e => ∑ x : Fin S.nP, v x * p x e
        map_add' := fun v w => by
          ext e
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hker : S.prepSubspace ≤ LinearMap.ker L0 := by
      rw [ContextualityScenario.prepSubspace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext e
      exact hp_eqP r e
    let L : S.prepQuot →ₗ[ℝ] (S.EffectIdx → ℝ) := S.prepSubspace.liftQ L0 hker
    refine ⟨L.toAffineMap, ?_, ?_⟩
    · refine affineMap_mapsTo_convexHull L.toAffineMap (convex_xiM S) ?_
      rintro _ ⟨x, rfl⟩
      have hLx : L.toAffineMap (S.prepVec x) = p x := by
        ext e
        simp [L, L0, ContextualityScenario.prepVec, Pi.single_apply]
      rw [hLx]
      exact ⟨hp_nn x, hp_sum x, fun s => hp_eqM s x⟩
    · intro x
      ext e
      simp [L, L0, ContextualityScenario.prepVec, Pi.single_apply]
  · rintro ⟨Φ, hmap, hΦ⟩
    have hp_mem : ∀ x, p x ∈ S.XiM := fun x => by
      rw [← hΦ x]
      exact hmap (subset_convexHull ℝ (Set.range S.prepVec) (Set.mem_range_self x))
    refine ⟨fun x => (hp_mem x).1, fun x => (hp_mem x).2.1, ?_, fun s x => (hp_mem x).2.2 s⟩
    intro r e
    have hsum := affineMap_sum_eqP S Φ r
    have he := congr_fun hsum e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hΦ] at he
    exact he

/-! ### 3. Simplex-factorisation characterisation of `NoncontextualSet` -/

/-- A behaviour belongs to `S.NoncontextualSet` iff it factors affinely through a finite standard
simplex `Δ_Λ` into `S.XiM`.

Writeup: §2 (noncontextual behaviours iff affine simplex factorisation). -/
theorem noncontextual_iff_simplex_factor (S : ContextualityScenario) (p : S.Behavior) :
    p ∈ S.NoncontextualSet ↔
      ∃ (Λ : ℕ) (μ : S.prepQuot →ᵃ[ℝ] (Fin Λ → ℝ)) (ξ : Fin Λ → (S.EffectIdx → ℝ)),
        (∀ s ∈ S.SigmaP, (∀ l, 0 ≤ μ s l) ∧ ∑ l, μ s l = 1) ∧
        (∀ l, ξ l ∈ S.XiM) ∧
        ∀ x e, p x e = ∑ l, μ (S.prepVec x) l * ξ l e := by
  constructor
  · rintro ⟨Λ, μ0, ξ, hμ0, hμ1, hμP, hξ0, hξ1, hξM, hp⟩
    let L0 : (Fin S.nP → ℝ) →ₗ[ℝ] (Fin Λ → ℝ) :=
      { toFun := fun v l => ∑ x : Fin S.nP, v x * μ0 x l
        map_add' := fun v w => by
          ext l
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext l
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hker : S.prepSubspace ≤ LinearMap.ker L0 := by
      rw [ContextualityScenario.prepSubspace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext l
      exact hμP r l
    let L : S.prepQuot →ₗ[ℝ] (Fin Λ → ℝ) := S.prepSubspace.liftQ L0 hker
    let Δ : Set (Fin Λ → ℝ) := {w | (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1}
    have hΔ : Convex ℝ Δ := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨fun l => add_nonneg (mul_nonneg ha (hw₁.1 l)) (mul_nonneg hb (hw₂.1 l)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]
    have hLvec : ∀ x, L.toAffineMap (S.prepVec x) = μ0 x := fun x => by
      ext l
      simp [L, L0, ContextualityScenario.prepVec, Pi.single_apply]
    refine ⟨Λ, L.toAffineMap, ξ, ?_, ?_, ?_⟩
    · refine affineMap_mapsTo_convexHull L.toAffineMap hΔ ?_
      rintro _ ⟨x, rfl⟩
      rw [hLvec x]
      exact ⟨hμ0 x, hμ1 x⟩
    · intro l
      exact ⟨hξ0 l, hξ1 l, fun s => hξM s l⟩
    · intro x e
      rw [hLvec x]
      exact hp x e
  · rintro ⟨Λ, μ, ξ, hμ, hξ, hp⟩
    refine ⟨Λ, fun x l => μ (S.prepVec x) l, ξ, ?_, ?_, ?_, ?_, ?_, ?_, hp⟩
    · intro x l
      exact (hμ (S.prepVec x) (subset_convexHull ℝ _ (Set.mem_range_self x))).1 l
    · intro x
      exact (hμ (S.prepVec x) (subset_convexHull ℝ _ (Set.mem_range_self x))).2
    · intro r l
      have hsum := affineMap_sum_eqP S μ r
      have hl := congr_fun hsum l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
      exact hl
    · intro l e
      exact (hξ l).1 e
    · intro l y
      exact (hξ l).2.1 y
    · intro s l
      exact (hξ l).2.2 s

/-! ### 4. Equatorial real-qubit (rebit) embedding `disk_factor_mem_qubitSet` -/

/-- The real symmetric `2 × 2` matrix `c I + a σ_x + b σ_z` embedded in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def rebitMat (c a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((c + b : ℝ) : ℂ), (a : ℂ); (a : ℂ), ((c - b : ℝ) : ℂ)]

lemma rebitMat_isHermitian (c a b : ℝ) : (rebitMat c a b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rebitMat, Matrix.conjTranspose_apply]

lemma rebitMat_trace (c a b : ℝ) : (rebitMat c a b).trace = ((2 * c : ℝ) : ℂ) := by
  simp [rebitMat, Matrix.trace, Fin.sum_univ_two]
  ring

lemma rebitMat_trace_mul (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) :
    (rebitMat c₁ a₁ b₁ * rebitMat c₂ a₂ b₂).trace =
      ((2 * (c₁ * c₂ + a₁ * a₂ + b₁ * b₂) : ℝ) : ℂ) := by
  simp [rebitMat, Matrix.trace, Fin.sum_univ_two]
  ring

private lemma real_quad_nonneg {c a b x y : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    0 ≤ (c + b) * x ^ 2 + 2 * a * x * y + (c - b) * y ^ 2 := by
  have hb_le : b ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg a]
  have hcb_nn : 0 ≤ c + b := by nlinarith
  have hcmb_nn : 0 ≤ c - b := by nlinarith
  by_cases hcb : c + b = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    have hq : (c + b) * x ^ 2 + 2 * a * x * y + (c - b) * y ^ 2 = (c - b) * y ^ 2 := by
      rw [hcb, ha0]; ring
    rw [hq]
    exact mul_nonneg hcmb_nn (sq_nonneg y)
  · have hcb_pos : 0 < c + b := lt_of_le_of_ne hcb_nn (Ne.symm hcb)
    have hmul : 0 ≤ (c + b) * ((c + b) * x ^ 2 + 2 * a * x * y + (c - b) * y ^ 2) := by
      have hid : (c + b) * ((c + b) * x ^ 2 + 2 * a * x * y + (c - b) * y ^ 2) =
          ((c + b) * x + a * y) ^ 2 + (c ^ 2 - a ^ 2 - b ^ 2) * y ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg y))
    nlinarith

/-- `c I + a σ_x + b σ_z` is positive semidefinite whenever `0 ≤ c` and `a² + b² ≤ c²`. -/
lemma rebitMat_posSemidef {c a b : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    (rebitMat c a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rebitMat_isHermitian c a b, fun v => ?_⟩
  rw [Complex.le_def]
  have hdot : star v ⬝ᵥ (rebitMat c a b).mulVec v =
      star (v 0) * (((c + b : ℝ) : ℂ) * v 0 + (a : ℂ) * v 1) +
      star (v 1) * ((a : ℂ) * v 0 + ((c - b : ℝ) : ℂ) * v 1) := by
    simp [rebitMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hexpand :
      star v ⬝ᵥ (rebitMat c a b).mulVec v =
        (((c + b) * (v 0).re ^ 2 + 2 * a * (v 0).re * (v 1).re + (c - b) * (v 1).re ^ 2) +
         ((c + b) * (v 0).im ^ 2 + 2 * a * (v 0).im * (v 1).im + (c - b) * (v 1).im ^ 2) : ℝ) := by
    rw [hdot]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, RCLike.star_def, -Complex.ofReal_pow]
      ring
    · simp [Complex.add_im, Complex.mul_im, RCLike.star_def, -Complex.ofReal_pow]
      ring
  rw [hexpand]
  simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
  exact add_nonneg (real_quad_nonneg hc h) (real_quad_nonneg hc h)

lemma rebitMat_sum {ι : Type*} (s : Finset ι) (c a b : ι → ℝ) :
    ∑ i ∈ s, rebitMat (c i) (a i) (b i) =
      rebitMat (∑ i ∈ s, c i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rebitMat, Matrix.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma rebitMat_smul (t c a b : ℝ) :
    (t : ℂ) • rebitMat c a b = rebitMat (t * c) (t * a) (t * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rebitMat] <;> ring

lemma rebitMat_zero : rebitMat 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rebitMat]

lemma rebitMat_one : rebitMat 1 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rebitMat]

lemma rebitMat_real_symm (c a b : ℝ) (i j : Fin 2) :
    (rebitMat c a b i j).im = 0 ∧ rebitMat c a b i j = rebitMat c a b j i := by
  fin_cases i <;> fin_cases j <;> simp [rebitMat]

/-- Any behaviour factoring affinely through the closed unit disk `D₂` is realisable on a single
real qubit: the density operators `ρ x` and POVM effects `E e` are real symmetric `2 × 2`
positive semidefinite matrices satisfying all operational equivalences as exact operator identities.

Writeup: §2 (real-qubit Bloch-disk embedding). -/
theorem disk_factor_mem_real_qubit (S : ContextualityScenario)
    (α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ))
    (β : (ℝ × ℝ) →ᵃ[ℝ] (S.EffectIdx → ℝ))
    (hα : Set.MapsTo α S.SigmaP unitDisk)
    (hβ : Set.MapsTo β unitDisk S.XiM) :
    ∃ (ρ : Fin S.nP → Matrix (Fin 2) (Fin 2) ℂ)
      (E : S.EffectIdx → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, (ρ x).PosSemidef) ∧
      (∀ x, (ρ x).trace = 1) ∧
      (∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0) ∧
      (∀ x i j, (ρ x i j).im = 0 ∧ ρ x i j = ρ x j i) ∧
      (∀ e, (E e).PosSemidef) ∧
      (∀ y, ∑ b : Fin (S.o y), E ⟨y, b⟩ = 1) ∧
      (∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0) ∧
      (∀ e i j, (E e i j).im = 0 ∧ E e i j = E e j i) ∧
      (∀ x e, ((β (α (S.prepVec x)) e : ℝ) : ℂ) = ((ρ x) * (E e)).trace) := by
  let u : Fin S.nP → ℝ := fun x => (α (S.prepVec x)).1
  let w : Fin S.nP → ℝ := fun x => (α (S.prepVec x)).2
  let c : S.EffectIdx → ℝ := fun e => β (0, 0) e
  let a : S.EffectIdx → ℝ := fun e => β.linear (1, 0) e
  let b : S.EffectIdx → ℝ := fun e => β.linear (0, 1) e
  have hβ_eval : ∀ (z : ℝ × ℝ) (e : S.EffectIdx), β z e = c e + a e * z.1 + b e * z.2 := by
    intro z e
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have haff : β z = β.linear z + β (0, 0) := by
      have h0 : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
      simpa [vadd_eq_add, h0, add_comm] using β.map_vadd (0, 0) z
    have hlin : β.linear z = z.1 • β.linear (1, 0) + z.2 • β.linear (0, 1) := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
    have he := congr_fun (haff.trans (by rw [hlin])) e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    dsimp [c, a, b]
    linarith
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk := zero_mem_unitDisk
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ unitDisk := by simp [unitDisk]
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ unitDisk := by simp [unitDisk]
  refine ⟨fun x => rebitMat (1 / 2) (u x / 2) (w x / 2),
    fun e => rebitMat (c e) (a e) (b e),
    ?_, ?_, ?_, fun x i j => rebitMat_real_symm _ _ _ i j,
    ?_, ?_, ?_, fun e i j => rebitMat_real_symm _ _ _ i j, ?_⟩
  · intro x
    have hx : α (S.prepVec x) ∈ unitDisk :=
      hα (subset_convexHull ℝ (Set.range S.prepVec) (Set.mem_range_self x))
    simp only [unitDisk, Set.mem_ofPred_eq] at hx
    refine rebitMat_posSemidef (by norm_num) ?_
    have : (u x / 2) ^ 2 + (w x / 2) ^ 2 = ((α (S.prepVec x)).1 ^ 2 + (α (S.prepVec x)).2 ^ 2) / 4 := by
      dsimp [u, w]; ring
    linarith
  · intro x
    rw [rebitMat_trace]
    norm_num
  · intro r
    have hsum_α := affineMap_sum_eqP S α r
    have hsum_u : ∑ x : Fin S.nP, S.eqP r x * u x = 0 := by
      have h1 := congr_arg Prod.fst hsum_α
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
      exact h1
    have hsum_w : ∑ x : Fin S.nP, S.eqP r x * w x = 0 := by
      have h2 := congr_arg Prod.snd hsum_α
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
      exact h2
    calc
      ∑ x : Fin S.nP, (S.eqP r x : ℂ) • rebitMat (1 / 2) (u x / 2) (w x / 2)
          = ∑ x : Fin S.nP,
              rebitMat (S.eqP r x * (1 / 2)) (S.eqP r x * (u x / 2)) (S.eqP r x * (w x / 2)) := by
              refine Finset.sum_congr rfl fun x _ => rebitMat_smul _ _ _ _
      _ = rebitMat (∑ x, S.eqP r x * (1 / 2))
                   (∑ x, S.eqP r x * (u x / 2))
                   (∑ x, S.eqP r x * (w x / 2)) := rebitMat_sum _ _ _ _
      _ = rebitMat 0 0 0 := by
              congr 1
              · rw [← Finset.sum_mul, S.heqP r, zero_mul]
              · calc
                  ∑ x, S.eqP r x * (u x / 2) = (∑ x, S.eqP r x * u x) / 2 := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun x _ => by ring
                  _ = 0 := by rw [hsum_u, zero_div]
              · calc
                  ∑ x, S.eqP r x * (w x / 2) = (∑ x, S.eqP r x * w x) / 2 := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun x _ => by ring
                  _ = 0 := by rw [hsum_w, zero_div]
      _ = 0 := rebitMat_zero
  · intro e
    have hc_nn : 0 ≤ c e := (hβ h00).1 e
    refine rebitMat_posSemidef hc_nn ?_
    set r : ℝ := Real.sqrt ((a e) ^ 2 + (b e) ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = (a e) ^ 2 + (b e) ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr0 : r = 0
    · rw [← hr_sq, hr0, zero_pow (by norm_num)]
      exact sq_nonneg (c e)
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      let z : ℝ × ℝ := (-a e / r, -b e / r)
      have hz_mem : z ∈ unitDisk := by
        change (-a e / r) ^ 2 + (-b e / r) ^ 2 ≤ 1
        have h1 : (-a e / r) ^ 2 + (-b e / r) ^ 2 = ((a e) ^ 2 + (b e) ^ 2) / r ^ 2 := by ring
        rw [h1, ← hr_sq, div_self (pow_ne_zero 2 hr0)]
      have hge : 0 ≤ β z e := (hβ hz_mem).1 e
      rw [hβ_eval z e] at hge
      have hval : c e + a e * (-a e / r) + b e * (-b e / r) = c e - r := by
        have hnum : a e * (-a e / r) + b e * (-b e / r) = -(((a e) ^ 2 + (b e) ^ 2) / r) := by ring
        rw [add_assoc, hnum, ← hr_sq, sq, mul_div_cancel_right₀ r hr0]
        ring
      have hrc : r ≤ c e := by linarith
      rw [← hr_sq]
      nlinarith
  · intro y
    have hsum0 := (hβ h00).2.1 y
    have hsum1 := (hβ h10).2.1 y
    have hsum2 := (hβ h01).2.1 y
    have hsum_c : ∑ k : Fin (S.o y), c ⟨y, k⟩ = 1 := by
      simpa [hβ_eval] using hsum0
    have hsum_a : ∑ k : Fin (S.o y), a ⟨y, k⟩ = 0 := by
      have h1 : ∑ k : Fin (S.o y), (c ⟨y, k⟩ + a ⟨y, k⟩) = 1 := by
        simpa [hβ_eval] using hsum1
      rw [Finset.sum_add_distrib, hsum_c] at h1
      linarith
    have hsum_b : ∑ k : Fin (S.o y), b ⟨y, k⟩ = 0 := by
      have h2 : ∑ k : Fin (S.o y), (c ⟨y, k⟩ + b ⟨y, k⟩) = 1 := by
        simpa [hβ_eval] using hsum2
      rw [Finset.sum_add_distrib, hsum_c] at h2
      linarith
    rw [rebitMat_sum, hsum_c, hsum_a, hsum_b, rebitMat_one]
  · intro s
    have hsum0 := (hβ h00).2.2 s
    have hsum1 := (hβ h10).2.2 s
    have hsum2 := (hβ h01).2.2 s
    have hsum_c : ∑ e : S.EffectIdx, S.eqM s e * c e = 0 := by
      simpa [hβ_eval] using hsum0
    have hsum_a : ∑ e : S.EffectIdx, S.eqM s e * a e = 0 := by
      have h1 : ∑ e : S.EffectIdx, S.eqM s e * (c e + a e) = 0 := by
        simpa [hβ_eval] using hsum1
      have h1' : (∑ e, S.eqM s e * c e) + (∑ e, S.eqM s e * a e) = 0 := by
        simpa [mul_add, Finset.sum_add_distrib] using h1
      linarith
    have hsum_b : ∑ e : S.EffectIdx, S.eqM s e * b e = 0 := by
      have h2 : ∑ e : S.EffectIdx, S.eqM s e * (c e + b e) = 0 := by
        simpa [hβ_eval] using hsum2
      have h2' : (∑ e, S.eqM s e * c e) + (∑ e, S.eqM s e * b e) = 0 := by
        simpa [mul_add, Finset.sum_add_distrib] using h2
      linarith
    calc
      ∑ e : S.EffectIdx, (S.eqM s e : ℂ) • rebitMat (c e) (a e) (b e)
          = ∑ e : S.EffectIdx,
              rebitMat (S.eqM s e * c e) (S.eqM s e * a e) (S.eqM s e * b e) := by
              refine Finset.sum_congr rfl fun e _ => rebitMat_smul _ _ _ _
      _ = rebitMat (∑ e, S.eqM s e * c e)
                   (∑ e, S.eqM s e * a e)
                   (∑ e, S.eqM s e * b e) := rebitMat_sum _ _ _ _
      _ = 0 := by rw [hsum_c, hsum_a, hsum_b, rebitMat_zero]
  · intro x e
    dsimp only
    rw [rebitMat_trace_mul, hβ_eval (α (S.prepVec x)) e]
    congr 1
    dsimp [u, w]
    ring

/-- Any behaviour factoring affinely through the closed unit disk `D₂` is realisable on a single
qubit (`S.QubitSet`). -/
theorem disk_factor_mem_qubitSet (S : ContextualityScenario)
    (α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ))
    (β : (ℝ × ℝ) →ᵃ[ℝ] (S.EffectIdx → ℝ))
    (hα : Set.MapsTo α S.SigmaP unitDisk)
    (hβ : Set.MapsTo β unitDisk S.XiM) :
    (fun x => β (α (S.prepVec x))) ∈ S.QubitSet := by
  rcases disk_factor_mem_real_qubit S α β hα hβ with
    ⟨ρ, E, hρ_psd, hρ_tr, hρ_eq, _, hE_psd, hE_sum, hE_eq, _, hborn⟩
  exact ⟨by norm_num, ρ, E, hρ_psd, hρ_tr, hρ_eq, hE_psd, hE_sum, hE_eq, hborn⟩

/-! ### 5. Sufficiency direction: `Ξ_M = ∅` or simplex implies `NC(𝕊) = C(𝕊)` -/

/-- Any finite affinely independent family `v : Fin (n + 1) → E` in a real vector space admits an
affine barycentric-coordinate extension `b : E →ᵃ[ℝ] (Fin (n + 1) → ℝ)` such that `b (v i) = e_i`,
and for every `s ∈ conv(v)`, `b s` is a probability vector with `s = ∑ i, b s i • v i`. -/
lemma exists_barycentric_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {v : Fin (n + 1) → E} (hv : AffineIndependent ℝ v) :
    ∃ b : E →ᵃ[ℝ] (Fin (n + 1) → ℝ),
      (∀ i, b (v i) = Pi.single i 1) ∧
      (∀ s ∈ convexHull ℝ (Set.range v),
        (∀ i, 0 ≤ b s i) ∧ (∑ i, b s i = 1) ∧ s = ∑ i, b s i • v i) := by
  let ι := {i : Fin (n + 1) // i ≠ 0}
  let w : ι → E := fun i => v i.1 -ᵥ v 0
  have hw : LinearIndependent ℝ w :=
    (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  let f : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ w
  have hf_inj : Function.Injective f := by
    rw [Fintype.linearIndependent_iff] at hw
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    ext i
    exact hw g hg i
  obtain ⟨L, hLw⟩ : ∃ L : E →ₗ[ℝ] (ι → ℝ), ∀ j : ι, L (v j.1 - v 0) = Pi.single j 1 := by
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range f)
    refine ⟨LinearMap.linearProjOfIsCompl q f hf_inj hq, fun j => ?_⟩
    have hfj : f (Pi.single j 1) = v j.1 - v 0 := by
      simp [f, w, Fintype.linearCombination_apply, Pi.single_apply]
    rw [← hfj]
    exact LinearMap.linearProjOfIsCompl_apply_left q f hf_inj hq (Pi.single j 1)
  let bLin : E →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun x i =>
        if hi : i = 0 then -(∑ j : ι, L x j) else L x ⟨i, hi⟩
      map_add' := fun x y => by
        ext i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceDIte, map_add, Pi.add_apply, Finset.sum_add_distrib]
          ring
        · simp only [hi, ↓reduceDIte, map_add, Pi.add_apply]
      map_smul' := fun t x => by
        ext i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]
          ring
        · simp only [hi, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let b : E →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun s i =>
        if hi : i = 0 then 1 - ∑ j : ι, L (s - v 0) j else L (s - v 0) ⟨i, hi⟩
      linear := bLin
      map_vadd' := fun s x => by
        ext i
        change (if hi : i = 0 then 1 - ∑ j : ι, L ((x + s) - v 0) j else L ((x + s) - v 0) ⟨i, hi⟩) =
          bLin x i + (if hi : i = 0 then 1 - ∑ j : ι, L (s - v 0) j else L (s - v 0) ⟨i, hi⟩)
        have hsub : (x + s) - v 0 = x + (s - v 0) := by abel
        rw [hsub, map_add]
        by_cases hi : i = 0
        · simp only [hi, ↓reduceDIte, bLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
            Finset.sum_add_distrib]
          ring
        · simp only [hi, ↓reduceDIte, bLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply] }
  have hb_zero : ∀ s : E, b s 0 = 1 - ∑ j : ι, L (s - v 0) j := fun s => by
    change (if hi : (0 : Fin (n + 1)) = 0 then 1 - ∑ j : ι, L (s - v 0) j else L (s - v 0) ⟨0, hi⟩) = _
    simp
  have hb_ne : ∀ (s : E) {i : Fin (n + 1)} (hi : i ≠ 0), b s i = L (s - v 0) ⟨i, hi⟩ := fun s i hi => by
    change (if h : i = 0 then 1 - ∑ j : ι, L (s - v 0) j else L (s - v 0) ⟨i, h⟩) = _
    simp [hi]
  have hb_sum : ∀ s : E, ∑ i : Fin (n + 1), b s i = 1 := by
    intro s
    rw [← Finset.add_sum_erase Finset.univ (fun i => b s i) (Finset.mem_univ (0 : Fin (n + 1)))]
    have hrest :
        ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), b s i = ∑ j : ι, L (s - v 0) j := by
      refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact congr_arg Subtype.val h
      · intro j _
        exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
      · intro i hi
        exact hb_ne s (Finset.mem_erase.mp hi).1
    rw [hb_zero s, hrest]
    ring
  have hb_v : ∀ i : Fin (n + 1), b (v i) = Pi.single i 1 := by
    intro i
    ext k
    by_cases hi : i = 0
    · subst hi
      by_cases hk : k = 0
      · subst hk
        rw [hb_zero, sub_self, map_zero]
        simp
      · rw [hb_ne _ hk, sub_self, map_zero, Pi.zero_apply, Pi.single_eq_of_ne hk]
    · have hLi := hLw ⟨i, hi⟩
      by_cases hk : k = 0
      · subst hk
        have hsum1 : ∑ j : ι, L (v i - v 0) j = 1 := by
          rw [hLi]
          simp [Pi.single_apply]
        rw [hb_zero, hsum1, sub_self, Pi.single_eq_of_ne (Ne.symm hi)]
      · rw [hb_ne _ hk, hLi]
        by_cases hki : k = i
        · subst hki
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · have hne : (⟨k, hk⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hki (congr_arg Subtype.val h)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hki]
  refine ⟨b, hb_v, ?_⟩
  let T : Set E := {s | (∀ i, 0 ≤ b s i) ∧ s = ∑ i, b s i • v i}
  have hT_conv : Convex ℝ T := by
    intro s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁ hc₂ hc12
    have hb_aff : b (c₁ • s₁ + c₂ • s₂) = c₁ • b s₁ + c₂ • b s₂ :=
      affineMap_convex_comb b hc12
    refine ⟨?_, ?_⟩
    · intro i
      rw [hb_aff]
      exact add_nonneg (mul_nonneg hc₁ (hs₁.1 i)) (mul_nonneg hc₂ (hs₂.1 i))
    · rw [hb_aff]
      calc
        c₁ • s₁ + c₂ • s₂
            = c₁ • (∑ i, b s₁ i • v i) + c₂ • (∑ i, b s₂ i • v i) := by
                rw [← hs₁.2, ← hs₂.2]
        _ = ∑ i, (c₁ * b s₁ i + c₂ * b s₂ i) • v i := by
                rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]
        _ = ∑ i, (c₁ • b s₁ + c₂ • b s₂) i • v i := by
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsub : Set.range v ⊆ T := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · intro k
      rw [hb_v i]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    · simp [hb_v i, Pi.single_apply]
  have hhull : convexHull ℝ (Set.range v) ⊆ T := convexHull_min hsub hT_conv
  intro s hs
  exact ⟨(hhull hs).1, hb_sum s, (hhull hs).2⟩

/-- An affine map preserves affine combinations whose weights sum to `1`. -/
private lemma affineMap_sum_smul {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Fintype ι]
    (f : E →ᵃ[ℝ] F) (w : ι → ℝ) (v : ι → E) (hw : ∑ i, w i = 1) :
    f (∑ i, w i • v i) = ∑ i, w i • f (v i) := by
  have hf : ∀ x : E, f x = f.linear x + f 0 := fun x => by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  calc
    f (∑ i, w i • v i)
        = f.linear (∑ i, w i • v i) + f 0 := hf _
    _ = (∑ i, w i • f.linear (v i)) + (∑ i, w i) • f 0 := by
          rw [map_sum, hw, one_smul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => map_smul f.linear (w i) (v i)
    _ = ∑ i, w i • (f.linear (v i) + f 0) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm
    _ = ∑ i, w i • f (v i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hf (v i)]

/-- Sufficiency direction of OpenContexts Problem #36: if `Ξ_M = ∅`, or `Σ_P` is a geometric
simplex, or `Ξ_M` is a geometric simplex, then every operational behaviour is noncontextual. -/
theorem simplex_or_empty_implies_nc_eq_operational (S : ContextualityScenario)
    (h : S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM) :
    S.NoncontextualSet = S.OperationalSet := by
  apply Set.Subset.antisymm
  · exact (nc_subset_quantum S).trans (quantum_subset_operational S)
  · intro p hp
    rw [operational_iff_affineMap] at hp
    rcases hp with ⟨Φ, hmap, hΦ⟩
    rcases h with hEmpty | hSimpP | hSimpM
    · exfalso
      have hmem : Φ (S.prepVec ⟨0, S.hnP⟩) ∈ S.XiM :=
        hmap (subset_convexHull ℝ (Set.range S.prepVec) (Set.mem_range_self _))
      rw [hEmpty] at hmem
      exact hmem
    · rcases hSimpP with ⟨n, v, hv, hP⟩
      obtain ⟨b, _hbv, hb⟩ := exists_barycentric_affineMap hv
      rw [noncontextual_iff_simplex_factor]
      refine ⟨n + 1, b, fun l => Φ (v l), ?_, ?_, ?_⟩
      · intro s hs
        rw [hP] at hs
        exact ⟨(hb s hs).1, (hb s hs).2.1⟩
      · intro l
        apply hmap
        rw [hP]
        exact subset_convexHull ℝ (Set.range v) (Set.mem_range_self l)
      · intro x e
        have hx : S.prepVec x ∈ convexHull ℝ (Set.range v) := by
          rw [← hP]
          exact subset_convexHull ℝ (Set.range S.prepVec) (Set.mem_range_self x)
        have hrepr := (hb (S.prepVec x) hx).2.2
        have hsum1 := (hb (S.prepVec x) hx).2.1
        have hΦx : Φ (S.prepVec x) = ∑ l, b (S.prepVec x) l • Φ (v l) := by
          conv_lhs => rw [hrepr]
          exact affineMap_sum_smul Φ (fun l => b (S.prepVec x) l) v hsum1
        rw [← hΦ x, hΦx]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · rcases hSimpM with ⟨n, w, hw, hM⟩
      obtain ⟨b, _hbw, hb⟩ := exists_barycentric_affineMap hw
      rw [noncontextual_iff_simplex_factor]
      refine ⟨n + 1, b.comp Φ, w, ?_, ?_, ?_⟩
      · intro s hs
        have hΦs : Φ s ∈ convexHull ℝ (Set.range w) := by
          rw [← hM]
          exact hmap hs
        exact ⟨(hb (Φ s) hΦs).1, (hb (Φ s) hΦs).2.1⟩
      · intro l
        rw [hM]
        exact subset_convexHull ℝ (Set.range w) (Set.mem_range_self l)
      · intro x e
        have hΦx : Φ (S.prepVec x) ∈ convexHull ℝ (Set.range w) := by
          rw [← hM]
          exact hmap (subset_convexHull ℝ (Set.range S.prepVec) (Set.mem_range_self x))
        have hrepr := (hb (Φ (S.prepVec x)) hΦx).2.2
        rw [← hΦ x]
        conv_lhs => rw [hrepr]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### 6. T1 Controls -/

/-- T1 Control 1a (single-qubit concrete state/effect check):
for `α(p) = (1, 0)` we get `ρ = (I + σ_x)/2`, which is positive semidefinite with trace `1` and
eigenvalues `0` and `1` (eigenvectors `![1, -1]` and `![1, 1]`), and for
`β(u, w) = ((1+u)/2, (1-u)/2)` we get `E₀ = (I + σ_x)/2`, `E₁ = (I - σ_x)/2` with
`E₀ + E₁ = I`, `Tr(ρ E₀) = 1`, and `Tr(ρ E₁) = 0`. -/
theorem control_single_qubit_state_effect :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := rebitMat (1 / 2) (1 / 2) 0
    let E₀ : Matrix (Fin 2) (Fin 2) ℂ := rebitMat (1 / 2) (1 / 2) 0
    let E₁ : Matrix (Fin 2) (Fin 2) ℂ := rebitMat (1 / 2) (-(1 / 2)) 0
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ρ *ᵥ ![1, -1] = 0 ∧ ρ *ᵥ ![1, 1] = ![1, 1] ∧
    E₀.PosSemidef ∧ E₁.PosSemidef ∧ E₀ + E₁ = 1 ∧
    (ρ * E₀).trace = 1 ∧ (ρ * E₁).trace = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rebitMat_posSemidef (by norm_num) (by norm_num)
  · rw [rebitMat_trace]; norm_num
  · ext i; fin_cases i <;> simp [rebitMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [rebitMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · exact rebitMat_posSemidef (by norm_num) (by norm_num)
  · exact rebitMat_posSemidef (by norm_num) (by norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rebitMat] <;> ring
  · rw [rebitMat_trace_mul]; norm_num
  · rw [rebitMat_trace_mul]; norm_num

/-- Trivial scenario with 1 preparation and 1 binary measurement (no operational equivalences). -/
def trivialBinaryScenario : ContextualityScenario where
  nP := 1
  hnP := Nat.one_pos
  nM := 1
  hnM := Nat.one_pos
  o := fun _ => 2
  ho := fun _ => Nat.two_pos
  rP := 0
  eqP := Fin.elim0
  heqP := fun r => Fin.elim0 r
  rM := 0
  eqM := Fin.elim0

/-- T1 Control 1b (single-qubit disk-factorisation check):
on `trivialBinaryScenario`, the constant map `α(p) = (1, 0)` and `β(u, w) = ((1+u)/2, (1-u)/2)`
produce a behaviour in `QubitSet` assigning probability `1` to outcome `0` and `0` to outcome `1`. -/
theorem control_single_qubit_disk_factor :
    ∃ p ∈ trivialBinaryScenario.QubitSet,
      p ⟨0, Nat.one_pos⟩ ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.two_pos⟩⟩ = 1 ∧
      p ⟨0, Nat.one_pos⟩ ⟨⟨0, Nat.one_pos⟩, ⟨1, by decide⟩⟩ = 0 := by
  let S := trivialBinaryScenario
  let α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.const ℝ S.prepQuot ((1 : ℝ), (0 : ℝ))
  let β : (ℝ × ℝ) →ᵃ[ℝ] (S.EffectIdx → ℝ) :=
    { toFun := fun z e => if e.2.1 = 0 then (1 + z.1) / 2 else (1 - z.1) / 2
      linear :=
        { toFun := fun z e => if e.2.1 = 0 then z.1 / 2 else -(z.1 / 2)
          map_add' := fun z₁ z₂ => by
            ext e
            by_cases h : e.2.1 = 0 <;> simp [h] <;> ring
          map_smul' := fun t z => by
            ext e
            by_cases h : e.2.1 = 0 <;> simp [h] <;> ring }
      map_vadd' := fun z₁ z₂ => by
        ext e
        change (if e.2.1 = 0 then (1 + (z₂.1 + z₁.1)) / 2 else (1 - (z₂.1 + z₁.1)) / 2) =
          (if e.2.1 = 0 then z₂.1 / 2 else -(z₂.1 / 2)) +
          (if e.2.1 = 0 then (1 + z₁.1) / 2 else (1 - z₁.1) / 2)
        by_cases h : e.2.1 = 0 <;> simp [h] <;> ring }
  have hα : Set.MapsTo α S.SigmaP unitDisk := by
    intro _ _
    simp [α, unitDisk]
  have hβ : Set.MapsTo β unitDisk S.XiM := by
    intro z hz
    simp only [unitDisk, Set.mem_ofPred_eq] at hz
    have hz1_le : z.1 ≤ 1 := by nlinarith [sq_nonneg z.2]
    have hz1_ge : -1 ≤ z.1 := by nlinarith [sq_nonneg z.2]
    refine ⟨?_, ?_, fun s => Fin.elim0 s⟩
    · intro e
      change 0 ≤ if e.2.1 = 0 then (1 + z.1) / 2 else (1 - z.1) / 2
      by_cases h : e.2.1 = 0 <;> simp [h] <;> linarith
    · intro y
      have hy : y = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp y.2)
      subst hy
      change ∑ b : Fin 2, (if b.1 = 0 then (1 + z.1) / 2 else (1 - z.1) / 2) = 1
      simp [Fin.sum_univ_two]
      ring
  refine ⟨fun x => β (α (S.prepVec x)), disk_factor_mem_qubitSet S α β hα hβ, ?_, ?_⟩
  · change (if (0 : ℕ) = 0 then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1
    norm_num
  · change (if (1 : ℕ) = 0 then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0
    norm_num

/-- Construction of a scenario where all `nP` preparations are operationally equated to `P_0`
via `rP = nP - 1` equivalences `P_{r+1} - P_0 ≃ 0`. -/
def allPrepsEquatedScenario (nP : ℕ) (hnP : 0 < nP) (nM : ℕ) (hnM : 0 < nM)
    (o : Fin nM → ℕ) (ho : ∀ y, 0 < o y)
    (rM : ℕ) (eqM : Fin rM → ((Σ y : Fin nM, Fin (o y)) → ℝ)) : ContextualityScenario where
  nP := nP
  hnP := hnP
  nM := nM
  hnM := hnM
  o := o
  ho := ho
  rP := nP - 1
  eqP := fun r =>
    Pi.single (⟨r.1 + 1, by omega⟩ : Fin nP) (1 : ℝ) - Pi.single ⟨0, hnP⟩ (1 : ℝ)
  heqP := fun r => by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  rM := rM
  eqM := eqM

/-- T1 Control 2 (0-simplex control): when all preparations are equated (`rP = nP - 1`, `P_x ≃ P_0`),
`SigmaP` is a singleton (0-simplex) and `NC(𝕊) = C(𝕊)`. -/
theorem control_zero_simplex_all_equated (nP : ℕ) (hnP : 0 < nP) (nM : ℕ) (hnM : 0 < nM)
    (o : Fin nM → ℕ) (ho : ∀ y, 0 < o y)
    (rM : ℕ) (eqM : Fin rM → ((Σ y : Fin nM, Fin (o y)) → ℝ)) :
    let S := allPrepsEquatedScenario nP hnP nM hnM o ho rM eqM
    S.SigmaP = {S.prepVec ⟨0, S.hnP⟩} ∧
    IsGeometricSimplex S.SigmaP ∧
    S.NoncontextualSet = S.OperationalSet := by
  intro S
  have hall : ∀ x : Fin S.nP, S.prepVec x = S.prepVec ⟨0, S.hnP⟩ := by
    intro x
    by_cases hx : x.1 = 0
    · have hxeq : x = ⟨0, S.hnP⟩ := Fin.ext hx
      rw [hxeq]
    · have hx_lt : x.1 < nP := x.2
      let r : Fin S.rP := ⟨x.1 - 1, by change x.1 - 1 < nP - 1; omega⟩
      have hxr : (⟨r.1 + 1, by change (x.1 - 1) + 1 < nP; omega⟩ : Fin S.nP) = x :=
        Fin.ext (by dsimp [r]; omega)
      have hdiff :
          (Pi.single x (1 : ℝ) : Fin S.nP → ℝ) - Pi.single ⟨0, S.hnP⟩ (1 : ℝ) ∈ S.prepSubspace := by
        have hmem : S.eqP r ∈ S.prepSubspace := Submodule.subset_span (Set.mem_range_self r)
        have heq : S.eqP r =
            (Pi.single x (1 : ℝ) : Fin S.nP → ℝ) - Pi.single ⟨0, S.hnP⟩ (1 : ℝ) := by
          change (Pi.single (⟨r.1 + 1, by change (x.1 - 1) + 1 < nP; omega⟩ : Fin S.nP) (1 : ℝ) :
              Fin S.nP → ℝ) - Pi.single ⟨0, S.hnP⟩ (1 : ℝ) = _
          rw [hxr]
        rwa [heq] at hmem
      exact (Submodule.Quotient.eq S.prepSubspace).mpr hdiff
  have hrange : Set.range S.prepVec = {S.prepVec ⟨0, S.hnP⟩} := by
    ext q
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact hall x
    · rintro rfl; exact ⟨⟨0, S.hnP⟩, rfl⟩
  have hSigma : S.SigmaP = {S.prepVec ⟨0, S.hnP⟩} := by
    rw [ContextualityScenario.SigmaP, hrange, convexHull_singleton]
  have hSimp : IsGeometricSimplex S.SigmaP := by
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨0, fun _ => S.prepVec ⟨0, S.hnP⟩, affineIndependent_of_subsingleton ℝ _, ?_⟩
    rw [hSigma, Set.range_const, convexHull_singleton]
  exact ⟨hSigma, hSimp, simplex_or_empty_implies_nc_eq_operational S (Or.inr (Or.inl hSimp))⟩

end Contextuality
