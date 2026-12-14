module

public import Contextuality.Math.AntipodalNonFace
public import Contextuality.Problem36.T1_AffineQubit
public import Contextuality.Problem36.T4_DirectCriterion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# T3_MainTheorem: Complete Resolution of OpenContexts Problem #36 (Theorem 1)

Assembles the full resolution of OpenContexts Problem #36:
1. Polytopality of `Σ_P` and `Ξ_M`: `isVPolytope_sigmaP` and `isVPolytope_xiM`.
2. Core constructive separation (`non_simplex_implies_qubit_contextual`): whenever `Ξ_M ≠ ∅` and
   neither `Σ_P` nor `Ξ_M` is a geometric simplex, constructs affine maps `α : Σ_P → D₂` and
   `β_τ : D₂ → Ξ_M` (using `antipodal_nonface_lemma` twice), yielding a single-qubit behaviour
   `p_τ ∈ S.QubitSet` that violates an explicit linear noncontextuality inequality for `τ > 0`
   sufficiently small.
3. **Theorem 1 (`main_theorem_problem36`):** Four-way equivalence of
   - `S.NoncontextualSet = S.OperationalSet`,
   - `S.QuantumSet = S.NoncontextualSet`,
   - `S.QubitSet ⊆ S.NoncontextualSet`,
   - `S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM`,
   together with the individual equivalences `nc_eq_operational_iff`, `quantum_eq_nc_iff`,
   `qubit_subset_nc_iff`, and `contextual_iff_qubit_contextual`.
4. **Combined Direct Algebraic Criterion (`nc_eq_operational_iff_direct_criterion`,
   `quantum_eq_nc_iff_direct_criterion`):** Combines Theorem 1 with Theorem 2 from
   `T4_DirectCriterion.lean` to characterise contextuality directly in terms of `(E_P, E_M)`.
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder

/-! ### 1. V-Polytopality of `Σ_P` and `Ξ_M` -/

/-- The preparation polytope `Σ_P = conv{p_1, …, p_{n_P}}` is a V-polytope in `S.prepQuot`. -/
theorem isVPolytope_sigmaP (S : ContextualityScenario) : IsVPolytope S.SigmaP := by
  classical
  refine ⟨Finset.univ.image S.prepVec, ?_⟩
  simp [ContextualityScenario.SigmaP]

/-- The measurement response polytope `Ξ_M` is a bounded H-polytope in `S.EffectIdx → ℝ`, hence a
V-polytope by Minkowski–Weyl duality (`isVPolytope_iff_isBoundedHPolytope`). -/
theorem isVPolytope_xiM (S : ContextualityScenario) : IsVPolytope S.XiM := by
  classical
  rw [isVPolytope_iff_isBoundedHPolytope]
  -- Define the finitely many affine inequalities cutting out `S.XiM`
  let fNN (e : S.EffectIdx) : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun ξ => ξ e
      linear := LinearMap.proj e
      map_vadd' := fun _ _ => by simp [vadd_eq_add, add_comm] }
  let fNormGe (y : Fin S.nM) : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun ξ => (∑ b : Fin (S.o y), ξ ⟨y, b⟩) - 1
      linear :=
        { toFun := fun ξ => ∑ b : Fin (S.o y), ξ ⟨y, b⟩
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Finset.sum_add_distrib]
        ring }
  let fNormLe (y : Fin S.nM) : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun ξ => 1 - ∑ b : Fin (S.o y), ξ ⟨y, b⟩
      linear :=
        { toFun := fun ξ => -(∑ b : Fin (S.o y), ξ ⟨y, b⟩)
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]; ring
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Finset.sum_add_distrib]
        ring }
  let fEqGe (s : Fin S.rM) : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun ξ => ∑ e : S.EffectIdx, S.eqM s e * ξ e
      linear :=
        { toFun := fun ξ => ∑ e : S.EffectIdx, S.eqM s e * ξ e
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          mul_add, Finset.sum_add_distrib] }
  let fEqLe (s : Fin S.rM) : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun ξ => -(∑ e : S.EffectIdx, S.eqM s e * ξ e)
      linear :=
        { toFun := fun ξ => -(∑ e : S.EffectIdx, S.eqM s e * ξ e)
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun _ _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun _ _ => by ring }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
        ring }
  let F : Finset ((S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ) :=
    (Finset.univ.image fNN) ∪
    (Finset.univ.image fNormGe) ∪
    (Finset.univ.image fNormLe) ∪
    (Finset.univ.image fEqGe) ∪
    (Finset.univ.image fEqLe)
  constructor
  · refine ⟨F, ?_⟩
    ext ξ
    simp only [ContextualityScenario.XiM, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, hnorm, heq⟩ f hf
      simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((((⟨e, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩)
      · exact hnn e
      · change 0 ≤ (∑ b : Fin (S.o y), ξ ⟨y, b⟩) - 1; linarith [hnorm y]
      · change 0 ≤ 1 - ∑ b : Fin (S.o y), ξ ⟨y, b⟩; linarith [hnorm y]
      · change 0 ≤ ∑ e, S.eqM s e * ξ e; linarith [heq s]
      · change 0 ≤ -(∑ e, S.eqM s e * ξ e); linarith [heq s]
    · intro hF
      have hmem : ∀ f, f ∈ F → 0 ≤ f ξ := hF
      refine ⟨fun e => ?_, fun y => ?_, fun s => ?_⟩
      · exact hmem (fNN e) (by simp [F])
      · have h1 : 0 ≤ fNormGe y ξ := hmem (fNormGe y) (by simp [F])
        have h2 : 0 ≤ fNormLe y ξ := hmem (fNormLe y) (by simp [F])
        change 0 ≤ (∑ b : Fin (S.o y), ξ ⟨y, b⟩) - 1 at h1
        change 0 ≤ 1 - ∑ b : Fin (S.o y), ξ ⟨y, b⟩ at h2
        linarith
      · have h1 : 0 ≤ fEqGe s ξ := hmem (fEqGe s) (by simp [F])
        have h2 : 0 ≤ fEqLe s ξ := hmem (fEqLe s) (by simp [F])
        change 0 ≤ ∑ e, S.eqM s e * ξ e at h1
        change 0 ≤ -(∑ e, S.eqM s e * ξ e) at h2
        linarith
  · intro ℓ
    refine ⟨∑ e : S.EffectIdx, |ℓ (Pi.single e (1 : ℝ))|, fun ξ hξ => ?_⟩
    have hξ_eq : ξ = ∑ e : S.EffectIdx, ξ e • Pi.single e (1 : ℝ) := by
      ext e'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hξ_eq]
    rw [map_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [map_smul, smul_eq_mul]
    have hnn : 0 ≤ ξ e := hξ.1 e
    have hle1 : ξ e ≤ 1 := by
      rcases e with ⟨y, b⟩
      have hsingle : ξ ⟨y, b⟩ ≤ ∑ b' : Fin (S.o y), ξ ⟨y, b'⟩ :=
        Finset.single_le_sum (fun b' _ => hξ.1 ⟨y, b'⟩) (Finset.mem_univ b)
      linarith [hξ.2.1 y]
    calc ξ e * ℓ (Pi.single e 1)
        ≤ ξ e * |ℓ (Pi.single e 1)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hnn
      _ ≤ 1 * |ℓ (Pi.single e 1)| :=
          mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |ℓ (Pi.single e 1)| := one_mul _

/-! ### 2. Non-Simplex Scenarios Admit Single-Qubit Contextuality -/

/-- Helper: two affine maps agreeing on a generating set agree on its convex hull. -/
private lemma affineMap_eq_on_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (f g : E →ᵃ[ℝ] F) {s : Set E} (h : ∀ x ∈ s, f x = g x) :
    ∀ x ∈ convexHull ℝ s, f x = g x := by
  have hconv : Convex ℝ {x : E | f x = g x} := by
    intro x hx y hy a b _ _ hab
    change f (a • x + b • y) = g (a • x + b • y)
    have hcomb : ∀ (φ : E →ᵃ[ℝ] F), φ (a • x + b • y) = a • φ x + b • φ y := by
      intro φ
      have h0 : ∀ v : E, φ v = φ.linear v + φ 0 := fun v => by
        simpa [vadd_eq_add, add_comm] using φ.map_vadd 0 v
      rw [h0 (a • x + b • y), h0 x, h0 y, map_add, map_smul, map_smul, smul_add, smul_add]
      have h1 : a • φ 0 + b • φ 0 = φ 0 := by rw [← add_smul, hab, one_smul]
      calc a • φ.linear x + b • φ.linear y + φ 0
          = a • φ.linear x + b • φ.linear y + (a • φ 0 + b • φ 0) := by rw [h1]
        _ = (a • φ.linear x + a • φ 0) + (b • φ.linear y + b • φ 0) := by abel
    rw [hcomb f, hcomb g, hx, hy]
  exact convexHull_min (fun x hx => h x hx) hconv

/-- **Core Constructive Separation:**
Writeup: Theorem 1 (finite noncontextuality inequality and real-qubit violation), §4 Steps 1–3.
If `Ξ_M` is nonempty and neither `Σ_P` nor `Ξ_M` is a geometric simplex, then `S` admits a
single-qubit (real-qubit) quantum behaviour outside `S.NoncontextualSet`, witnessed by an explicit
linear noncontextuality inequality. -/
theorem non_simplex_implies_real_qubit_linear_witness (S : ContextualityScenario)
    (hXi : S.XiM.Nonempty)
    (hP : ¬ IsGeometricSimplex S.SigmaP)
    (hQ : ¬ IsGeometricSimplex S.XiM) :
    ∃ (coeff : Fin S.nP → S.EffectIdx → ℝ) (bound : ℝ),
      (∀ p ∈ S.NoncontextualSet, ∑ x, ∑ e, coeff x e * p x e ≤ bound) ∧
      ∃ (p : S.Behavior)
        (ρ : Fin S.nP → Matrix (Fin 2) (Fin 2) ℂ)
        (E : S.EffectIdx → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x, (ρ x).PosSemidef) ∧
        (∀ x, (ρ x).trace = 1) ∧
        (∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0) ∧
        (∀ x i j, (ρ x i j).im = 0 ∧ ρ x i j = ρ x j i) ∧
        (∀ e, (E e).PosSemidef) ∧
        (∀ y, ∑ b' : Fin (S.o y), E ⟨y, b'⟩ = 1) ∧
        (∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0) ∧
        (∀ e i j, (E e i j).im = 0 ∧ E e i j = E e j i) ∧
        (∀ x e, (p x e : ℂ) = ((ρ x) * (E e)).trace) ∧
        bound < ∑ x, ∑ e, coeff x e * p x e := by
  classical
  have hSigma_poly : IsVPolytope S.SigmaP := isVPolytope_sigmaP S
  have hXi_poly : IsVPolytope S.XiM := isVPolytope_xiM S
  have hSigma_ne : S.SigmaP.Nonempty :=
    ⟨S.prepVec ⟨0, S.hnP⟩, subset_convexHull ℝ _ ⟨⟨0, S.hnP⟩, rfl⟩⟩
  -- Apply Lemma 1 (`antipodal_nonface_lemma`) to both `Σ_P` and `Ξ_M`
  obtain ⟨dP⟩ := antipodal_nonface_lemma hSigma_poly hSigma_ne hP
  obtain ⟨dQ⟩ := antipodal_nonface_lemma hXi_poly hXi hQ

  /- #### Step 1: Real-qubit preparation map `α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ)` -/
  let V_P : Finset S.prepQuot := Finset.univ.image S.prepVec
  have hSigma_eq : S.SigmaP = convexHull ℝ (V_P : Set S.prepQuot) := by
    simp [ContextualityScenario.SigmaP, V_P]
  let V_P_nz : Finset S.prepQuot := V_P.filter (fun s => dP.Y s ≠ 0)
  have hVP_nz_ne : V_P_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ht₁V : dP.t₁ ∈ convexHull ℝ (V_P : Set S.prepQuot) := hSigma_eq ▸ dP.t₁_mem
    rw [mem_convexHull_finset_iff] at ht₁V
    rcases ht₁V with ⟨w, _, hsum1, ht₁_eq⟩
    have hY0 : ∀ s ∈ V_P, dP.Y s = 0 := by
      intro s hs
      by_contra hne
      have hmem : s ∈ V_P_nz := Finset.mem_filter.mpr ⟨hs, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty s hmem
    have hYt₁ : dP.Y dP.t₁ = 0 := by
      rw [← ht₁_eq, affineMap_sum_smul hsum1 dP.Y]
      exact Finset.sum_eq_zero fun s hs => by rw [hY0 s hs, mul_zero]
    linarith [dP.Y_t₁]
  have hVP_strict : ∀ s ∈ V_P_nz, 0 < 1 - (dP.X s) ^ 2 := by
    intro s hs
    have hsV : s ∈ V_P := (Finset.mem_filter.mp hs).1
    have hsY : dP.Y s ≠ 0 := (Finset.mem_filter.mp hs).2
    have hsP : s ∈ S.SigmaP := hSigma_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hsV)
    have ⟨hlo, hhi⟩ := dP.X_mem_Icc s hsP
    have hne_neg : dP.X s ≠ -1 := fun h =>
      hsY (dP.Y_eq_zero s (Or.inl ⟨hsP, h⟩))
    have hne_pos : dP.X s ≠ 1 := fun h =>
      hsY (dP.Y_eq_zero s (Or.inr ⟨hsP, h⟩))
    have hlt1 : -1 < dP.X s := lt_of_le_of_ne hlo hne_neg.symm
    have hlt2 : dP.X s < 1 := lt_of_le_of_ne hhi hne_pos
    nlinarith
  obtain ⟨s₀, hs₀, hη₁_min⟩ :=
    V_P_nz.exists_min_image (fun s => Real.sqrt (1 - (dP.X s) ^ 2) / |dP.Y s|) hVP_nz_ne
  let η₁ : ℝ := Real.sqrt (1 - (dP.X s₀) ^ 2) / |dP.Y s₀|
  have hη₁_pos : 0 < η₁ :=
    div_pos (Real.sqrt_pos.mpr (hVP_strict s₀ hs₀))
      (abs_pos.mpr (Finset.mem_filter.mp hs₀).2)
  let α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun s => (dP.X s, η₁ * dP.Y s)
      linear :=
        { toFun := fun v => (dP.X.linear v, η₁ * dP.Y.linear v)
          map_add' := fun u v => by ext <;> simp [mul_add]
          map_smul' := fun r v => by ext <;> simp [smul_eq_mul]; ring }
      map_vadd' := fun p v => by
        ext
        · change dP.X (v + p) = dP.X.linear v + dP.X p
          rw [add_comm v p, affineMap_apply_add]; ring
        · change η₁ * dP.Y (v + p) = η₁ * dP.Y.linear v + η₁ * dP.Y p
          rw [add_comm v p, affineMap_apply_add]; ring }
  have hα_maps : Set.MapsTo α S.SigmaP unitDisk := by
    refine affineMap_mapsTo_convexHull α convex_unitDisk ?_
    rintro _ ⟨x, rfl⟩
    change (dP.X (S.prepVec x)) ^ 2 + (η₁ * dP.Y (S.prepVec x)) ^ 2 ≤ 1
    have hxP : S.prepVec x ∈ S.SigmaP := subset_convexHull ℝ _ ⟨x, rfl⟩
    have hxV : S.prepVec x ∈ V_P := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    by_cases hY0 : dP.Y (S.prepVec x) = 0
    · rw [hY0, mul_zero, zero_pow (by norm_num), add_zero]
      have ⟨hlo, hhi⟩ := dP.X_mem_Icc _ hxP
      nlinarith
    · have hx_nz : S.prepVec x ∈ V_P_nz := Finset.mem_filter.mpr ⟨hxV, hY0⟩
      have hle : η₁ ≤ Real.sqrt (1 - (dP.X (S.prepVec x)) ^ 2) / |dP.Y (S.prepVec x)| :=
        hη₁_min _ hx_nz
      have hmul : η₁ * |dP.Y (S.prepVec x)| ≤ Real.sqrt (1 - (dP.X (S.prepVec x)) ^ 2) :=
        (le_div_iff₀ (abs_pos.mpr hY0)).mp hle
      have hsq : (η₁ * dP.Y (S.prepVec x)) ^ 2 ≤ 1 - (dP.X (S.prepVec x)) ^ 2 := by
        have h1 : (η₁ * |dP.Y (S.prepVec x)|) ^ 2 ≤ (Real.sqrt (1 - (dP.X (S.prepVec x)) ^ 2)) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg hη₁_pos.le (abs_nonneg (dP.Y (S.prepVec x))),
            Real.sqrt_nonneg (1 - (dP.X (S.prepVec x)) ^ 2)]) hmul
        rw [Real.sq_sqrt (hVP_strict _ hx_nz).le] at h1
        have h2 : (η₁ * dP.Y (S.prepVec x)) ^ 2 = (η₁ * |dP.Y (S.prepVec x)|) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
        linarith
      linarith
  have hα_xNeg : α dP.xNeg = (-1, 0) := by
    ext
    · exact dP.X_xNeg
    · change η₁ * dP.Y dP.xNeg = 0
      rw [dP.Y_eq_zero dP.xNeg (Or.inl ⟨dP.xNeg_mem, dP.X_xNeg⟩), mul_zero]
  have hα_xPos : α dP.xPos = (1, 0) := by
    ext
    · exact dP.X_xPos
    · change η₁ * dP.Y dP.xPos = 0
      rw [dP.Y_eq_zero dP.xPos (Or.inr ⟨dP.xPos_mem, dP.X_xPos⟩), mul_zero]
  have hα_t₁ : α dP.t₁ = (dP.X dP.t₁, η₁) := by
    ext
    · rfl
    · change η₁ * dP.Y dP.t₁ = η₁
      rw [dP.Y_t₁, mul_one]

  /- #### Step 2: Real-qubit measurement map `β τ : (ℝ × ℝ) →ᵃ[ℝ] (S.EffectIdx → ℝ)` -/
  let mQ : S.EffectIdx → ℝ := (1 / 2 : ℝ) • dQ.xNeg + (1 / 2 : ℝ) • dQ.xPos
  let dQ_half : S.EffectIdx → ℝ := (1 / 2 : ℝ) • (dQ.xPos - dQ.xNeg)
  let vQ : S.EffectIdx → ℝ := dQ.t₁ - mQ
  let J_nz : Finset (Fin dQ.r) := Finset.univ.filter (fun j => (dQ.h j).linear vQ ≠ 0)
  have hJ_nz_ne : J_nz.Nonempty := by
    obtain ⟨j, hj⟩ := dQ.exists_h_linear_v_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀, hc_min⟩ :=
    J_nz.exists_min_image (fun j => dQ.h j mQ / |(dQ.h j).linear vQ|) hJ_nz_ne
  let c : ℝ := dQ.h j₀ mQ / |(dQ.h j₀).linear vQ|
  have hc_pos : 0 < c :=
    div_pos (dQ.h_mid_pos j₀) (abs_pos.mpr (Finset.mem_filter.mp hj₀).2)
  have hc_bound : ∀ j : Fin dQ.r, c * |(dQ.h j).linear vQ| ≤ dQ.h j mQ := by
    intro j
    by_cases h0 : (dQ.h j).linear vQ = 0
    · rw [h0, abs_zero, mul_zero]; exact (dQ.h_mid_pos j).le
    · have hj : j ∈ J_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      exact (le_div_iff₀ (abs_pos.mpr h0)).mp (hc_min j hj)
  let β : ℝ → ((ℝ × ℝ) →ᵃ[ℝ] (S.EffectIdx → ℝ)) := fun τ =>
    { toFun := fun p => mQ + ((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ
      linear :=
        { toFun := fun p => ((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ
          map_add' := fun p q => by
            simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul]
            abel
          map_smul' := fun r p => by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
              smul_smul]
            congr 1 <;> congr 1 <;> ring }
      map_vadd' := fun p q => by
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk,
          mul_add, add_smul]
        abel }
  have hβ_maps : ∀ τ : ℝ, 0 < τ → τ < 1 → Set.MapsTo (β τ) unitDisk S.XiM := by
    intro τ hτ_pos hτ_lt1 p hp
    apply dQ.mem_of_h_nonneg
    · -- `β τ p ∈ affineSpan ℝ {dQ.xNeg, dQ.xPos, dQ.t₁}`
      let S3 : Set (S.EffectIdx → ℝ) := {dQ.xNeg, dQ.xPos, dQ.t₁}
      have hxNeg_A : dQ.xNeg ∈ affineSpan ℝ S3 := subset_affineSpan ℝ S3 (by simp [S3])
      have hxPos_A : dQ.xPos ∈ affineSpan ℝ S3 := subset_affineSpan ℝ S3 (by simp [S3])
      have ht₁_A : dQ.t₁ ∈ affineSpan ℝ S3 := subset_affineSpan ℝ S3 (by simp [S3])
      have hmQ_A : mQ ∈ affineSpan ℝ S3 :=
        (affineSpan ℝ S3).convex hxNeg_A hxPos_A (by norm_num) (by norm_num) (by norm_num)
      have hdQ_dir : dQ_half ∈ (affineSpan ℝ S3).direction := by
        have hsub : dQ.xPos - dQ.xNeg ∈ (affineSpan ℝ S3).direction :=
          AffineSubspace.vsub_mem_direction hxPos_A hxNeg_A
        exact (affineSpan ℝ S3).direction.smul_mem (1 / 2 : ℝ) hsub
      have hvQ_dir : vQ ∈ (affineSpan ℝ S3).direction :=
        AffineSubspace.vsub_mem_direction ht₁_A hmQ_A
      have hdir : ((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ ∈
          (affineSpan ℝ S3).direction :=
        (affineSpan ℝ S3).direction.add_mem
          ((affineSpan ℝ S3).direction.smul_mem _ hdQ_dir)
          ((affineSpan ℝ S3).direction.smul_mem _ hvQ_dir)
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hmQ_A
      have heq : (((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ) +ᵥ mQ = β τ p := by
        change (((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ) + mQ =
          mQ + ((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ
        abel
      rwa [heq] at hmem
    · -- `∀ j, 0 ≤ dQ.h j (β τ p)` via Cauchy–Schwarz on `unitDisk`
      intro j
      have hval : dQ.h j (β τ p) =
          dQ.h j mQ + ((1 - τ) * (dQ.h j).linear dQ_half) * p.1 +
          (c * Real.sqrt τ * (dQ.h j).linear vQ) * p.2 := by
        change dQ.h j (mQ + ((1 - τ) * p.1) • dQ_half + (c * Real.sqrt τ * p.2) • vQ) = _
        rw [affineMap_apply_add, affineMap_apply_add,
          map_smul (dQ.h j).linear ((1 - τ) * p.1) dQ_half,
          map_smul (dQ.h j).linear (c * Real.sqrt τ * p.2) vQ, smul_eq_mul, smul_eq_mul]
        ring
      rw [hval]
      set A : ℝ := (1 - τ) * (dQ.h j).linear dQ_half
      set B : ℝ := c * Real.sqrt τ * (dQ.h j).linear vQ
      have hCS : (A * p.1 + B * p.2) ^ 2 ≤ (A ^ 2 + B ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
        nlinarith [sq_nonneg (A * p.2 - B * p.1)]
      have hp_disk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
      have hAB_sq : (A * p.1 + B * p.2) ^ 2 ≤ A ^ 2 + B ^ 2 := by
        nlinarith [sq_nonneg A, sq_nonneg B]
      have hmid_eq : dQ.h j mQ = (1 / 2 : ℝ) * dQ.h j dQ.xNeg + (1 / 2 : ℝ) * dQ.h j dQ.xPos :=
        affineMap_apply_comb (dQ.h j) (by norm_num) dQ.xNeg dQ.xPos
      have hhalf_eq : (dQ.h j).linear dQ_half =
          (1 / 2 : ℝ) * (dQ.h j dQ.xPos - dQ.h j dQ.xNeg) := by
        dsimp [dQ_half]
        rw [map_smul, smul_eq_mul, ← affineMap_apply_sub]
      have hhalf_sq : ((dQ.h j).linear dQ_half) ^ 2 ≤ (dQ.h j mQ) ^ 2 := by
        rw [hhalf_eq, hmid_eq]
        nlinarith [dQ.h_xNeg_nonneg j, dQ.h_xPos_nonneg j]
      have hA_sq : A ^ 2 ≤ (1 - τ) ^ 2 * (dQ.h j mQ) ^ 2 := by
        dsimp [A]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hhalf_sq (sq_nonneg _)
      have hB_sq : B ^ 2 ≤ τ * (dQ.h j mQ) ^ 2 := by
        dsimp [B]
        have hcv : (c * (dQ.h j).linear vQ) ^ 2 ≤ (dQ.h j mQ) ^ 2 := by
          have h1 : (c * |(dQ.h j).linear vQ|) ^ 2 ≤ (dQ.h j mQ) ^ 2 :=
            sq_le_sq' (by linarith [mul_nonneg hc_pos.le (abs_nonneg ((dQ.h j).linear vQ)),
              dQ.h_mid_pos j]) (hc_bound j)
          have h2 : (c * (dQ.h j).linear vQ) ^ 2 = (c * |(dQ.h j).linear vQ|) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
          linarith
        have hB_eq : (c * Real.sqrt τ * (dQ.h j).linear vQ) ^ 2 =
            τ * (c * (dQ.h j).linear vQ) ^ 2 := by
          have hsqτ : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ_pos.le
          calc (c * Real.sqrt τ * (dQ.h j).linear vQ) ^ 2
              = (Real.sqrt τ) ^ 2 * (c * (dQ.h j).linear vQ) ^ 2 := by ring
            _ = τ * (c * (dQ.h j).linear vQ) ^ 2 := by rw [hsqτ]
        rw [hB_eq]
        exact mul_le_mul_of_nonneg_left hcv hτ_pos.le
      have hsum_sq : A ^ 2 + B ^ 2 ≤ (dQ.h j mQ) ^ 2 := by
        have hτ_fac : (1 - τ) ^ 2 + τ ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (dQ.h j mQ)]
      have hle_mQ : (A * p.1 + B * p.2) ^ 2 ≤ (dQ.h j mQ) ^ 2 := hAB_sq.trans hsum_sq
      nlinarith [dQ.h_mid_pos j]

  /- #### Step 3: Explicit linear noncontextuality inequality and single-qubit violation -/
  let hNeg : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun q => 1 + dQ.X q
      linear := dQ.X.linear
      map_vadd' := fun p v => by
        simp only [vadd_eq_add]
        rw [add_comm v p, affineMap_apply_add]; ring }
  let hPos : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun q => 1 - dQ.X q
      linear := -dQ.X.linear
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearMap.neg_apply]
        rw [add_comm v p, affineMap_apply_add]; ring }
  let z : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ := dQ.Y
  obtain ⟨V_Q, hXi_hull⟩ := hXi_poly
  let C : ℝ := 1 +
    (∑ q ∈ V_Q.filter (fun q => hNeg q ≠ 0), |z q| / hNeg q) +
    (∑ q ∈ V_Q.filter (fun q => hPos q ≠ 0), |z q| / hPos q)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ q ∈ V_Q.filter (fun q => hNeg q ≠ 0), |z q| / hNeg q := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hqQ : q ∈ S.XiM :=
        hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq).1)
      have hnn : 0 ≤ hNeg q := by change 0 ≤ 1 + dQ.X q; linarith [(dQ.X_mem_Icc q hqQ).1]
      exact div_nonneg (abs_nonneg _) hnn
    have h2 : 0 ≤ ∑ q ∈ V_Q.filter (fun q => hPos q ≠ 0), |z q| / hPos q := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hqQ : q ∈ S.XiM :=
        hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq).1)
      have hnn : 0 ≤ hPos q := by change 0 ≤ 1 - dQ.X q; linarith [(dQ.X_mem_Icc q hqQ).2]
      exact div_nonneg (abs_nonneg _) hnn
    linarith
  have hz_le_hNeg : ∀ ξ ∈ S.XiM, |z ξ| ≤ C * hNeg ξ := by
    intro ξ hξ
    have hξV : ξ ∈ convexHull ℝ (V_Q : Set (S.EffectIdx → ℝ)) := hXi_hull ▸ hξ
    rw [mem_convexHull_finset_iff] at hξV
    rcases hξV with ⟨w, hw, hsum1, rfl⟩
    rw [affineMap_sum_smul hsum1 z, affineMap_sum_smul hsum1 hNeg, Finset.mul_sum]
    calc |∑ q ∈ V_Q, w q * z q|
        ≤ ∑ q ∈ V_Q, |w q * z q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ V_Q, C * (w q * hNeg q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_of_nonneg (hw q hq)]
          have hqQ : q ∈ S.XiM := hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)
          have hq_bound : |z q| ≤ C * hNeg q := by
            by_cases h0 : hNeg q = 0
            · have hXq : dQ.X q = -1 := by change 1 + dQ.X q = 0 at h0; linarith
              have hz0 : z q = 0 := dQ.Y_eq_zero q (Or.inl ⟨hqQ, hXq⟩)
              rw [hz0, abs_zero, h0, mul_zero]
            · have hnn : 0 ≤ hNeg q := by change 0 ≤ 1 + dQ.X q; linarith [(dQ.X_mem_Icc q hqQ).1]
              have hpos : 0 < hNeg q := lt_of_le_of_ne hnn (Ne.symm h0)
              have hmem : q ∈ V_Q.filter (fun q => hNeg q ≠ 0) := Finset.mem_filter.mpr ⟨hq, h0⟩
              have hterm : |z q| / hNeg q ≤
                  ∑ q' ∈ V_Q.filter (fun q => hNeg q ≠ 0), |z q'| / hNeg q' := by
                refine Finset.single_le_sum (f := fun q' => |z q'| / hNeg q') (fun q' hq' => ?_) hmem
                have hq'Q : q' ∈ S.XiM :=
                  hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq').1)
                exact div_nonneg (abs_nonneg _)
                  (by change 0 ≤ 1 + dQ.X q'; linarith [(dQ.X_mem_Icc q' hq'Q).1])
              have h2 : 0 ≤ ∑ q' ∈ V_Q.filter (fun q => hPos q ≠ 0), |z q'| / hPos q' := by
                refine Finset.sum_nonneg fun q' hq' => ?_
                have hq'Q : q' ∈ S.XiM :=
                  hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq').1)
                exact div_nonneg (abs_nonneg _)
                  (by change 0 ≤ 1 - dQ.X q'; linarith [(dQ.X_mem_Icc q' hq'Q).2])
              have hdiv_le : |z q| / hNeg q ≤ C := by dsimp [C]; linarith
              exact (div_le_iff₀ hpos).mp hdiv_le
          have := mul_le_mul_of_nonneg_left hq_bound (hw q hq)
          linarith
  have hz_le_hPos : ∀ ξ ∈ S.XiM, |z ξ| ≤ C * hPos ξ := by
    intro ξ hξ
    have hξV : ξ ∈ convexHull ℝ (V_Q : Set (S.EffectIdx → ℝ)) := hXi_hull ▸ hξ
    rw [mem_convexHull_finset_iff] at hξV
    rcases hξV with ⟨w, hw, hsum1, rfl⟩
    rw [affineMap_sum_smul hsum1 z, affineMap_sum_smul hsum1 hPos, Finset.mul_sum]
    calc |∑ q ∈ V_Q, w q * z q|
        ≤ ∑ q ∈ V_Q, |w q * z q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ V_Q, C * (w q * hPos q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_of_nonneg (hw q hq)]
          have hqQ : q ∈ S.XiM := hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)
          have hq_bound : |z q| ≤ C * hPos q := by
            by_cases h0 : hPos q = 0
            · have hXq : dQ.X q = 1 := by change 1 - dQ.X q = 0 at h0; linarith
              have hz0 : z q = 0 := dQ.Y_eq_zero q (Or.inr ⟨hqQ, hXq⟩)
              rw [hz0, abs_zero, h0, mul_zero]
            · have hnn : 0 ≤ hPos q := by change 0 ≤ 1 - dQ.X q; linarith [(dQ.X_mem_Icc q hqQ).2]
              have hpos : 0 < hPos q := lt_of_le_of_ne hnn (Ne.symm h0)
              have hmem : q ∈ V_Q.filter (fun q => hPos q ≠ 0) := Finset.mem_filter.mpr ⟨hq, h0⟩
              have hterm : |z q| / hPos q ≤
                  ∑ q' ∈ V_Q.filter (fun q => hPos q ≠ 0), |z q'| / hPos q' := by
                refine Finset.single_le_sum (f := fun q' => |z q'| / hPos q') (fun q' hq' => ?_) hmem
                have hq'Q : q' ∈ S.XiM :=
                  hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq').1)
                exact div_nonneg (abs_nonneg _)
                  (by change 0 ≤ 1 - dQ.X q'; linarith [(dQ.X_mem_Icc q' hq'Q).2])
              have h1 : 0 ≤ ∑ q' ∈ V_Q.filter (fun q => hNeg q ≠ 0), |z q'| / hNeg q' := by
                refine Finset.sum_nonneg fun q' hq' => ?_
                have hq'Q : q' ∈ S.XiM :=
                  hXi_hull ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq').1)
                exact div_nonneg (abs_nonneg _)
                  (by change 0 ≤ 1 + dQ.X q'; linarith [(dQ.X_mem_Icc q' hq'Q).1])
              have hdiv_le : |z q| / hPos q ≤ C := by dsimp [C]; linarith
              exact (div_le_iff₀ hpos).mp hdiv_le
          have := mul_le_mul_of_nonneg_left hq_bound (hw q hq)
          linarith

  -- Choose `τ* = min (1/2) ((δ c η₁ / (2 C))²) ∈ (0, 1)`
  let τ : ℝ := min (1 / 2 : ℝ) ((dP.δ * c * η₁ / (2 * C)) ^ 2)
  have hratio_pos : 0 < dP.δ * c * η₁ / (2 * C) := by
    have hδ := dP.δ_pos
    positivity
  have hτ_pos : 0 < τ := lt_min (by norm_num) (sq_pos_of_pos hratio_pos)
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)

  -- Express `dP.t₁`, `dP.xNeg`, `dP.xPos ∈ S.SigmaP` as convex combinations of `S.prepVec x`
  have hmem_conv : ∀ s ∈ S.SigmaP,
      ∃ w : Fin S.nP → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧ ∑ x, w x • S.prepVec x = s := by
    intro s hs
    have hs' : s ∈ convexHull ℝ (Finset.univ.image S.prepVec : Set S.prepQuot) := by
      simpa [ContextualityScenario.SigmaP] using hs
    rw [Finset.convexHull_eq] at hs'
    rcases hs' with ⟨w', hw'_nn, hw'_sum, hw'_eq⟩
    let rep : S.prepQuot → Fin S.nP := fun q =>
      if hq : q ∈ Finset.univ.image S.prepVec then (Finset.mem_image.mp hq).choose else ⟨0, S.hnP⟩
    have hrep_spec : ∀ q ∈ Finset.univ.image S.prepVec, S.prepVec (rep q) = q := by
      intro q hq
      simp only [rep, hq, ↓reduceDIte]
      exact (Finset.mem_image.mp hq).choose_spec.2
    let w : Fin S.nP → ℝ := fun x =>
      ∑ q ∈ (Finset.univ.image S.prepVec).filter (fun q => rep q = x), w' q
    refine ⟨w, fun x => Finset.sum_nonneg fun q hq => hw'_nn q (Finset.mem_filter.mp hq).1, ?_, ?_⟩
    · calc
        ∑ x : Fin S.nP, w x
            = ∑ q ∈ Finset.univ.image S.prepVec, w' q := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
        _ = 1 := hw'_sum
    · calc
        ∑ x : Fin S.nP, w x • S.prepVec x
            = ∑ x : Fin S.nP,
                ∑ q ∈ (Finset.univ.image S.prepVec).filter (fun q => rep q = x),
                  w' q • S.prepVec x := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_smul ..
        _ = ∑ x : Fin S.nP,
                ∑ q ∈ (Finset.univ.image S.prepVec).filter (fun q => rep q = x),
                  w' q • q := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q hq => ?_
              have hqx := (Finset.mem_filter.mp hq).2
              rw [← hqx, hrep_spec q (Finset.mem_filter.mp hq).1]
        _ = ∑ q ∈ Finset.univ.image S.prepVec, w' q • q := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
        _ = (Finset.univ.image S.prepVec).centerMass w' id := by
              rw [Finset.centerMass_eq_of_sum_1 _ id hw'_sum]; rfl
        _ = s := hw'_eq

  obtain ⟨wT, _, hwT_sum, hwT_eq⟩ := hmem_conv dP.t₁ dP.t₁_mem
  obtain ⟨wN, _, hwN_sum, hwN_eq⟩ := hmem_conv dP.xNeg dP.xNeg_mem
  obtain ⟨wP, _, hwP_sum, hwP_eq⟩ := hmem_conv dP.xPos dP.xPos_mem

  -- Coordinate expansion of any affine functional `f : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ`
  have haff_coord : ∀ (f : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ) (q : S.EffectIdx → ℝ),
      f q = f 0 + ∑ e : S.EffectIdx, f.linear (Pi.single e 1) * q e := by
    intro f q
    have hq_exp : q = ∑ e : S.EffectIdx, q e • Pi.single e (1 : ℝ) := by
      ext e'
      simp [Finset.sum_apply, Pi.single_apply]
    have h0 : f q = f 0 + f.linear q := by
      have := affineMap_apply_add f 0 q
      simpa using this
    rw [h0]
    congr 1
    conv_lhs => rw [hq_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

  -- Explicit linear noncontextuality functional `∑ x, ∑ e, coeff x e * p x e ≤ bound`
  let coeff : Fin S.nP → S.EffectIdx → ℝ := fun x e =>
    dP.δ * wT x * z.linear (Pi.single e 1)
      - (C / 2) * wN x * hNeg.linear (Pi.single e 1)
      - (C / 2) * wP x * hPos.linear (Pi.single e 1)
  let bound : ℝ := -(dP.δ * z 0 - (C / 2) * hNeg 0 - (C / 2) * hPos 0)

  -- Bridge: for any affine map `Φ` agreeing with `p`, `∑ x, ∑ e, coeff x e * p x e - bound = I(Φ)`
  have hlin_eval : ∀ (p : S.Behavior) (Φ : S.prepQuot →ᵃ[ℝ] (S.EffectIdx → ℝ)),
      (∀ x, Φ (S.prepVec x) = p x) →
      (∑ x : Fin S.nP, ∑ e : S.EffectIdx, coeff x e * p x e) - bound =
        dP.δ * z (Φ dP.t₁) - (C / 2) * hNeg (Φ dP.xNeg) - (C / 2) * hPos (Φ dP.xPos) := by
    intro p Φ hΦ
    have heval : ∀ (f : (S.EffectIdx → ℝ) →ᵃ[ℝ] ℝ) (w : Fin S.nP → ℝ) (s : S.prepQuot),
        (∑ x, w x = 1) → (∑ x, w x • S.prepVec x = s) →
        f (Φ s) = f 0 + ∑ x : Fin S.nP, ∑ e : S.EffectIdx,
          (w x * f.linear (Pi.single e 1)) * p x e := by
      intro f w s hw_sum hw_eq
      have h1 : f (Φ s) = ∑ x : Fin S.nP, w x * f (p x) := by
        have hcomp : (f.comp Φ) (∑ x, w x • S.prepVec x) = ∑ x, w x • (f.comp Φ) (S.prepVec x) := affineMap_sum_smul hw_sum (f.comp Φ)
        rw [hw_eq] at hcomp
        simpa [AffineMap.comp_apply, hΦ, smul_eq_mul] using hcomp
      rw [h1]
      calc
        ∑ x : Fin S.nP, w x * f (p x)
            = ∑ x : Fin S.nP,
                (w x * f 0 + ∑ e : S.EffectIdx, (w x * f.linear (Pi.single e 1)) * p x e) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [haff_coord f (p x), mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun e _ => by ring
        _ = (∑ x : Fin S.nP, w x * f 0) +
              ∑ x : Fin S.nP, ∑ e : S.EffectIdx, (w x * f.linear (Pi.single e 1)) * p x e :=
              Finset.sum_add_distrib
        _ = f 0 + ∑ x : Fin S.nP, ∑ e : S.EffectIdx,
              (w x * f.linear (Pi.single e 1)) * p x e := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [heval z wT dP.t₁ hwT_sum hwT_eq,
        heval hNeg wN dP.xNeg hwN_sum hwN_eq,
        heval hPos wP dP.xPos hwP_sum hwP_eq]
    have hsum_coeff :
        ∑ x : Fin S.nP, ∑ e : S.EffectIdx, coeff x e * p x e =
          dP.δ * (∑ x : Fin S.nP, ∑ e : S.EffectIdx, wT x * z.linear (Pi.single e 1) * p x e)
          - (C / 2) * (∑ x : Fin S.nP, ∑ e : S.EffectIdx, wN x * hNeg.linear (Pi.single e 1) * p x e)
          - (C / 2) * (∑ x : Fin S.nP, ∑ e : S.EffectIdx, wP x * hPos.linear (Pi.single e 1) * p x e) := by
      dsimp [coeff]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by ring
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by ring
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by ring
    rw [hsum_coeff]
    dsimp [bound]
    ring

  refine ⟨coeff, bound, ?_, ?_⟩
  · -- Part A: Noncontextual upper bound `∀ p ∈ S.NoncontextualSet, ∑ x, ∑ e, coeff x e * p x e ≤ bound`
    intro p hpNC
    rw [noncontextual_iff_simplex_factor] at hpNC
    rcases hpNC with ⟨Λ, μ, ξ, hμ, hξ, hp_eq⟩
    let Φ : S.prepQuot →ᵃ[ℝ] (S.EffectIdx → ℝ) :=
      { toFun := fun s => ∑ l : Fin Λ, μ s l • ξ l
        linear :=
          { toFun := fun v => ∑ l : Fin Λ, μ.linear v l • ξ l
            map_add' := fun u v => by
              simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
                Finset.smul_sum] }
        map_vadd' := fun s v => by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
          have hμ_add : μ (v + s) = μ.linear v + μ s := by
            simpa [vadd_eq_add] using μ.map_vadd s v
          rw [hμ_add]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
    have hΦ_prep : ∀ x, Φ (S.prepVec x) = p x := by
      intro x; ext e
      change (∑ l : Fin Λ, μ (S.prepVec x) l • ξ l) e = p x e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hp_eq x e).symm
    have hμ_comb : ∀ l : Fin Λ,
        dP.δ * μ dP.t₁ l + (1 - dP.δ) * μ dP.t₂ l =
          (1 / 2 : ℝ) * μ dP.xNeg l + (1 / 2 : ℝ) * μ dP.xPos l := by
      intro l
      let μl : S.prepQuot →ᵃ[ℝ] ℝ :=
        { toFun := fun s => μ s l
          linear := (LinearMap.proj l).comp μ.linear
          map_vadd' := fun s v => by
            have h := congr_fun (μ.map_vadd s v) l
            simpa [vadd_eq_add] using h }
      have h1 := affineMap_apply_comb μl (by ring : dP.δ + (1 - dP.δ) = 1) dP.t₁ dP.t₂
      have h2 := affineMap_apply_comb μl (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) dP.xNeg dP.xPos
      rw [dP.conv_eq] at h1
      change dP.δ * μl dP.t₁ + (1 - dP.δ) * μl dP.t₂ =
        (1 / 2 : ℝ) * μl dP.xNeg + (1 / 2 : ℝ) * μl dP.xPos
      linarith
    have hμ_ineq : ∀ l : Fin Λ,
        dP.δ * μ dP.t₁ l ≤ (1 / 2 : ℝ) * μ dP.xNeg l + (1 / 2 : ℝ) * μ dP.xPos l := by
      intro l
      have hnn : 0 ≤ (1 - dP.δ) * μ dP.t₂ l :=
        mul_nonneg (by linarith [dP.δ_lt_one]) ((hμ dP.t₂ dP.t₂_mem).1 l)
      linarith [hμ_comb l]
    have hNC_bound :
        dP.δ * z (Φ dP.t₁) ≤ (C / 2) * hNeg (Φ dP.xNeg) + (C / 2) * hPos (Φ dP.xPos) := by
      have hz_t₁ : z (Φ dP.t₁) = ∑ l : Fin Λ, μ dP.t₁ l * z (ξ l) := by
        simpa [Φ, smul_eq_mul] using
          affineMap_sum_smul (hμ dP.t₁ dP.t₁_mem).2 z
      have hhN_xN : hNeg (Φ dP.xNeg) = ∑ l : Fin Λ, μ dP.xNeg l * hNeg (ξ l) := by
        simpa [Φ, smul_eq_mul] using
          affineMap_sum_smul (hμ dP.xNeg dP.xNeg_mem).2 hNeg
      have hhP_xP : hPos (Φ dP.xPos) = ∑ l : Fin Λ, μ dP.xPos l * hPos (ξ l) := by
        simpa [Φ, smul_eq_mul] using
          affineMap_sum_smul (hμ dP.xPos dP.xPos_mem).2 hPos
      rw [hz_t₁, hhN_xN, hhP_xP, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hμt₁_nn : 0 ≤ dP.δ * μ dP.t₁ l :=
        mul_nonneg dP.δ_pos.le ((hμ dP.t₁ dP.t₁_mem).1 l)
      have hμxN_nn : 0 ≤ μ dP.xNeg l := (hμ dP.xNeg dP.xNeg_mem).1 l
      have hμxP_nn : 0 ≤ μ dP.xPos l := (hμ dP.xPos dP.xPos_mem).1 l
      have h1 : dP.δ * (μ dP.t₁ l * z (ξ l)) ≤ (dP.δ * μ dP.t₁ l) * |z (ξ l)| := by
        have := mul_le_mul_of_nonneg_left (le_abs_self (z (ξ l))) hμt₁_nn
        linarith
      have h2 : (dP.δ * μ dP.t₁ l) * |z (ξ l)| ≤
          ((1 / 2 : ℝ) * μ dP.xNeg l + (1 / 2 : ℝ) * μ dP.xPos l) * |z (ξ l)| :=
        mul_le_mul_of_nonneg_right (hμ_ineq l) (abs_nonneg _)
      have h3 : (1 / 2 : ℝ) * μ dP.xNeg l * |z (ξ l)| ≤ (C / 2) * (μ dP.xNeg l * hNeg (ξ l)) := by
        have := mul_le_mul_of_nonneg_left (hz_le_hNeg (ξ l) (hξ l)) hμxN_nn
        linarith
      have h4 : (1 / 2 : ℝ) * μ dP.xPos l * |z (ξ l)| ≤ (C / 2) * (μ dP.xPos l * hPos (ξ l)) := by
        have := mul_le_mul_of_nonneg_left (hz_le_hPos (ξ l) (hξ l)) hμxP_nn
        linarith
      linarith
    linarith [hlin_eval p Φ hΦ_prep]
  · -- Part B: Real-qubit witness `p_τ = (β τ) ∘ α` strictly violating `bound`
    let p : S.Behavior := fun x => β τ (α (S.prepVec x))
    rcases disk_factor_mem_real_qubit S α (β τ) hα_maps (hβ_maps τ hτ_pos hτ_lt1) with
      ⟨ρ, E, hρ_psd, hρ_tr, hρ_eq, hρ_real, hE_psd, hE_sum, hE_eq, hE_real, hborn⟩
    refine ⟨p, ρ, E, hρ_psd, hρ_tr, hρ_eq, hρ_real, hE_psd, hE_sum, hE_eq, hE_real, hborn, ?_⟩
    have hXmQ : dQ.X mQ = 0 := by
      rw [affineMap_apply_comb dQ.X (by norm_num) dQ.xNeg dQ.xPos, dQ.X_xNeg, dQ.X_xPos]; ring
    have hXhalf : dQ.X.linear dQ_half = 1 := by
      dsimp [dQ_half]
      rw [map_smul, smul_eq_mul, ← affineMap_apply_sub, dQ.X_xPos, dQ.X_xNeg]; ring
    have hNeg_eval : hNeg (((β τ).comp α) dP.xNeg) = τ := by
      rw [AffineMap.comp_apply, hα_xNeg]
      change 1 + dQ.X (mQ + ((1 - τ) * (-1)) • dQ_half + (c * Real.sqrt τ * 0) • vQ) = τ
      rw [affineMap_apply_add, affineMap_apply_add,
        map_smul dQ.X.linear ((1 - τ) * (-1)) dQ_half,
        map_smul dQ.X.linear (c * Real.sqrt τ * 0) vQ, smul_eq_mul, smul_eq_mul, hXmQ, hXhalf]
      ring
    have hPos_eval : hPos (((β τ).comp α) dP.xPos) = τ := by
      rw [AffineMap.comp_apply, hα_xPos]
      change 1 - dQ.X (mQ + ((1 - τ) * 1) • dQ_half + (c * Real.sqrt τ * 0) • vQ) = τ
      rw [affineMap_apply_add, affineMap_apply_add,
        map_smul dQ.X.linear ((1 - τ) * 1) dQ_half,
        map_smul dQ.X.linear (c * Real.sqrt τ * 0) vQ, smul_eq_mul, smul_eq_mul, hXmQ, hXhalf]
      ring
    have hz_xNeg : z dQ.xNeg = 0 := dQ.Y_eq_zero dQ.xNeg (Or.inl ⟨dQ.xNeg_mem, dQ.X_xNeg⟩)
    have hz_xPos : z dQ.xPos = 0 := dQ.Y_eq_zero dQ.xPos (Or.inr ⟨dQ.xPos_mem, dQ.X_xPos⟩)
    have hz_mQ : z mQ = 0 := by
      rw [affineMap_apply_comb z (by norm_num) dQ.xNeg dQ.xPos, hz_xNeg, hz_xPos]; ring
    have hz_half : z.linear dQ_half = 0 := by
      dsimp [dQ_half]
      rw [map_smul, smul_eq_mul, ← affineMap_apply_sub, hz_xPos, hz_xNeg]; ring
    have hz_vQ : z.linear vQ = 1 := by
      dsimp [vQ]
      rw [← affineMap_apply_sub, dQ.Y_t₁, hz_mQ]; ring
    have hz_eval : z (((β τ).comp α) dP.t₁) = c * η₁ * Real.sqrt τ := by
      rw [AffineMap.comp_apply, hα_t₁]
      change z (mQ + ((1 - τ) * dP.X dP.t₁) • dQ_half + (c * Real.sqrt τ * η₁) • vQ) = _
      rw [affineMap_apply_add, affineMap_apply_add,
        map_smul z.linear ((1 - τ) * dP.X dP.t₁) dQ_half,
        map_smul z.linear (c * Real.sqrt τ * η₁) vQ, smul_eq_mul, smul_eq_mul,
        hz_mQ, hz_half, hz_vQ]
      ring
    have hsqrt_le : Real.sqrt τ ≤ dP.δ * c * η₁ / (2 * C) := by
      have hτ_le : τ ≤ (dP.δ * c * η₁ / (2 * C)) ^ 2 := min_le_right _ _
      calc Real.sqrt τ
          ≤ Real.sqrt ((dP.δ * c * η₁ / (2 * C)) ^ 2) := Real.sqrt_le_sqrt hτ_le
        _ = dP.δ * c * η₁ / (2 * C) := Real.sqrt_sq hratio_pos.le
    have hCsqrt : C * Real.sqrt τ ≤ (dP.δ * c * η₁) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
      have h2 : C * (dP.δ * c * η₁ / (2 * C)) = (dP.δ * c * η₁) / 2 := by
        field_simp [hC_pos.ne']
      linarith
    have hsqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
    have hCτ_le : C * τ ≤ ((dP.δ * c * η₁) / 2) * Real.sqrt τ := by
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ_pos.le
      calc C * τ = (C * Real.sqrt τ) * Real.sqrt τ := by rw [mul_assoc, hsq]
        _ ≤ ((dP.δ * c * η₁) / 2) * Real.sqrt τ :=
            mul_le_mul_of_nonneg_right hCsqrt hsqrt_pos.le
    have hprod_pos : 0 < dP.δ * c * η₁ * Real.sqrt τ := by
      have hδ := dP.δ_pos
      positivity
    have hev := hlin_eval p ((β τ).comp α) (fun _ => rfl)
    rw [hz_eval, hNeg_eval, hPos_eval] at hev
    linarith

/-- Explicit linear noncontextuality inequality separating a single-qubit behaviour from
`S.NoncontextualSet` whenever `Ξ_M` is nonempty and neither `Σ_P` nor `Ξ_M` is a simplex. -/
theorem non_simplex_implies_linear_nc_witness (S : ContextualityScenario)
    (hXi : S.XiM.Nonempty)
    (hP : ¬ IsGeometricSimplex S.SigmaP)
    (hQ : ¬ IsGeometricSimplex S.XiM) :
    ∃ (c : Fin S.nP → S.EffectIdx → ℝ) (b : ℝ),
      (∀ p ∈ S.NoncontextualSet, ∑ x, ∑ e, c x e * p x e ≤ b) ∧
      ∃ p ∈ S.QubitSet, b < ∑ x, ∑ e, c x e * p x e := by
  rcases non_simplex_implies_real_qubit_linear_witness S hXi hP hQ with
    ⟨c, b, hNC, p, ρ, E, hρ_psd, hρ_tr, hρ_eq, _, hE_psd, hE_sum, hE_eq, _, hborn, hviol⟩
  exact ⟨c, b, hNC, p, ⟨by norm_num, ρ, E, hρ_psd, hρ_tr, hρ_eq, hE_psd, hE_sum, hE_eq, hborn⟩,
    hviol⟩

/-- **Core Constructive Separation:** if `Ξ_M` is nonempty and neither `Σ_P` nor `Ξ_M` is a
geometric simplex, then `S` admits a single-qubit behaviour outside `S.NoncontextualSet`. -/
theorem non_simplex_implies_qubit_contextual (S : ContextualityScenario)
    (hXi : S.XiM.Nonempty)
    (hP : ¬ IsGeometricSimplex S.SigmaP)
    (hQ : ¬ IsGeometricSimplex S.XiM) :
    ∃ p ∈ S.QubitSet, p ∉ S.NoncontextualSet := by
  rcases non_simplex_implies_linear_nc_witness S hXi hP hQ with ⟨c, b, hNC, p, hpQ, hviol⟩
  exact ⟨p, hpQ, fun hpNC => not_lt_of_ge (hNC p hpNC) hviol⟩

/-! ### 3. Main Theorem: Complete Resolution of OpenContexts Problem #36 (Theorem 1) -/

/-- Part 1 of Theorem 1: `NC(𝕊) = C(𝕊)` if and only if `Ξ_M = ∅`, or `Σ_P` is a geometric simplex,
or `Ξ_M` is a geometric simplex. -/
theorem nc_eq_operational_iff (S : ContextualityScenario) :
    S.NoncontextualSet = S.OperationalSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  constructor
  · intro hNC
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hXi_ne, hP, hQ⟩
    obtain ⟨p, hpQ, hpNotNC⟩ :=
      non_simplex_implies_qubit_contextual S hXi_ne hP hQ
    have hpOp : p ∈ S.OperationalSet :=
      quantum_subset_operational S (qubit_subset_quantum S hpQ)
    rw [← hNC] at hpOp
    exact hpNotNC hpOp
  · exact simplex_or_empty_implies_nc_eq_operational S

/-- Quantum-vs-noncontextual characterisation: `Q(𝕊) = NC(𝕊)` if and only if `Ξ_M = ∅`, or `Σ_P`
is a geometric simplex, or `Ξ_M` is a geometric simplex. -/
theorem quantum_eq_nc_iff (S : ContextualityScenario) :
    S.QuantumSet = S.NoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  constructor
  · intro hQeq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hXi_ne, hP, hQ⟩
    obtain ⟨p, hpQ, hpNotNC⟩ :=
      non_simplex_implies_qubit_contextual S hXi_ne hP hQ
    have hpMem : p ∈ S.QuantumSet := qubit_subset_quantum S hpQ
    rw [hQeq] at hpMem
    exact hpNotNC hpMem
  · intro h
    have hNC := simplex_or_empty_implies_nc_eq_operational S h
    exact Set.Subset.antisymm ((quantum_subset_operational S).trans hNC.symm.subset)
      (nc_subset_quantum S)

/-- Single-qubit characterisation: `Q_{ℂ²}(𝕊) ⊆ NC(𝕊)` if and only if `Ξ_M = ∅`, or `Σ_P` is a
geometric simplex, or `Ξ_M` is a geometric simplex. -/
theorem qubit_subset_nc_iff (S : ContextualityScenario) :
    S.QubitSet ⊆ S.NoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  constructor
  · intro hSub
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hXi_ne, hP, hQ⟩
    obtain ⟨p, hpQ, hpNotNC⟩ :=
      non_simplex_implies_qubit_contextual S hXi_ne hP hQ
    exact hpNotNC (hSub hpQ)
  · intro h
    have hQeq := (quantum_eq_nc_iff S).mpr h
    exact (qubit_subset_quantum S).trans hQeq.subset

/-- Part 2 of Theorem 1: A scenario admits operational contextuality (`NC(𝕊) ≠ C(𝕊)`) if and only
if it admits single-qubit quantum contextuality (`∃ p ∈ Q_{ℂ²}(𝕊), p ∉ NC(𝕊)`). -/
theorem contextual_iff_qubit_contextual (S : ContextualityScenario) :
    S.NoncontextualSet ≠ S.OperationalSet ↔ ∃ p ∈ S.QubitSet, p ∉ S.NoncontextualSet := by
  constructor
  · intro hne
    have hnot : ¬ (S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM) := by
      intro h
      exact hne ((nc_eq_operational_iff S).mpr h)
    push Not at hnot
    exact non_simplex_implies_qubit_contextual S hnot.1 hnot.2.1 hnot.2.2
  · rintro ⟨p, hpQ, hpNotNC⟩ hNC
    have hpOp : p ∈ S.OperationalSet :=
      quantum_subset_operational S (qubit_subset_quantum S hpQ)
    rw [← hNC] at hpOp
    exact hpNotNC hpOp

/-- **Theorem 1 (Complete Resolution of OpenContexts Problem #36):**
For every finite prepare-and-measure contextuality scenario `S`, the following four conditions are
equivalent:
1. `S.NoncontextualSet = S.OperationalSet` (no GPT contextuality);
2. `S.QuantumSet = S.NoncontextualSet` (no quantum contextuality);
3. `S.QubitSet ⊆ S.NoncontextualSet` (no single-qubit contextuality);
4. `S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM`.

Writeup: Theorem 1, finite conditions (2), (4), (5'), (6) (§1, §4). -/
theorem main_theorem_problem36 (S : ContextualityScenario) :
    (S.NoncontextualSet = S.OperationalSet ↔ S.QuantumSet = S.NoncontextualSet) ∧
    (S.QuantumSet = S.NoncontextualSet ↔ S.QubitSet ⊆ S.NoncontextualSet) ∧
    (S.QubitSet ⊆ S.NoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM) :=
  ⟨(nc_eq_operational_iff S).trans (quantum_eq_nc_iff S).symm,
   (quantum_eq_nc_iff S).trans (qubit_subset_nc_iff S).symm,
   qubit_subset_nc_iff S⟩

/-! ### 4. Combined Direct Algebraic Criterion in Terms of `(E_P, E_M)` (Theorems 1 + 2) -/

/-- `Ξ_M` is nonempty if and only if the operational effect space `V_eff = S.effectQuot` has
strictly positive dimension (`0 < finrank ℝ S.effectQuot`).

Writeup: Theorem 2(2), equivalence Ξ_M = ∅ ↔ k_M = 0 (§1, §6). -/
theorem xiM_nonempty_iff_finrank_effectQuot_pos (S : ContextualityScenario) :
    S.XiM.Nonempty ↔ 0 < Module.finrank ℝ S.effectQuot := by
  constructor
  · intro hXi
    rcases hXi with ⟨ξ, hξ⟩
    -- Define the linear functional `u ↦ ∑ e, u e * ξ e`, which vanishes on `S.nullSpan`
    let φ0 : (S.EffectIdx → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ e : S.EffectIdx, u e * ξ e
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    have hker : S.nullSpan ≤ LinearMap.ker φ0 := by
      rw [ContextualityScenario.nullSpan, sup_le_iff]
      constructor
      · rw [ContextualityScenario.effectRelSubspace, Submodule.span_le]
        rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
        · rw [SetLike.mem_coe, LinearMap.mem_ker]
          change ∑ e : S.EffectIdx,
            ((∑ b : Fin (S.o y), (Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ) : S.EffectIdx → ℝ)) -
             (∑ b : Fin (S.o ⟨0, S.hnM⟩),
               (Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ) : S.EffectIdx → ℝ))) e *
            ξ e = 0
          simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_apply, Finset.sum_mul]
          have hsum : ∀ y' : Fin S.nM,
              ∑ e : S.EffectIdx, ∑ b : Fin (S.o y'),
                (Pi.single (⟨y', b⟩ : S.EffectIdx) (1 : ℝ) : S.EffectIdx → ℝ) e * ξ e =
              ∑ b : Fin (S.o y'), ξ ⟨y', b⟩ := by
            intro y'
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [Pi.single_apply]
          rw [hsum y, hsum ⟨0, S.hnM⟩, hξ.2.1 y, hξ.2.1 ⟨0, S.hnM⟩, sub_self]
        · exact hξ.2.2 s
      · rw [Submodule.span_le]
        rintro _ ⟨e, he, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change ∑ e' : S.EffectIdx, (Pi.single e (1 : ℝ) : S.EffectIdx → ℝ) e' * ξ e' = 0
        have hve : ξ e = 0 := (mem_nullEffects_iff S ⟨ξ, hξ⟩ e).mp he ξ hξ
        simp [Pi.single_apply, hve]
    let φ : S.effectQuot →ₗ[ℝ] ℝ := S.nullSpan.liftQ φ0 hker
    have hφ_unit : φ S.unitEffect = 1 := by
      rw [ContextualityScenario.unitEffect, map_sum]
      have hterm : ∀ b : Fin (S.o ⟨0, S.hnM⟩),
          φ (S.effectClass ⟨⟨0, S.hnM⟩, b⟩) = ξ ⟨⟨0, S.hnM⟩, b⟩ := by
        intro b
        change ∑ e' : S.EffectIdx,
          (Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ) : S.EffectIdx → ℝ) e' * ξ e' = _
        simp [Pi.single_apply]
      simp_rw [hterm]
      exact hξ.2.1 ⟨0, S.hnM⟩
    have hne : S.unitEffect ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hφ_unit
      norm_num at hφ_unit
    exact Module.finrank_pos_iff.mpr ⟨⟨S.unitEffect, 0, hne⟩⟩
  · intro hpos
    by_contra hnot
    have hemp : S.XiM = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    obtain ⟨w, hw, hwpos⟩ := (xiM_eq_empty_iff S).mp hemp
    have htop : S.nullSpan = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_eq : v = ∑ e : S.EffectIdx, v e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨e, ⟨w, hw, fun e' => (hwpos e').le, hwpos e⟩, rfl⟩)
    have hsub : Subsingleton S.effectQuot := by
      constructor
      intro a b
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S.nullSpan a
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S.nullSpan b
      rw [Submodule.Quotient.eq, htop]
      trivial
    have h0 : Module.finrank ℝ S.effectQuot = 0 := Module.finrank_zero_of_subsingleton
    omega

/-- Unconditional direct algebraic criterion for `IsGeometricSimplex S.XiM` (combining
`xiM_nonempty_iff_finrank_effectQuot_pos` and `xiM_isSimplex_iff`).

Writeup: Theorem 2(3), unconditional k_M ≥ 1 form (§1, §6). -/
theorem xiM_isSimplex_iff_direct (S : ContextualityScenario) :
    IsGeometricSimplex S.XiM ↔
      0 < Module.finrank ℝ S.effectQuot ∧
      ∃ (B : Fin (Module.finrank ℝ S.effectQuot) → S.EffectIdx),
        (∀ i, B i ∉ S.nullEffects) ∧
        LinearIndependent ℝ (fun i => S.effectClass (B i)) ∧
        ∀ e : S.EffectIdx, ∃ c : Fin (Module.finrank ℝ S.effectQuot) → ℝ,
          (∀ i, 0 ≤ c i) ∧ S.effectClass e = ∑ i, c i • S.effectClass (B i) := by
  constructor
  · intro hSimp
    have hXi : S.XiM.Nonempty := by
      rcases hSimp with ⟨n, v, _, hv⟩
      exact ⟨v 0, hv ▸ subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    exact ⟨(xiM_nonempty_iff_finrank_effectQuot_pos S).mp hXi, (xiM_isSimplex_iff S hXi).mp hSimp⟩
  · rintro ⟨hpos, hrest⟩
    have hXi : S.XiM.Nonempty := (xiM_nonempty_iff_finrank_effectQuot_pos S).mpr hpos
    exact (xiM_isSimplex_iff S hXi).mpr hrest

/-- **Combined Resolution (Theorems 1 + 2):** `S.NoncontextualSet = S.OperationalSet` expressed
solely in terms of the algebraic `(E_P, E_M)` conditions of Theorem 2.

Writeup: Theorems 1 and 2 combined for NC = C (§1, §6). -/
theorem nc_eq_operational_iff_direct_criterion (S : ContextualityScenario) :
    S.NoncontextualSet = S.OperationalSet ↔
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
  rw [nc_eq_operational_iff, xiM_eq_empty_iff, sigmaP_isSimplex_iff, xiM_isSimplex_iff_direct]

/-- **Combined Quantum Resolution (Theorems 1 + 2):** `S.QuantumSet = S.NoncontextualSet` expressed
solely in terms of the algebraic `(E_P, E_M)` conditions of Theorem 2.

Writeup: Theorems 1 and 2 combined for Q = NC (§1, §6). -/
theorem quantum_eq_nc_iff_direct_criterion (S : ContextualityScenario) :
    S.QuantumSet = S.NoncontextualSet ↔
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
  rw [quantum_eq_nc_iff, xiM_eq_empty_iff, sigmaP_isSimplex_iff, xiM_isSimplex_iff_direct]

end Contextuality
