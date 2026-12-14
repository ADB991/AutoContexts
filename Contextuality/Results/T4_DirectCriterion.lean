module

public import Contextuality.Scenario.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# T4: Direct Algebraic Criterion in Terms of `(E_P, E_M)`

Proves Theorem 2 of the resolution of OpenContexts Problem #36:
1. `sigmaP_isSimplex_iff`: `Σ_P` is a geometric simplex iff there exists a basis subset
   `B ⊆ Fin S.nP` of cardinality `S.nP - finrank ℝ S.prepSubspace` such that every preparation
   `P_x` is operationally equivalent modulo `S.prepSubspace` to a convex mixture of `{P_i | i ∈ B}`.
2. `xiM_eq_empty_iff`: `Ξ_M = ∅` iff the effect-relation subspace `W_M = S.effectRelSubspace`
   contains an entrywise strictly positive vector.
3. `xiM_isSimplex_iff` and `xiM_isSimplex_iff_parent_measurement`: when `Ξ_M` is nonempty,
   `Ξ_M` is a geometric simplex iff there exist `k_M = finrank ℝ S.effectQuot` active effects
   whose classes form a basis of `V_eff = S.effectQuot` and generate every effect class
   nonnegatively (equivalently, rescale to a `k_M`-outcome parent measurement of which every
   measurement `M_y` is a classical post-processing).
-/

@[expose] public section

namespace Contextuality

open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Preparation Polytope `Σ_P` Criterion -/

section SigmaP

/-- Every vector in `S.prepSubspace` has zero coordinate sum. -/
lemma sum_eq_zero_of_mem_prepSubspace (S : ContextualityScenario)
    {v : Fin S.nP → ℝ} (hv : v ∈ S.prepSubspace) : ∑ x, v x = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨r, rfl⟩
    exact S.heqP r
  | zero => simp
  | add u₁ u₂ _ _ h₁ h₂ => simp [Finset.sum_add_distrib, h₁, h₂]
  | smul c u _ h => simp [← Finset.mul_sum, h]

/-- The coordinate-sum functional descends to a linear functional on `S.prepQuot`. -/
noncomputable def prepSumFunctional (S : ContextualityScenario) : S.prepQuot →ₗ[ℝ] ℝ :=
  S.prepSubspace.liftQ
    { toFun := fun v => ∑ x, v x
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum] }
    (fun v hv => by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      exact sum_eq_zero_of_mem_prepSubspace S hv)

@[simp]
lemma prepSumFunctional_prepVec (S : ContextualityScenario) (x : Fin S.nP) :
    prepSumFunctional S (S.prepVec x) = 1 := by
  simp [prepSumFunctional, ContextualityScenario.prepVec]

lemma finrank_prepQuot (S : ContextualityScenario) :
    Module.finrank ℝ S.prepQuot = S.nP - Module.finrank ℝ S.prepSubspace := by
  have h : Module.finrank ℝ S.prepQuot + Module.finrank ℝ S.prepSubspace = S.nP := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank S.prepSubspace
  omega

lemma finrank_prepSubspace_lt (S : ContextualityScenario) :
    Module.finrank ℝ S.prepSubspace < S.nP := by
  have hne : S.prepSubspace ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (⟨0, S.hnP⟩ : Fin S.nP) (1 : ℝ) ∈ S.prepSubspace := by
      rw [htop]; trivial
    have h0 := sum_eq_zero_of_mem_prepSubspace S hmem
    simp at h0
  have hlt : Module.finrank ℝ S.prepSubspace < Module.finrank ℝ (⊤ : Submodule ℝ (Fin S.nP → ℝ)) :=
    Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, Module.finrank_fin_fun] at hlt
  exact hlt

lemma span_range_prepVec (S : ContextualityScenario) :
    Submodule.span ℝ (Set.range S.prepVec) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S.prepSubspace q
  have hv : v = ∑ x : Fin S.nP, v x • Pi.single x (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  have hq : (Submodule.Quotient.mk (∑ x : Fin S.nP, v x • Pi.single x (1 : ℝ)) : S.prepQuot) =
      ∑ x : Fin S.nP, v x • S.prepVec x := by
    change S.prepSubspace.mkQ (∑ x : Fin S.nP, v x • Pi.single x (1 : ℝ)) = _
    simp [map_sum, map_smul, ContextualityScenario.prepVec]
  rw [hq]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

lemma vectorSpan_range_prepVec_eq_ker (S : ContextualityScenario) :
    vectorSpan ℝ (Set.range S.prepVec) = LinearMap.ker (prepSumFunctional S) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    simp [LinearMap.mem_ker]
  · intro q hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S.prepSubspace q
    have hv : v = ∑ x : Fin S.nP, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    have hq_eq : (Submodule.Quotient.mk v : S.prepQuot) = ∑ x : Fin S.nP, v x • S.prepVec x := by
      conv_lhs => rw [hv]
      change S.prepSubspace.mkQ _ = _
      simp [map_sum, map_smul, ContextualityScenario.prepVec]
    have hsum : ∑ x : Fin S.nP, v x = 0 := by
      rw [LinearMap.mem_ker, hq_eq, map_sum] at hq
      simpa [map_smul] using hq
    let x0 : Fin S.nP := ⟨0, S.hnP⟩
    have hdiff : ∑ x : Fin S.nP, v x • S.prepVec x =
        ∑ x : Fin S.nP, v x • (S.prepVec x - S.prepVec x0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    rw [hq_eq, hdiff]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ⟨x, rfl⟩ ⟨x0, rfl⟩)

lemma finrank_vectorSpan_sigmaP (S : ContextualityScenario) :
    Module.finrank ℝ (vectorSpan ℝ S.SigmaP) + 1 = S.nP - Module.finrank ℝ S.prepSubspace := by
  have hvspan : vectorSpan ℝ S.SigmaP = vectorSpan ℝ (Set.range S.prepVec) := by
    rw [ContextualityScenario.SigmaP, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
  rw [hvspan, vectorSpan_range_prepVec_eq_ker]
  have hsurj : Function.Surjective (prepSumFunctional S) := by
    intro r
    exact ⟨r • S.prepVec ⟨0, S.hnP⟩, by simp⟩
  have hrange : LinearMap.range (prepSumFunctional S) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (prepSumFunctional S)
  rw [hrange, finrank_top, Module.finrank_self, finrank_prepQuot] at hrn
  omega

/-- Every vertex of a geometric simplex that equals `convexHull ℝ (Set.range f)` lies in
`Set.range f`. -/
lemma vertex_mem_range_of_convexHull_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {n : ℕ} {v : Fin (n + 1) → E} {f : ι → E}
    (hv : AffineIndependent ℝ v) (heq : convexHull ℝ (Set.range f) = convexHull ℝ (Set.range v))
    (j : Fin (n + 1)) : v j ∈ Set.range f := by
  have hvj : v j ∈ convexHull ℝ (Set.range f) := by
    rw [heq]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  rw [convexHull_range_eq_exists_affineCombination] at hvj
  rcases hvj with ⟨s, c, hc_nonneg, hc_sum, hcj⟩
  have hf_mem : ∀ i ∈ s, f i ∈ convexHull ℝ (Set.range v) := fun i _ => by
    rw [← heq]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have ha_ex : ∀ i, ∃ a : Fin (n + 1) → ℝ,
      (∀ k, 0 ≤ a k) ∧ (∑ k, a k = 1) ∧
      (i ∈ s → f i = Finset.univ.affineCombination ℝ v a) := by
    intro i
    by_cases hi : i ∈ s
    · have hmem := hf_mem i hi
      rw [convexHull_range_eq_exists_affineCombination] at hmem
      rcases hmem with ⟨t, w, hw_nonneg, hw_sum, hwt⟩
      refine ⟨fun k => if k ∈ t then w k else 0, ?_, ?_, fun _ => ?_⟩
      · intro k; dsimp only; split_ifs with hk
        · exact hw_nonneg k hk
        · exact le_rfl
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have : Finset.univ.filter (· ∈ t) = t := by ext k; simp
        rw [this]; exact hw_sum
      · rw [← hwt, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
        have hsum' : ∑ k : Fin (n + 1), (if k ∈ t then w k else 0) = 1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have : Finset.univ.filter (· ∈ t) = t := by ext k; simp
          rw [this]; exact hw_sum
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum']
        rw [← Finset.sum_subset (Finset.subset_univ t)]
        · exact Finset.sum_congr rfl fun k hk => by simp [hk]
        · intro k _ hk; simp [hk]
    · exact ⟨fun k => if k = 0 then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num,
        by simp, fun h => (hi h).elim⟩
  choose a ha_nonneg ha_sum ha_eq using ha_ex
  let w : Fin (n + 1) → ℝ := fun k => ∑ i ∈ s, c i * a i k
  have hw_sum : ∑ k : Fin (n + 1), w k = 1 := by
    simp only [w]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ha_sum, mul_one]
    exact hc_sum
  have hvj_comb : v j = Finset.univ.affineCombination ℝ v w := by
    rw [← hcj, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    calc ∑ i ∈ s, c i • f i
        = ∑ i ∈ s, c i • ∑ k : Fin (n + 1), a i k • v k := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ha_eq i hi, Finset.affineCombination_eq_linear_combination _ _ _ (ha_sum i)]
      _ = ∑ i ∈ s, ∑ k : Fin (n + 1), (c i * a i k) • v k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
      _ = ∑ k : Fin (n + 1), (∑ i ∈ s, c i * a i k) • v k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_smul]
  have hvj_single : v j = Finset.univ.affineCombination ℝ v (Pi.single j 1) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
    simp
  have hw_eq : w = Pi.single j 1 := by
    have hiff := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv
    exact hiff w (Pi.single j 1) hw_sum (by simp) (hvj_comb.symm.trans hvj_single)
  have hex_pos : ∃ i ∈ s, 0 < c i := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i ∈ s, c i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hc_nonneg i hi)
    linarith
  rcases hex_pos with ⟨i₀, hi₀, hci₀⟩
  have ha_zero : ∀ k, k ≠ j → a i₀ k = 0 := by
    intro k hkj
    have hwk : ∑ i ∈ s, c i * a i k = 0 := by
      have := congr_fun hw_eq k
      simpa [w, Pi.single_apply, hkj] using this
    have hterm : c i₀ * a i₀ k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (hc_nonneg i hi) (ha_nonneg i k)).1 hwk i₀ hi₀
    exact (mul_eq_zero.1 hterm).resolve_left hci₀.ne'
  have ha_one : a i₀ j = 1 := by
    have h1 := ha_sum i₀
    rw [Finset.sum_eq_single j (fun k _ hkj => ha_zero k hkj) (by simp)] at h1
    exact h1
  refine ⟨i₀, ?_⟩
  rw [ha_eq i₀ hi₀, Finset.affineCombination_eq_linear_combination _ _ _ (ha_sum i₀)]
  rw [Finset.sum_eq_single j (fun k _ hkj => by simp [ha_zero k hkj]) (by simp)]
  simp [ha_one]

/-- A linearly independent family over `ℝ` is affinely independent. -/
private lemma affineIndependent_of_linearIndependent {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {v : ι → E} (hli : LinearIndependent ℝ v) : AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E)] at hcomb
  have h0 : ∑ j : ι, w j • v j = 0 := by
    simpa [Finset.weightedVSubOfPoint_apply] using hcomb
  exact Fintype.linearIndependent_iff.1 hli w h0

/-- **Theorem 2(1) (`sigmaP_isSimplex_iff`):** The preparation polytope `Σ_P` is a geometric
simplex if and only if there exists a subset `B ⊆ Fin S.nP` of cardinality
`S.nP - finrank ℝ S.prepSubspace` such that every preparation `P_x` is operationally equivalent
modulo `S.prepSubspace` to a convex combination of `{P_i | i ∈ B}`.

Writeup: Theorem 2(1) (§1, §6). -/
theorem sigmaP_isSimplex_iff (S : ContextualityScenario) :
    IsGeometricSimplex S.SigmaP ↔
      ∃ B : Finset (Fin S.nP),
        B.card = S.nP - Module.finrank ℝ S.prepSubspace ∧
        ∀ x : Fin S.nP, ∃ w : B → ℝ,
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          (Pi.single x (1 : ℝ) - ∑ i : B, w i • Pi.single (i : Fin S.nP) (1 : ℝ)) ∈ S.prepSubspace := by
  constructor
  · rintro ⟨n, v, hv_aff, hv_hull⟩
    have hn : n + 1 = S.nP - Module.finrank ℝ S.prepSubspace := by
      have h1 := finrank_vectorSpan_sigmaP S
      have h2 : vectorSpan ℝ S.SigmaP = vectorSpan ℝ (Set.range v) := by
        rw [hv_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      have h3 := hv_aff.finrank_vectorSpan (Fintype.card_fin (n + 1))
      rw [h2, h3] at h1
      exact h1
    have hmem_range : ∀ j : Fin (n + 1), ∃ x : Fin S.nP, S.prepVec x = v j := fun j =>
      vertex_mem_range_of_convexHull_eq hv_aff hv_hull j
    choose f hf using hmem_range
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      exact hv_aff.injective (by rw [← hf j₁, ← hf j₂, h])
    let B : Finset (Fin S.nP) := Finset.univ.image f
    have hB_card : B.card = S.nP - Module.finrank ℝ S.prepSubspace := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hn]
    refine ⟨B, hB_card, fun x => ?_⟩
    have hx_mem : S.prepVec x ∈ convexHull ℝ (Set.range v) := by
      rw [← hv_hull]; exact subset_convexHull ℝ _ ⟨x, rfl⟩
    rw [convexHull_range_eq_exists_affineCombination] at hx_mem
    rcases hx_mem with ⟨t, c, hc_nonneg, hc_sum, hct⟩
    let c' : Fin (n + 1) → ℝ := fun j => if j ∈ t then c j else 0
    have hc'_nonneg : ∀ j, 0 ≤ c' j := fun j => by
      dsimp [c']; split_ifs with hj
      · exact hc_nonneg j hj
      · exact le_rfl
    have hc'_sum : ∑ j : Fin (n + 1), c' j = 1 := by
      dsimp [c']
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have : Finset.univ.filter (· ∈ t) = t := by ext j; simp
      rw [this]; exact hc_sum
    have hx_eq : S.prepVec x = ∑ j : Fin (n + 1), c' j • v j := by
      rw [← hct, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · exact Finset.sum_congr rfl fun j hj => by simp [c', hj]
      · intro j _ hj; simp [c', hj]
    let e : Fin (n + 1) ≃ B :=
      Equiv.ofBijective (fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
        ⟨fun j₁ j₂ h => hf_inj (congr_arg Subtype.val h),
         fun ⟨y, hy⟩ => by
           rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
           exact ⟨j, rfl⟩⟩
    have he_val : ∀ j : Fin (n + 1), ((e j : B) : Fin S.nP) = f j := fun _ => rfl
    refine ⟨fun i => c' (e.symm i), fun i => hc'_nonneg _, ?_, ?_⟩
    · exact (Equiv.sum_comp e.symm c').trans hc'_sum
    · have hq : (Submodule.Quotient.mk
          (Pi.single x (1 : ℝ) - ∑ i : B, c' (e.symm i) • Pi.single (i : Fin S.nP) (1 : ℝ)) :
          S.prepQuot) = 0 := by
        change S.prepSubspace.mkQ _ = 0
        rw [map_sub, map_sum]
        simp_rw [map_smul]
        change S.prepVec x - ∑ i : B, c' (e.symm i) • S.prepVec (i : Fin S.nP) = 0
        rw [sub_eq_zero, hx_eq]
        rw [← Equiv.sum_comp e (fun i : B => c' (e.symm i) • S.prepVec (i : Fin S.nP))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Equiv.symm_apply_apply, he_val j, hf j]
      exact (Submodule.Quotient.mk_eq_zero S.prepSubspace).1 hq
  · rintro ⟨B, hB_card, hB_conv⟩
    have hB_pos : 0 < B.card := by
      have := finrank_prepSubspace_lt S
      omega
    obtain ⟨n, hn⟩ : ∃ n, B.card = n + 1 := ⟨B.card - 1, by omega⟩
    have he_card : Fintype.card B = n + 1 := by simp [hn]
    let e : Fin (n + 1) ≃ B := (Fintype.equivFinOfCardEq he_card).symm
    let v : Fin (n + 1) → S.prepQuot := fun j => S.prepVec (e j : Fin S.nP)
    have hv_span_top : Submodule.span ℝ (Set.range v) = ⊤ := by
      rw [← span_range_prepVec S]
      apply le_antisymm
      · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        rcases hB_conv x with ⟨w, _, _, hmem⟩
        have hq : S.prepVec x = ∑ i : B, w i • S.prepVec (i : Fin S.nP) := by
          have h0 : (Submodule.Quotient.mk
              (Pi.single x (1 : ℝ) - ∑ i : B, w i • Pi.single (i : Fin S.nP) (1 : ℝ)) :
              S.prepQuot) = 0 :=
            (Submodule.Quotient.mk_eq_zero S.prepSubspace).2 hmem
          change S.prepSubspace.mkQ _ = 0 at h0
          rw [map_sub, map_sum] at h0
          simp_rw [map_smul] at h0
          exact sub_eq_zero.1 h0
        rw [hq, ← Equiv.sum_comp e (fun i : B => w i • S.prepVec (i : Fin S.nP))]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv_li : LinearIndependent ℝ v := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      rw [Set.finrank, hv_span_top, finrank_top, finrank_prepQuot, Fintype.card_fin, ← hn, hB_card]
    have hv_aff : AffineIndependent ℝ v := affineIndependent_of_linearIndependent hv_li
    refine ⟨n, v, hv_aff, ?_⟩
    apply le_antisymm
    · rw [ContextualityScenario.SigmaP]
      apply convexHull_min
      · rintro _ ⟨x, rfl⟩
        rcases hB_conv x with ⟨w, hw_nonneg, hw_sum, hmem⟩
        have hq : S.prepVec x = ∑ j : Fin (n + 1), w (e j) • v j := by
          have h0 : (Submodule.Quotient.mk
              (Pi.single x (1 : ℝ) - ∑ i : B, w i • Pi.single (i : Fin S.nP) (1 : ℝ)) :
              S.prepQuot) = 0 :=
            (Submodule.Quotient.mk_eq_zero S.prepSubspace).2 hmem
          change S.prepSubspace.mkQ _ = 0 at h0
          rw [map_sub, map_sum] at h0
          simp_rw [map_smul] at h0
          have hq' : S.prepVec x = ∑ i : B, w i • S.prepVec (i : Fin S.nP) := sub_eq_zero.1 h0
          rw [hq', ← Equiv.sum_comp e (fun i : B => w i • S.prepVec (i : Fin S.nP))]
        rw [convexHull_range_eq_exists_affineCombination]
        refine ⟨Finset.univ, fun j => w (e j), fun j _ => hw_nonneg (e j),
          (Equiv.sum_comp e w).trans hw_sum, ?_⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ ((Equiv.sum_comp e w).trans hw_sum)]
        exact hq.symm
      · exact convex_convexHull ℝ _
    · exact convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)

end SigmaP

/-! ### Part 2: Effect-Relation Subspace, Null Effects, and Finitely Generated Cones -/

/-- The effect-relation subspace `W_M ⊆ ℝ^{N_E}`, spanned by the normalisation differences
`∑_b e_{y,b} - ∑_b e_{0,b}` and the prescribed measurement equivalences `S.eqM s`. -/
def ContextualityScenario.effectRelSubspace (S : ContextualityScenario) :
    Submodule ℝ (S.EffectIdx → ℝ) :=
  Submodule.span ℝ
    (Set.range (fun y : Fin S.nM =>
      (∑ b : Fin (S.o y), Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ)) -
      (∑ b : Fin (S.o ⟨0, S.hnM⟩), Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ))) ∪
     Set.range S.eqM)

/-- The set `Z` of null effects: effects `(y, b)` that appear with strictly positive weight in
some entrywise nonnegative vector of `W_M = S.effectRelSubspace`. -/
def ContextualityScenario.nullEffects (S : ContextualityScenario) : Set S.EffectIdx :=
  {e | ∃ w ∈ S.effectRelSubspace, (∀ e', 0 ≤ w e') ∧ 0 < w e}

/-- The subspace `U_Z = W_M + span {e_{b,y} : (b, y) ∈ Z}` killed when passing to the operational
effect space `V_eff`. -/
def ContextualityScenario.nullSpan (S : ContextualityScenario) :
    Submodule ℝ (S.EffectIdx → ℝ) :=
  S.effectRelSubspace ⊔ Submodule.span ℝ ((fun e => Pi.single e (1 : ℝ)) '' S.nullEffects)

/-- The operational effect space `V_eff = ℝ^{N_E} / U_Z`. -/
abbrev ContextualityScenario.effectQuot (S : ContextualityScenario) :=
  (S.EffectIdx → ℝ) ⧸ S.nullSpan

/-- Equivalence class `[b|y] ∈ V_eff` of an effect `e = (y, b)`. -/
def ContextualityScenario.effectClass (S : ContextualityScenario) (e : S.EffectIdx) :
    S.effectQuot :=
  Submodule.Quotient.mk (Pi.single e (1 : ℝ))

/-- The unit effect `u = ∑_b [b|0] ∈ V_eff`. -/
def ContextualityScenario.unitEffect (S : ContextualityScenario) : S.effectQuot :=
  ∑ b : Fin (S.o ⟨0, S.hnM⟩), S.effectClass ⟨⟨0, S.hnM⟩, b⟩

section ConeClosure

/-- Carathéodory's theorem for finitely generated cones: any nonnegative linear combination of a
finite set of vectors can be written as a nonnegative linear combination of a linearly
independent subset. -/
private lemma caratheodory_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset E) (c : E → ℝ) (hc : ∀ x ∈ s, 0 ≤ c x) :
    ∃ (t : Finset E) (d : E → ℝ),
      t ⊆ s ∧ LinearIndependent ℝ (fun x : t => (x : E)) ∧
      (∀ x ∈ t, 0 ≤ d x) ∧ ∑ x ∈ t, d x • x = ∑ x ∈ s, c x • x := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s c with
  | ind k ih =>
    by_cases hli : LinearIndependent ℝ (fun x : s => (x : E))
    · exact ⟨s, c, Finset.Subset.refl s, hli, hc, rfl⟩
    · by_cases hzero : ∃ x₀ ∈ s, c x₀ = 0
      · rcases hzero with ⟨x₀, hx₀, hcx₀⟩
        have hlt : (s.erase x₀).card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hx₀
        obtain ⟨t, d, hts, htli, hd, hsum⟩ :=
          ih (s.erase x₀).card hlt (s.erase x₀) c (fun x hx => hc x (Finset.mem_of_mem_erase hx)) rfl
        refine ⟨t, d, hts.trans (Finset.erase_subset _ _), htli, hd, ?_⟩
        rw [hsum, Finset.sum_erase_eq_sub hx₀, hcx₀, zero_smul, sub_zero]
      · push Not at hzero
        rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        rcases hli with ⟨a, ha_sum, ⟨⟨x₁, hx₁⟩, hax₁⟩⟩
        have hex_pos_a : ∃ a' : s → ℝ, (∑ x : s, a' x • (x : E) = 0) ∧ ∃ x : s, 0 < a' x := by
          rcases lt_or_gt_of_ne hax₁ with hneg | hpos
          · refine ⟨fun x => -a x, ?_, ⟨x₁, hx₁⟩, neg_pos.mpr hneg⟩
            simpa [neg_smul, Finset.sum_neg_distrib] using congr_arg Neg.neg ha_sum
          · exact ⟨a, ha_sum, ⟨x₁, hx₁⟩, hpos⟩
        rcases hex_pos_a with ⟨a', ha'_sum, ⟨x₂, hax₂⟩⟩
        let P : Finset s := Finset.univ.filter (fun x => 0 < a' x)
        have hP_nonempty : P.Nonempty := ⟨x₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hax₂⟩⟩
        obtain ⟨x₀, hx₀P, hx₀_min⟩ := P.exists_min_image (fun x : s => c x / a' x) hP_nonempty
        have hax₀ : 0 < a' x₀ := (Finset.mem_filter.1 hx₀P).2
        let lam : ℝ := c x₀ / a' x₀
        let c' : E → ℝ := fun x => if hx : x ∈ s then c x - lam * a' ⟨x, hx⟩ else 0
        have hc'_nonneg : ∀ x ∈ s, 0 ≤ c' x := by
          intro x hx
          dsimp only [c']
          simp only [hx, ↓reduceDIte]
          by_cases hax : 0 < a' ⟨x, hx⟩
          · have hle : lam ≤ c x / a' ⟨x, hx⟩ :=
              hx₀_min ⟨x, hx⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hax⟩)
            have hmul : lam * a' ⟨x, hx⟩ ≤ c x := (le_div_iff₀ hax).1 hle
            linarith
          · push Not at hax
            have hlam_nonneg : 0 ≤ lam := div_nonneg (hc x₀ x₀.2) hax₀.le
            have hprod : lam * a' ⟨x, hx⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nonneg hax
            linarith [hc x hx]
        have hc'_x₀ : c' x₀ = 0 := by
          dsimp only [c', lam]
          simp only [x₀.2, ↓reduceDIte]
          rw [div_mul_cancel₀ _ hax₀.ne', sub_self]
        have hsum_eq : ∑ x ∈ s, c' x • x = ∑ x ∈ s, c x • x := by
          have h1 : ∑ x ∈ s, c' x • x = ∑ x : s, c' x • (x : E) :=
            (Finset.sum_attach s (fun x => c' x • x)).symm
          have h2 : ∑ x ∈ s, c x • x = ∑ x : s, c x • (x : E) :=
            (Finset.sum_attach s (fun x => c x • x)).symm
          rw [h1, h2]
          have h3 : ∑ x : s, c' x • (x : E) =
              ∑ x : s, c x • (x : E) - lam • ∑ x : s, a' x • (x : E) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [c']
            simp only [x.2, ↓reduceDIte]
            rw [sub_smul, mul_smul]
          rw [h3, ha'_sum, smul_zero, sub_zero]
        have hlt : (s.erase x₀.1).card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem x₀.2
        obtain ⟨t, d, hts, htli, hd, htsum⟩ :=
          ih (s.erase x₀.1).card hlt (s.erase x₀.1) c'
            (fun x hx => hc'_nonneg x (Finset.mem_of_mem_erase hx)) rfl
        refine ⟨t, d, hts.trans (Finset.erase_subset _ _), htli, hd, ?_⟩
        rw [htsum, Finset.sum_erase_eq_sub x₀.2, hc'_x₀, zero_smul, sub_zero, hsum_eq]

/-- The conic hull of a finite linearly independent set in a finite-dimensional real normed space
is closed. -/
private lemma isClosed_conicHull_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (t : Finset E)
    (hli : LinearIndependent ℝ (fun x : t => (x : E))) :
    IsClosed {v : E | ∃ d : E → ℝ, (∀ x ∈ t, 0 ≤ d x) ∧ ∑ x ∈ t, d x • x = v} := by
  classical
  let L : (t → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun x : t => (x : E))
  have hLker : LinearMap.ker L = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun d hd => by
      funext x
      exact Fintype.linearIndependent_iff.1 hli d
        (by simpa [L, Fintype.linearCombination_apply] using hd) x
  obtain ⟨g, hgf⟩ := L.exists_leftInverse_of_injective hLker
  have hset : {v : E | ∃ d : E → ℝ, (∀ x ∈ t, 0 ≤ d x) ∧ ∑ x ∈ t, d x • x = v} =
      (LinearMap.range L : Set E) ∩ ⋂ x : t, {v : E | 0 ≤ g v x} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range,
      Set.mem_iInter]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hvL : L (fun x : t => d x) = ∑ x ∈ t, d x • x := by
        simpa [L, Fintype.linearCombination_apply] using
          (Finset.sum_attach t (fun x => d x • x))
      refine ⟨⟨fun x : t => d x, hvL⟩, fun x => ?_⟩
      have hgv : g (L (fun y : t => d y)) = fun y : t => d y :=
        LinearMap.congr_fun hgf (fun y : t => d y)
      rw [← hvL, hgv]
      exact hd x.1 x.2
    · rintro ⟨⟨d, rfl⟩, hgd⟩
      have hgv : g (L d) = d := LinearMap.congr_fun hgf d
      refine ⟨fun x => if hx : x ∈ t then d ⟨x, hx⟩ else 0, fun x hx => ?_, ?_⟩
      · simp only [hx, ↓reduceDIte]; simpa [hgv] using hgd ⟨x, hx⟩
      · rw [← Finset.sum_attach t]
        simp [L, Fintype.linearCombination_apply]
  rw [hset]
  refine IsClosed.inter (Submodule.isClosed_of_finiteDimensional _) ?_
  refine isClosed_iInter fun x => ?_
  have hcont : Continuous (fun v : E => g v x) :=
    (continuous_apply x).comp (LinearMap.continuous_of_finiteDimensional g)
  exact isClosed_Ici.preimage hcont

/-- The conic hull of any finite set in a finite-dimensional real normed space is closed. -/
private lemma isClosed_conicHull_finset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (s : Finset E) :
    IsClosed {v : E | ∃ c : E → ℝ, (∀ x ∈ s, 0 ≤ c x) ∧ ∑ x ∈ s, c x • x = v} := by
  classical
  let indSubs : Finset (Finset E) :=
    s.powerset.filter (fun t => LinearIndependent ℝ (fun x : t => (x : E)))
  have heq : {v : E | ∃ c : E → ℝ, (∀ x ∈ s, 0 ≤ c x) ∧ ∑ x ∈ s, c x • x = v} =
      ⋃ t ∈ indSubs, {v : E | ∃ d : E → ℝ, (∀ x ∈ t, 0 ≤ d x) ∧ ∑ x ∈ t, d x • x = v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨t, d, hts, htli, hd, hsum⟩ := caratheodory_cone s c hc
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hts, htli⟩, d, hd, hsum⟩
    · rintro ⟨t, ht, d, hd, rfl⟩
      have hts : t ⊆ s := Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1
      refine ⟨fun x => if x ∈ t then d x else 0, fun x _ => ?_, ?_⟩
      · dsimp only; split_ifs with hx
        · exact hd x hx
        · exact le_rfl
      · rw [← Finset.sum_subset hts]
        · exact Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
  rw [heq]
  exact indSubs.finite_toSet.isClosed_biUnion fun t ht =>
    isClosed_conicHull_of_linearIndependent t (Finset.mem_filter.1 ht).2

end ConeClosure

/-! ### Part 3: Cone Duality and Farkas' Lemma for `Ξ_M` -/

section XiMDuality

/-- Helper dot product on `S.EffectIdx → ℝ`. -/
private def effDot (S : ContextualityScenario) (u v : S.EffectIdx → ℝ) : ℝ :=
  ∑ e : S.EffectIdx, u e * v e

private lemma effDot_single_left (S : ContextualityScenario) (e : S.EffectIdx)
    (v : S.EffectIdx → ℝ) :
    effDot S (Pi.single e (1 : ℝ)) v = v e := by
  simp [effDot, Pi.single_apply]

private lemma effDot_sum_outcomes (S : ContextualityScenario) (y : Fin S.nM)
    (v : S.EffectIdx → ℝ) :
    effDot S (∑ b : Fin (S.o y), Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ)) v =
      ∑ b : Fin (S.o y), v ⟨y, b⟩ := by
  simp only [effDot, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Pi.single_apply]

/-- The unit vector `u_0 = ∑_b e_{0,b}` for the 0-th measurement. -/
private def unitVec (S : ContextualityScenario) : S.EffectIdx → ℝ :=
  ∑ b : Fin (S.o ⟨0, S.hnM⟩), Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ)

/-- Linear functional `v ↦ effDot S (unitVec S) v`. -/
private def unitDotLin (S : ContextualityScenario) : (S.EffectIdx → ℝ) →ₗ[ℝ] ℝ where
  toFun v := effDot S (unitVec S) v
  map_add' x y := by simp [effDot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [effDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring

/-- Response cone `C_M = {ξ ≥ 0 | ξ ⊥ W_M}`. -/
private def responseCone (S : ContextualityScenario) : Set (S.EffectIdx → ℝ) :=
  {ξ | (∀ e, 0 ≤ ξ e) ∧ ∀ w ∈ S.effectRelSubspace, effDot S w ξ = 0}

private lemma mem_responseCone_iff (S : ContextualityScenario) (ξ : S.EffectIdx → ℝ) :
    ξ ∈ responseCone S ↔
      (∀ e, 0 ≤ ξ e) ∧
      (∀ y : Fin S.nM, ∑ b : Fin (S.o y), ξ ⟨y, b⟩ = ∑ b : Fin (S.o ⟨0, S.hnM⟩), ξ ⟨⟨0, S.hnM⟩, b⟩) ∧
      (∀ s : Fin S.rM, ∑ e, S.eqM s e * ξ e = 0) := by
  constructor
  · rintro ⟨hnn, horth⟩
    refine ⟨hnn, fun y => ?_, fun s => ?_⟩
    · have hmem : (∑ b : Fin (S.o y), Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ)) -
          (∑ b : Fin (S.o ⟨0, S.hnM⟩), Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ)) ∈
          S.effectRelSubspace :=
        Submodule.subset_span (Or.inl ⟨y, rfl⟩)
      have h0 := horth _ hmem
      simp only [effDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0
      have h1 := effDot_sum_outcomes S y ξ
      have h2 := effDot_sum_outcomes S ⟨0, S.hnM⟩ ξ
      simp only [effDot] at h1 h2
      linarith
    · exact horth _ (Submodule.subset_span (Or.inr ⟨s, rfl⟩))
  · rintro ⟨hnn, hnorm, heqM⟩
    refine ⟨hnn, fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨y, rfl⟩ | ⟨s, rfl⟩
      · simp only [effDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have h1 := effDot_sum_outcomes S y ξ
        have h2 := effDot_sum_outcomes S ⟨0, S.hnM⟩ ξ
        simp only [effDot] at h1 h2
        linarith [hnorm y]
      · exact heqM s
    | zero => simp [effDot]
    | add u₁ u₂ _ _ h₁ h₂ =>
      simp only [effDot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h₁ h₂ ⊢
      linarith
    | smul c u _ h =>
      simp only [effDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h ⊢
      rw [h, mul_zero]

private lemma mem_XiM_iff_mem_responseCone (S : ContextualityScenario) (ξ : S.EffectIdx → ℝ) :
    ξ ∈ S.XiM ↔ ξ ∈ responseCone S ∧ effDot S (unitVec S) ξ = 1 := by
  rw [ContextualityScenario.XiM, Set.mem_ofPred_eq, mem_responseCone_iff, unitVec,
    effDot_sum_outcomes]
  constructor
  · rintro ⟨hnn, hnorm, heqM⟩
    exact ⟨⟨hnn, fun y => by rw [hnorm y, hnorm ⟨0, S.hnM⟩], heqM⟩, hnorm ⟨0, S.hnM⟩⟩
  · rintro ⟨⟨hnn, hnorm, heqM⟩, h1⟩
    exact ⟨hnn, fun y => by rw [hnorm y, h1], heqM⟩

private lemma eq_zero_of_mem_responseCone_of_unitDot_eq_zero (S : ContextualityScenario)
    {ξ : S.EffectIdx → ℝ} (hξ : ξ ∈ responseCone S) (h0 : effDot S (unitVec S) ξ = 0) :
    ξ = 0 := by
  rw [mem_responseCone_iff] at hξ
  rw [unitVec, effDot_sum_outcomes] at h0
  ext ⟨y, b⟩
  have hsum : ∑ b' : Fin (S.o y), ξ ⟨y, b'⟩ = 0 := by rw [hξ.2.1 y, h0]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hξ.1 ⟨y, b'⟩).1 hsum b (Finset.mem_univ b)

private lemma unitDot_pos_of_mem_responseCone (S : ContextualityScenario)
    {ξ : S.EffectIdx → ℝ} (hξ : ξ ∈ responseCone S) (hne : ξ ≠ 0) :
    0 < effDot S (unitVec S) ξ := by
  have hnn : 0 ≤ effDot S (unitVec S) ξ := by
    rw [unitVec, effDot_sum_outcomes]
    exact Finset.sum_nonneg fun b _ => hξ.1 ⟨⟨0, S.hnM⟩, b⟩
  exact lt_of_le_of_ne hnn fun h => hne (eq_zero_of_mem_responseCone_of_unitDot_eq_zero S hξ h.symm)

private lemma smul_mem_XiM_of_mem_responseCone (S : ContextualityScenario)
    {ξ : S.EffectIdx → ℝ} (hξ : ξ ∈ responseCone S) (hne : ξ ≠ 0) :
    (effDot S (unitVec S) ξ)⁻¹ • ξ ∈ S.XiM := by
  have hpos := unitDot_pos_of_mem_responseCone S hξ hne
  rw [mem_XiM_iff_mem_responseCone]
  refine ⟨⟨fun e => mul_nonneg (inv_nonneg.2 hpos.le) (hξ.1 e), fun w hw => ?_⟩, ?_⟩
  · have hmul : effDot S w ((effDot S (unitVec S) ξ)⁻¹ • ξ) =
        (effDot S (unitVec S) ξ)⁻¹ * effDot S w ξ := by
      simp only [effDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hmul, hξ.2 w hw, mul_zero]
  · have hmul : effDot S (unitVec S) ((effDot S (unitVec S) ξ)⁻¹ • ξ) =
        (effDot S (unitVec S) ξ)⁻¹ * effDot S (unitVec S) ξ := by
      simp only [effDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hmul, inv_mul_cancel₀ hpos.ne']

/-- The Euclidean-space version of the cone `ℝ_{\ge 0}^{N_E} + W_M` as a `ProperCone`. -/
private noncomputable def dualEffectProperCone (S : ContextualityScenario) :
    ProperCone ℝ (EuclideanSpace ℝ S.EffectIdx) := by
  classical
  let eL : EuclideanSpace ℝ S.EffectIdx ≃L[ℝ] (S.EffectIdx → ℝ) := EuclideanSpace.equiv _ ℝ
  let base : Set (EuclideanSpace ℝ S.EffectIdx) :=
    {x | ∃ (r w : S.EffectIdx → ℝ), (∀ e, 0 ≤ r e) ∧ w ∈ S.effectRelSubspace ∧ eL x = r + w}
  have hclosed : IsClosed base := by
    let bW := Module.finBasis ℝ S.effectRelSubspace
    let fE : S.EffectIdx → EuclideanSpace ℝ S.EffectIdx := fun e => eL.symm (Pi.single e (1 : ℝ))
    let fWp : Fin (Module.finrank ℝ S.effectRelSubspace) → EuclideanSpace ℝ S.EffectIdx :=
      fun i => eL.symm (bW i : S.EffectIdx → ℝ)
    let fWm : Fin (Module.finrank ℝ S.effectRelSubspace) → EuclideanSpace ℝ S.EffectIdx :=
      fun i => eL.symm (-(bW i : S.EffectIdx → ℝ))
    let gens : Finset (EuclideanSpace ℝ S.EffectIdx) :=
      (Finset.univ.image fE) ∪ ((Finset.univ.image fWp) ∪ (Finset.univ.image fWm))
    have hbase_eq : base =
        {v | ∃ c : EuclideanSpace ℝ S.EffectIdx → ℝ,
          (∀ x ∈ gens, 0 ≤ c x) ∧ ∑ x ∈ gens, c x • x = v} := by
      ext v
      simp only [base, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, w, hr, hw, hv⟩
        let d := bW.repr ⟨w, hw⟩
        let cE : S.EffectIdx → ℝ := r
        let cWp : Fin (Module.finrank ℝ S.effectRelSubspace) → ℝ := fun i => max (d i) 0
        let cWm : Fin (Module.finrank ℝ S.effectRelSubspace) → ℝ := fun i => max (-d i) 0
        have hw_eq : w = ∑ i, (cWp i • (bW i : S.EffectIdx → ℝ) +
            cWm i • (-(bW i : S.EffectIdx → ℝ))) := by
          have hrepr : (⟨w, hw⟩ : S.effectRelSubspace) = ∑ i, d i • bW i :=
            (bW.sum_repr ⟨w, hw⟩).symm
          have hval : w = ∑ i, d i • (bW i : S.EffectIdx → ℝ) := by
            have := congr_arg Subtype.val hrepr
            simpa using this
          rw [hval]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
          congr 1
          dsimp [cWp, cWm]
          rcases le_total 0 (d i) with h | h
          · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
          · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
        let c : EuclideanSpace ℝ S.EffectIdx → ℝ := fun x =>
          (∑ e : S.EffectIdx, if fE e = x then cE e else 0) +
          (∑ i, if fWp i = x then cWp i else 0) +
          (∑ i, if fWm i = x then cWm i else 0)
        refine ⟨c, fun x _ => ?_, ?_⟩
        · exact add_nonneg (add_nonneg
            (Finset.sum_nonneg fun e _ => by split_ifs <;> [exact hr e; exact le_rfl])
            (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl]))
            (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact le_max_right _ _; exact le_rfl])
        · have hsum_gen : ∀ {ι : Type} [Fintype ι] (f : ι → EuclideanSpace ℝ S.EffectIdx)
              (a : ι → ℝ), (∀ i, f i ∈ gens) →
              ∑ x ∈ gens, (∑ i, if f i = x then a i else 0) • x = ∑ i, a i • f i := by
            intro ι _ f a hf
            simp_rw [Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (f i)]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro hni; exact (hni (hf i)).elim
          have h1 := hsum_gen (ι := S.EffectIdx) fE cE
            (fun e => Finset.mem_union_left _ (Finset.mem_image_of_mem fE (Finset.mem_univ e)))
          have h2 := hsum_gen (ι := Fin (Module.finrank ℝ S.effectRelSubspace)) fWp cWp
            (fun i => Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem fWp (Finset.mem_univ i))))
          have h3 := hsum_gen (ι := Fin (Module.finrank ℝ S.effectRelSubspace)) fWm cWm
            (fun i => Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem fWm (Finset.mem_univ i))))
          have hsplit : ∑ x ∈ gens, c x • x =
              (∑ e : S.EffectIdx, cE e • fE e) +
              (∑ i, cWp i • fWp i) +
              (∑ i, cWm i • fWm i) := by
            simp only [c, add_smul, Finset.sum_add_distrib, h1, h2, h3]
          rw [hsplit]
          apply eL.injective
          rw [hv, map_add, map_add, map_sum, map_sum, map_sum]
          simp_rw [map_smul, fE, fWp, fWm, ContinuousLinearEquiv.apply_symm_apply]
          have hr_eq : ∑ e : S.EffectIdx, cE e • Pi.single e (1 : ℝ) = r := by
            ext e'; simp [cE, Finset.sum_apply, Pi.single_apply]
          rw [hr_eq, hw_eq, Finset.sum_add_distrib, add_assoc]
      · rintro ⟨c, hc, rfl⟩
        have hmem_base : ∀ x ∈ gens, x ∈ base := by
          intro x hx
          simp only [gens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨e, rfl⟩ | (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · refine ⟨Pi.single e (1 : ℝ), 0, fun e' => ?_, S.effectRelSubspace.zero_mem, by simp [fE]⟩
            simp [Pi.single_apply]; split_ifs <;> norm_num
          · exact ⟨0, (bW i : S.EffectIdx → ℝ), fun _ => le_rfl, (bW i).2, by simp [fWp]⟩
          · exact ⟨0, -(bW i : S.EffectIdx → ℝ), fun _ => le_rfl,
              S.effectRelSubspace.neg_mem (bW i).2, by simp [fWm]⟩
        suffices ∀ s : Finset (EuclideanSpace ℝ S.EffectIdx),
            (∀ x ∈ s, 0 ≤ c x) → (∀ x ∈ s, x ∈ base) → ∑ x ∈ s, c x • x ∈ base from
          this gens hc hmem_base
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _ _
          exact ⟨0, 0, fun _ => le_rfl, S.effectRelSubspace.zero_mem, by simp⟩
        | @insert a s' ha ih =>
          intro hcs hbs
          rw [Finset.sum_insert ha]
          obtain ⟨r₁, w₁, hr₁, hw₁, ha_eq⟩ := hbs a (Finset.mem_insert_self a s')
          obtain ⟨r₂, w₂, hr₂, hw₂, hs_eq⟩ := ih
            (fun x hx => hcs x (Finset.mem_insert_of_mem hx))
            (fun x hx => hbs x (Finset.mem_insert_of_mem hx))
          have hca : 0 ≤ c a := hcs a (Finset.mem_insert_self a s')
          refine ⟨c a • r₁ + r₂, c a • w₁ + w₂,
            fun e => add_nonneg (mul_nonneg hca (hr₁ e)) (hr₂ e),
            S.effectRelSubspace.add_mem (S.effectRelSubspace.smul_mem (c a) hw₁) hw₂, ?_⟩
          rw [map_add, map_smul, ha_eq, hs_eq, smul_add]
          abel
    rw [hbase_eq]
    exact isClosed_conicHull_finset gens
  exact
    { carrier := base
      add_mem' := by
        rintro x y ⟨r₁, w₁, hr₁, hw₁, hx⟩ ⟨r₂, w₂, hr₂, hw₂, hy⟩
        refine ⟨r₁ + r₂, w₁ + w₂, fun e => add_nonneg (hr₁ e) (hr₂ e),
          S.effectRelSubspace.add_mem hw₁ hw₂, ?_⟩
        rw [map_add, hx, hy]; abel
      zero_mem' := ⟨0, 0, fun _ => le_rfl, S.effectRelSubspace.zero_mem, by simp⟩
      smul_mem' := by
        rintro ⟨c, hc⟩ x ⟨r, w, hr, hw, hx⟩
        refine ⟨c • r, c • w, fun e => mul_nonneg hc (hr e),
          S.effectRelSubspace.smul_mem c hw, ?_⟩
        change eL (c • x) = c • r + c • w
        rw [map_smul, hx, smul_add]
      isClosed' := hclosed }

private lemma inner_euclidean_eq_effDot (S : ContextualityScenario)
    (x y : EuclideanSpace ℝ S.EffectIdx) :
    inner ℝ x y = effDot S (EuclideanSpace.equiv _ ℝ x) (EuclideanSpace.equiv _ ℝ y) := by
  simp [PiLp.inner_apply, effDot, mul_comm]

/-- Key Farkas duality lemma: a vector `v : S.EffectIdx → ℝ` has `effDot S v ξ ≥ 0` for all
`ξ ∈ responseCone S` if and only if `v ∈ ℝ_{\ge 0}^{N_E} + W_M`. -/
private lemma farkas_responseCone (S : ContextualityScenario) (v : S.EffectIdx → ℝ) :
    (∀ ξ ∈ responseCone S, 0 ≤ effDot S v ξ) ↔
      ∃ (r w : S.EffectIdx → ℝ), (∀ e, 0 ≤ r e) ∧ w ∈ S.effectRelSubspace ∧ v = r + w := by
  let eL : EuclideanSpace ℝ S.EffectIdx ≃L[ℝ] (S.EffectIdx → ℝ) := EuclideanSpace.equiv _ ℝ
  let C := dualEffectProperCone S
  have hinner_eq : ∀ y : EuclideanSpace ℝ S.EffectIdx,
      y ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ S.EffectIdx)) ↔
        eL y ∈ responseCone S := by
    intro y
    rw [ProperCone.mem_innerDual]
    constructor
    · intro hy
      refine ⟨fun e => ?_, fun w hw => ?_⟩
      · have hmem : eL.symm (Pi.single e (1 : ℝ)) ∈ (C : Set _) :=
          ⟨Pi.single e (1 : ℝ), 0, fun e' => by simp [Pi.single_apply]; split_ifs <;> norm_num,
            S.effectRelSubspace.zero_mem, by rw [add_zero]; exact eL.apply_symm_apply _⟩
        have h := hy hmem
        rw [inner_euclidean_eq_effDot] at h
        change 0 ≤ effDot S (eL (eL.symm (Pi.single e (1 : ℝ)))) (eL y) at h
        rw [eL.apply_symm_apply, effDot_single_left] at h
        exact h
      · have hmem_pos : eL.symm w ∈ (C : Set _) :=
          ⟨0, w, fun _ => le_rfl, hw, by rw [zero_add]; exact eL.apply_symm_apply _⟩
        have hmem_neg : eL.symm (-w) ∈ (C : Set _) :=
          ⟨0, -w, fun _ => le_rfl, S.effectRelSubspace.neg_mem hw,
            by rw [zero_add]; exact eL.apply_symm_apply _⟩
        have h1 := hy hmem_pos
        have h2 := hy hmem_neg
        rw [inner_euclidean_eq_effDot] at h1 h2
        change 0 ≤ effDot S (eL (eL.symm w)) (eL y) at h1
        change 0 ≤ effDot S (eL (eL.symm (-w))) (eL y) at h2
        rw [eL.apply_symm_apply] at h1 h2
        have h2' : -effDot S w (eL y) ≥ 0 := by
          simpa [effDot, Finset.sum_neg_distrib] using h2
        linarith
    · rintro hξ x ⟨r, w, hr, hw, hx⟩
      rw [inner_euclidean_eq_effDot]
      change 0 ≤ effDot S (eL x) (eL y)
      rw [hx]
      have hadd : effDot S (r + w) (eL y) = effDot S r (eL y) + effDot S w (eL y) := by
        simp [effDot, add_mul, Finset.sum_add_distrib]
      rw [hadd, hξ.2 w hw, add_zero]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hr e) (hξ.1 e)
  have hdd := ProperCone.innerDual_innerDual C
  have hmem_iff : eL.symm v ∈ C ↔
      ∀ y ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ S.EffectIdx)),
        0 ≤ inner ℝ y (eL.symm v) := by
    conv_lhs => rw [← hdd]
    rw [ProperCone.mem_innerDual]
    rfl
  constructor
  · intro hv
    have hvC : eL.symm v ∈ C := hmem_iff.2 fun y hy => by
      rw [real_inner_comm, inner_euclidean_eq_effDot, ContinuousLinearEquiv.apply_symm_apply]
      exact hv (eL y) ((hinner_eq y).1 hy)
    rcases hvC with ⟨r, w, hr, hw, heq⟩
    simp only [eL, ContinuousLinearEquiv.apply_symm_apply] at heq
    exact ⟨r, w, hr, hw, heq⟩
  · rintro ⟨r, w, hr, hw, rfl⟩ ξ hξ
    have hadd : effDot S (r + w) ξ = effDot S r ξ + effDot S w ξ := by
      simp [effDot, add_mul, Finset.sum_add_distrib]
    rw [hadd, hξ.2 w hw, add_zero]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hr e) (hξ.1 e)

/-- **Theorem 2(2) (`xiM_eq_empty_iff`):** The measurement response polytope `Ξ_M` is empty if and
only if the effect-relation subspace `W_M = S.effectRelSubspace` contains an entrywise strictly
positive vector.

Writeup: Theorem 2(2) (§1, §6). -/
theorem xiM_eq_empty_iff (S : ContextualityScenario) :
    S.XiM = ∅ ↔ ∃ w ∈ S.effectRelSubspace, ∀ e, 0 < w e := by
  constructor
  · intro hempty
    have hcone_zero : ∀ ξ ∈ responseCone S, ξ = 0 := by
      intro ξ hξ
      by_contra hne
      have hmem := smul_mem_XiM_of_mem_responseCone S hξ hne
      rw [hempty] at hmem
      exact hmem
    have hneg : ∀ ξ ∈ responseCone S, 0 ≤ effDot S (fun _ => (-1 : ℝ)) ξ := by
      intro ξ hξ
      rw [hcone_zero ξ hξ]
      simp [effDot]
    obtain ⟨r, w', hr, hw', heq⟩ := (farkas_responseCone S (fun _ => -1)).1 hneg
    refine ⟨-w', S.effectRelSubspace.neg_mem hw', fun e => ?_⟩
    have he := congr_fun heq e
    simp only [Pi.add_apply] at he
    have : (-w') e = 1 + r e := by simp; linarith
    linarith [hr e]
  · rintro ⟨w, hw, hwpos⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro ξ hξ
    have hcone := (mem_XiM_iff_mem_responseCone S ξ).1 hξ
    have h0 : effDot S w ξ = 0 := hcone.1.2 w hw
    have hξ0 : ∀ e, ξ e = 0 := fun e => by
      have hterm : w e * ξ e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => mul_nonneg (hwpos e').le (hcone.1.1 e')).1
          h0 e (Finset.mem_univ e)
      exact (mul_eq_zero.1 hterm).resolve_left (hwpos e).ne'
    have h1 := hξ.2.1 ⟨0, S.hnM⟩
    simp [hξ0] at h1

/-- When `Ξ_M` is nonempty, an effect `e` belongs to `S.nullEffects` if and only if it vanishes
identically on `S.XiM`. -/
theorem mem_nullEffects_iff (S : ContextualityScenario) (_hXi : S.XiM.Nonempty) (e : S.EffectIdx) :
    e ∈ S.nullEffects ↔ ∀ ξ ∈ S.XiM, ξ e = 0 := by
  constructor
  · rintro ⟨w, hw, hwnn, hwpos⟩ ξ hξ
    have hcone := (mem_XiM_iff_mem_responseCone S ξ).1 hξ
    have h0 : effDot S w ξ = 0 := hcone.1.2 w hw
    have hterm : w e * ξ e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => mul_nonneg (hwnn e') (hcone.1.1 e')).1
        h0 e (Finset.mem_univ e)
    exact (mul_eq_zero.1 hterm).resolve_left hwpos.ne'
  · intro hvanish
    have hcone_vanish : ∀ ξ ∈ responseCone S, ξ e = 0 := by
      intro ξ hξ
      by_cases h0 : ξ = 0
      · simp [h0]
      · have hpos := unitDot_pos_of_mem_responseCone S hξ h0
        have hmem := smul_mem_XiM_of_mem_responseCone S hξ h0
        have hve := hvanish _ hmem
        simp only [Pi.smul_apply, smul_eq_mul] at hve
        exact (mul_eq_zero.1 hve).resolve_left (inv_ne_zero hpos.ne')
    have hneg : ∀ ξ ∈ responseCone S, 0 ≤ effDot S (-Pi.single e (1 : ℝ)) ξ := by
      intro ξ hξ
      have : effDot S (-Pi.single e (1 : ℝ)) ξ = -effDot S (Pi.single e (1 : ℝ)) ξ := by
        simp [effDot, Finset.sum_neg_distrib]
      rw [this, effDot_single_left, hcone_vanish ξ hξ, neg_zero]
    obtain ⟨r, w', hr, hw', heq⟩ := (farkas_responseCone S (-Pi.single e (1 : ℝ))).1 hneg
    refine ⟨-w', S.effectRelSubspace.neg_mem hw', fun e' => ?_, ?_⟩
    · have he' := congr_fun heq e'
      simp only [Pi.neg_apply, Pi.add_apply, Pi.single_apply] at he' ⊢
      split_ifs at he' with h
      · linarith [hr e']
      · linarith [hr e']
    · have he := congr_fun heq e
      simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same] at he ⊢
      linarith [hr e]

end XiMDuality

/-! ### Part 4: Simpliciality Criterion for `Ξ_M` -/

section XiMSimplex

/-- The orthogonal complement `U_Z^⊥` of `S.nullSpan` in `S.EffectIdx → ℝ` under `effDot`. -/
private def nullSpanOrth (S : ContextualityScenario) : Submodule ℝ (S.EffectIdx → ℝ) where
  carrier := {ξ | ∀ u ∈ S.nullSpan, effDot S u ξ = 0}
  add_mem' := fun {x y} hx hy u hu => by
    have hadd : effDot S u (x + y) = effDot S u x + effDot S u y := by
      simp [effDot, mul_add, Finset.sum_add_distrib]
    rw [hadd, hx u hu, hy u hu, add_zero]
  zero_mem' := fun u _ => by simp [effDot]
  smul_mem' := fun c {x} hx u hu => by
    have hmul : effDot S u (c • x) = c * effDot S u x := by
      simp only [effDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hmul, hx u hu, mul_zero]

private lemma mem_nullSpanOrth_iff (S : ContextualityScenario) (ξ : S.EffectIdx → ℝ) :
    ξ ∈ nullSpanOrth S ↔
      (∀ w ∈ S.effectRelSubspace, effDot S w ξ = 0) ∧ (∀ e ∈ S.nullEffects, ξ e = 0) := by
  constructor
  · intro h
    refine ⟨fun w hw => h w (Submodule.mem_sup_left hw), fun e he => ?_⟩
    have hmem : Pi.single e (1 : ℝ) ∈ S.nullSpan :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨e, he, rfl⟩)
    simpa [effDot_single_left] using h _ hmem
  · rintro ⟨hW, hZ⟩ u hu
    rcases Submodule.mem_sup.1 hu with ⟨w, hw, z, hz, rfl⟩
    have hadd : effDot S (w + z) ξ = effDot S w ξ + effDot S z ξ := by
      simp [effDot, add_mul, Finset.sum_add_distrib]
    rw [hadd, hW w hw, zero_add]
    clear hu hadd hw w
    induction hz using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨e, he, rfl⟩
      rw [effDot_single_left, hZ e he]
    | zero => simp [effDot]
    | add v₁ v₂ _ _ h₁ h₂ =>
      simp only [effDot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h₁ h₂ ⊢
      linarith
    | smul c v _ h =>
      simp only [effDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h ⊢
      rw [h, mul_zero]

private lemma responseCone_subset_nullSpanOrth (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    responseCone S ⊆ (nullSpanOrth S : Set (S.EffectIdx → ℝ)) := by
  intro ξ hξ
  rw [SetLike.mem_coe, mem_nullSpanOrth_iff]
  refine ⟨hξ.2, fun e he => ?_⟩
  by_cases h0 : ξ = 0
  · simp [h0]
  · have hpos := unitDot_pos_of_mem_responseCone S hξ h0
    have hve := (mem_nullEffects_iff S hXi e).1 he _ (smul_mem_XiM_of_mem_responseCone S hξ h0)
    simp only [Pi.smul_apply, smul_eq_mul] at hve
    exact (mul_eq_zero.1 hve).resolve_left (inv_ne_zero hpos.ne')

/-- The canonical pairing `V_eff →ₗ[ℝ] U_Z^⊥ →ₗ[ℝ] ℝ` induced by `effDot`. -/
private noncomputable def effPairing (S : ContextualityScenario) :
    S.effectQuot →ₗ[ℝ] nullSpanOrth S →ₗ[ℝ] ℝ :=
  S.nullSpan.liftQ
    { toFun := fun u =>
        { toFun := fun ξ => effDot S u ξ.1
          map_add' := fun x y => by simp [effDot, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [effDot, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring }
      map_add' := fun u₁ u₂ => by
        ext ξ; simp [effDot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext ξ; simp [effDot, mul_assoc, ← Finset.mul_sum] }
    (fun u hu => by
      ext ξ
      exact ξ.2 u hu)

@[simp]
private lemma effPairing_effectClass (S : ContextualityScenario) (e : S.EffectIdx)
    (ξ : nullSpanOrth S) :
    effPairing S (S.effectClass e) ξ = ξ.1 e := by
  change effDot S (Pi.single e (1 : ℝ)) ξ.1 = ξ.1 e
  exact effDot_single_left S e ξ.1

@[simp]
private lemma effPairing_mk (S : ContextualityScenario) (u : S.EffectIdx → ℝ)
    (ξ : nullSpanOrth S) :
    effPairing S (Submodule.Quotient.mk u) ξ = effDot S u ξ.1 := rfl

/-- The canonical linear equivalence `U_Z^⊥ ≃ₗ[ℝ] Module.Dual ℝ V_eff`. -/
private noncomputable def nullSpanOrthEquivDual (S : ContextualityScenario) :
    nullSpanOrth S ≃ₗ[ℝ] Module.Dual ℝ S.effectQuot := by
  let φ : nullSpanOrth S →ₗ[ℝ] Module.Dual ℝ S.effectQuot := (effPairing S).flip
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    ext e
    have h0 := LinearMap.congr_fun hξ (S.effectClass e)
    simpa [φ] using h0
  have hfin : Module.finrank ℝ (nullSpanOrth S) = Module.finrank ℝ S.effectQuot := by
    let eL : EuclideanSpace ℝ S.EffectIdx ≃L[ℝ] (S.EffectIdx → ℝ) := EuclideanSpace.equiv _ ℝ
    let U : Submodule ℝ (EuclideanSpace ℝ S.EffectIdx) := S.nullSpan.comap eL.toLinearMap
    have hU_fin : Module.finrank ℝ U = Module.finrank ℝ S.nullSpan :=
      LinearEquiv.finrank_eq
        ((eL.toLinearEquiv.submoduleMap U).trans
          (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by simp))))
    have hUorth_eq : Uᗮ = (nullSpanOrth S).comap eL.toLinearMap := by
      ext y
      simp only [Submodule.mem_orthogonal, Submodule.mem_comap, U]
      constructor
      · intro hy u hu
        have h := hy (eL.symm u) (by change eL (eL.symm u) ∈ S.nullSpan; rwa [eL.apply_symm_apply])
        rw [inner_euclidean_eq_effDot] at h
        change effDot S (eL (eL.symm u)) (eL y) = 0 at h
        rwa [eL.apply_symm_apply] at h
      · intro hy x hx
        rw [inner_euclidean_eq_effDot]
        exact hy (eL x) hx
    have hUorth_fin : Module.finrank ℝ Uᗮ = Module.finrank ℝ (nullSpanOrth S) := by
      rw [hUorth_eq]
      exact LinearEquiv.finrank_eq
        ((eL.toLinearEquiv.submoduleMap _).trans
          (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by simp))))
    have h1 := Submodule.finrank_add_finrank_orthogonal U
    have h2 : Module.finrank ℝ S.effectQuot + Module.finrank ℝ S.nullSpan =
        Module.finrank ℝ (S.EffectIdx → ℝ) :=
      Submodule.finrank_quotient_add_finrank S.nullSpan
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ S.EffectIdx) =
        Module.finrank ℝ (S.EffectIdx → ℝ) :=
      LinearEquiv.finrank_eq eL.toLinearEquiv
    omega
  have hφ_bij : Function.Bijective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin.trans (Subspace.dual_finrank_eq.symm))).1 hφ_inj |> fun hsurj => ⟨hφ_inj, hsurj⟩
  exact LinearEquiv.ofBijective φ hφ_bij

private lemma finrank_nullSpanOrth (S : ContextualityScenario) :
    Module.finrank ℝ (nullSpanOrth S) = Module.finrank ℝ S.effectQuot :=
  (nullSpanOrthEquivDual S).finrank_eq.trans Subspace.dual_finrank_eq

/-- When `Ξ_M` is nonempty, there exists a point `ξ_circ ∈ S.XiM` strictly positive on all
non-null effects. -/
private lemma exists_relint_XiM (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    ∃ ξ₀ ∈ S.XiM, ∀ e ∉ S.nullEffects, 0 < ξ₀ e := by
  classical
  let A : Finset S.EffectIdx := Finset.univ.filter (fun e => e ∉ S.nullEffects)
  obtain ⟨ξ_init, hξ_init⟩ := hXi
  have hA_nonempty : A.Nonempty := by
    have h1 := hξ_init.2.1 ⟨0, S.hnM⟩
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hall_null : ∀ e : S.EffectIdx, e ∈ S.nullEffects := fun e => by
      by_contra hnot
      have : e ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ e, hnot⟩
      rw [hA_empty] at this
      exact Finset.notMem_empty e this
    have hall_zero : ∀ e : S.EffectIdx, ξ_init e = 0 := fun e =>
      (mem_nullEffects_iff S ⟨ξ_init, hξ_init⟩ e).1 (hall_null e) ξ_init hξ_init
    simp [hall_zero] at h1
  have hex : ∀ e : S.EffectIdx, ∃ ξ ∈ S.XiM, (e ∉ S.nullEffects → 0 < ξ e) := by
    intro e
    by_cases he : e ∈ S.nullEffects
    · exact ⟨ξ_init, hξ_init, fun h => (h he).elim⟩
    · have hnotall : ¬ ∀ ξ ∈ S.XiM, ξ e = 0 := by
        rwa [← mem_nullEffects_iff S ⟨ξ_init, hξ_init⟩ e]
      push Not at hnotall
      rcases hnotall with ⟨ξ, hξ, hne⟩
      exact ⟨ξ, hξ, fun _ => lt_of_le_of_ne (hξ.1 e) (Ne.symm hne)⟩
  choose ξ_of hξ_mem hξ_pos using hex
  let N : ℝ := (A.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 hA_nonempty.card_pos
  let ξ₀ : S.EffectIdx → ℝ := fun e' => N⁻¹ * ∑ e ∈ A, ξ_of e e'
  refine ⟨ξ₀, ?_, ?_⟩
  · refine ⟨fun e' => mul_nonneg (inv_nonneg.2 hN_pos.le)
        (Finset.sum_nonneg fun e _ => (hξ_mem e).1 e'),
      fun y => ?_, fun s => ?_⟩
    · simp only [ξ₀, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [(hξ_mem _).2.1 y]
      simp [N, inv_mul_cancel₀ hN_pos.ne']
    · simp only [ξ₀]
      have : ∑ e', S.eqM s e' * (N⁻¹ * ∑ e ∈ A, ξ_of e e') =
          N⁻¹ * ∑ e ∈ A, ∑ e', S.eqM s e' * ξ_of e e' := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => ?_
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [this]
      simp [(hξ_mem _).2.2 s]
  · intro e he
    have heA : e ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩
    have hsum_pos : 0 < ∑ e' ∈ A, ξ_of e' e := by
      have hterm_pos : 0 < ξ_of e e := hξ_pos e he
      have hle : ξ_of e e ≤ ∑ e' ∈ A, ξ_of e' e :=
        Finset.single_le_sum (fun e' _ => (hξ_mem e').1 e) heA
      linarith
    exact mul_pos (inv_pos.2 hN_pos) hsum_pos

private lemma vectorSpan_XiM_eq (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    vectorSpan ℝ S.XiM = (nullSpanOrth S) ⊓ LinearMap.ker (unitDotLin S) := by
  obtain ⟨ξ₀, hξ₀, hξ₀_pos⟩ := exists_relint_XiM S hXi
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    have h1 := (mem_XiM_iff_mem_responseCone S ξ₁).1 hξ₁
    have h2 := (mem_XiM_iff_mem_responseCone S ξ₂).1 hξ₂
    refine ⟨(nullSpanOrth S).sub_mem
      (responseCone_subset_nullSpanOrth S hXi h1.1)
      (responseCone_subset_nullSpanOrth S hXi h2.1), ?_⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    change effDot S (unitVec S) ξ₁ - effDot S (unitVec S) ξ₂ = 0
    rw [h1.2, h2.2, sub_self]
  · intro v hv
    rcases hv with ⟨hv_orth, hv_unit⟩
    have hv_unit' : effDot S (unitVec S) v = 0 := hv_unit
    let M : ℝ := 1 + ∑ e : S.EffectIdx, |v e|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ e : S.EffectIdx, |v e| := Finset.sum_nonneg fun e _ => abs_nonneg _
      linarith
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ e : S.EffectIdx, 0 ≤ ξ₀ e + ε * v e := by
      classical
      let A : Finset S.EffectIdx := Finset.univ.filter (fun e => e ∉ S.nullEffects)
      by_cases hA : A.Nonempty
      · obtain ⟨e₀, he₀A, he₀_min⟩ := A.exists_min_image (fun e => ξ₀ e) hA
        have hm_pos : 0 < ξ₀ e₀ := hξ₀_pos e₀ (Finset.mem_filter.1 he₀A).2
        refine ⟨ξ₀ e₀ / M, div_pos hm_pos hM_pos, fun e => ?_⟩
        by_cases he : e ∈ S.nullEffects
        · have hve : v e = 0 := ((mem_nullSpanOrth_iff S v).1 hv_orth).2 e he
          have hξe : ξ₀ e = 0 := (mem_nullEffects_iff S hXi e).1 he ξ₀ hξ₀
          rw [hve, hξe]; simp
        · have hle : ξ₀ e₀ ≤ ξ₀ e := he₀_min e (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩)
          have hvle : |v e| ≤ M := by
            have h1 : |v e| ≤ ∑ e' : S.EffectIdx, |v e'| :=
              Finset.single_le_sum (fun e' _ => abs_nonneg (v e')) (Finset.mem_univ e)
            linarith
          have hmul : (ξ₀ e₀ / M) * |v e| ≤ ξ₀ e₀ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
            exact mul_le_mul_of_nonneg_left hvle hm_pos.le
          have hneg : -(ξ₀ e₀ / M) * |v e| ≤ (ξ₀ e₀ / M) * v e := by
            have := neg_abs_le (v e)
            nlinarith [div_pos hm_pos hM_pos]
          linarith
      · refine ⟨1, zero_lt_one, fun e => ?_⟩
        have he : e ∈ S.nullEffects := by
          by_contra hnot
          exact hA ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hnot⟩⟩
        have hve : v e = 0 := ((mem_nullSpanOrth_iff S v).1 hv_orth).2 e he
        rw [hve, mul_zero, add_zero]
        exact hξ₀.1 e
    rcases hε_ex with ⟨ε, hε_pos, hε_nn⟩
    have hmem : ξ₀ + ε • v ∈ S.XiM := by
      rw [mem_XiM_iff_mem_responseCone]
      have hξ₀_c := (mem_XiM_iff_mem_responseCone S ξ₀).1 hξ₀
      refine ⟨⟨fun e => by simpa using hε_nn e, fun w hw => ?_⟩, ?_⟩
      · have h1 : effDot S w (ξ₀ + ε • v) = effDot S w ξ₀ + ε * effDot S w v := by
          simp only [effDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun e _ => by ring
        rw [h1, hξ₀_c.1.2 w hw, ((mem_nullSpanOrth_iff S v).1 hv_orth).1 w hw, mul_zero, add_zero]
      · have h1 : effDot S (unitVec S) (ξ₀ + ε • v) =
            effDot S (unitVec S) ξ₀ + ε * effDot S (unitVec S) v := by
          simp only [effDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun e _ => by ring
        rw [h1, hξ₀_c.2, hv_unit', mul_zero, add_zero]
    have hv_eq : v = ε⁻¹ • ((ξ₀ + ε • v) -ᵥ ξ₀) := by
      rw [vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hmem hξ₀)

private lemma finrank_vectorSpan_XiM (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ S.XiM) + 1 = Module.finrank ℝ S.effectQuot := by
  let f : nullSpanOrth S →ₗ[ℝ] ℝ := (unitDotLin S).comp (nullSpanOrth S).subtype
  obtain ⟨ξ₀, hξ₀⟩ := hXi
  have hξ₀_c := (mem_XiM_iff_mem_responseCone S ξ₀).1 hξ₀
  have hξ₀_orth : ξ₀ ∈ nullSpanOrth S := responseCone_subset_nullSpanOrth S ⟨ξ₀, hξ₀⟩ hξ₀_c.1
  have hf_surj : Function.Surjective f := fun r =>
    ⟨r • ⟨ξ₀, hξ₀_orth⟩, by
      rw [map_smul]
      change r * effDot S (unitVec S) ξ₀ = r
      rw [hξ₀_c.2, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf_surj, finrank_top, Module.finrank_self, finrank_nullSpanOrth] at hrn
  have hker_eq : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (vectorSpan ℝ S.XiM) := by
    rw [vectorSpan_XiM_eq S ⟨ξ₀, hξ₀⟩]
    let e : LinearMap.ker f ≃ₗ[ℝ] ↥((nullSpanOrth S) ⊓ LinearMap.ker (unitDotLin S)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  omega

/-- **Theorem 2(3) (`xiM_isSimplex_iff`):** Assuming `Ξ_M` is nonempty, `Ξ_M` is a geometric
simplex if and only if there exist `k = finrank ℝ S.effectQuot` active effects
`B 0, …, B (k - 1) ∉ S.nullEffects` whose equivalence classes in `S.effectQuot` are linearly
independent (hence form a basis of `S.effectQuot`) and generate every effect class
`S.effectClass e` as a nonnegative linear combination.

Writeup: Theorem 2(3), assuming Ξ_M ≠ ∅ (§1, §6). -/
theorem xiM_isSimplex_iff (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    IsGeometricSimplex S.XiM ↔
      ∃ (B : Fin (Module.finrank ℝ S.effectQuot) → S.EffectIdx),
        (∀ i, B i ∉ S.nullEffects) ∧
        LinearIndependent ℝ (fun i => S.effectClass (B i)) ∧
        ∀ e : S.EffectIdx, ∃ c : Fin (Module.finrank ℝ S.effectQuot) → ℝ,
          (∀ i, 0 ≤ c i) ∧ S.effectClass e = ∑ i, c i • S.effectClass (B i) := by
  set k := Module.finrank ℝ S.effectQuot with hk_def
  constructor
  · rintro ⟨n, v, hv_aff, hv_hull⟩
    have hnk : n + 1 = k := by
      have h1 := finrank_vectorSpan_XiM S hXi
      have h2 : vectorSpan ℝ S.XiM = vectorSpan ℝ (Set.range v) := by
        rw [hv_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      have h3 := hv_aff.finrank_vectorSpan (Fintype.card_fin (n + 1))
      rw [h2, h3] at h1
      exact h1
    have hv_mem : ∀ j : Fin (n + 1), v j ∈ S.XiM := fun j => by
      rw [hv_hull]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
    have hv_orth : ∀ j : Fin (n + 1), v j ∈ nullSpanOrth S := fun j =>
      responseCone_subset_nullSpanOrth S hXi ((mem_XiM_iff_mem_responseCone S (v j)).1 (hv_mem j)).1
    let vSub : Fin (n + 1) → nullSpanOrth S := fun j => ⟨v j, hv_orth j⟩
    have hv_li : LinearIndependent ℝ vSub := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_val : ∑ j : Fin (n + 1), c j • v j = 0 := by
        have := congr_arg Subtype.val hc
        simpa [vSub] using this
      have hsum_zero : ∑ j : Fin (n + 1), c j = 0 := by
        have hdot : effDot S (unitVec S) (∑ j : Fin (n + 1), c j • v j) = 0 := by
          rw [hc_val]; simp [effDot]
        have hlin : effDot S (unitVec S) (∑ j : Fin (n + 1), c j • v j) =
            ∑ j : Fin (n + 1), c j * effDot S (unitVec S) (v j) := by
          simp only [effDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hlin] at hdot
        simpa [fun j => ((mem_XiM_iff_mem_responseCone S (v j)).1 (hv_mem j)).2] using hdot
      rw [affineIndependent_iff_of_fintype] at hv_aff
      have hwv : Finset.univ.weightedVSub v c = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_zero 0]
        simpa [Finset.weightedVSubOfPoint_apply] using hc_val
      exact hv_aff c hsum_zero hwv
    have hcard_orth : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (nullSpanOrth S) := by
      rw [Fintype.card_fin, finrank_nullSpanOrth, hnk]
    let bv : Module.Basis (Fin (n + 1)) ℝ (nullSpanOrth S) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li hcard_orth
    let eDual : Module.Dual ℝ (nullSpanOrth S) ≃ₗ[ℝ] S.effectQuot :=
      ((nullSpanOrthEquivDual S).dualMap.symm).trans (Module.evalEquiv ℝ S.effectQuot).symm
    let bDual : Fin (n + 1) → S.effectQuot := fun j => eDual (bv.dualBasis j)
    have hbDual_pair : ∀ i j : Fin (n + 1), effPairing S (bDual i) (vSub j) = if i = j then 1 else 0 := by
      intro i j
      have h1 : (Module.evalEquiv ℝ S.effectQuot) (bDual i) =
          (nullSpanOrthEquivDual S).dualMap.symm (bv.dualBasis i) :=
        (Module.evalEquiv ℝ S.effectQuot).apply_symm_apply _
      have h2 : (Module.evalEquiv ℝ S.effectQuot) (bDual i) (nullSpanOrthEquivDual S (vSub j)) =
          effPairing S (bDual i) (vSub j) := rfl
      rw [← h2, h1]
      have h3 : ((nullSpanOrthEquivDual S).dualMap.symm (bv.dualBasis i))
          (nullSpanOrthEquivDual S (vSub j)) = bv.dualBasis i (vSub j) := by
        simp [LinearEquiv.dualMap_apply]
      rw [h3]
      have hbvj : bv j = vSub j := coe_basisOfLinearIndependentOfCardEqFinrank hv_li hcard_orth ▸ rfl
      rw [← hbvj, Module.Basis.dualBasis_apply_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hbDual_li : LinearIndependent ℝ bDual :=
      (bv.dualBasis.linearIndependent).map' eDual.toLinearMap eDual.ker
    have heff_expand : ∀ e : S.EffectIdx,
        S.effectClass e = ∑ j : Fin (n + 1), v j e • bDual j := by
      intro e
      have heq_dual : ∀ ξ : nullSpanOrth S,
          effPairing S (S.effectClass e) ξ =
            effPairing S (∑ j : Fin (n + 1), v j e • bDual j) ξ := by
        intro ξ
        have hξ_eq : ξ = ∑ j : Fin (n + 1), bv.repr ξ j • vSub j := by
          have := (bv.sum_repr ξ).symm
          simpa [bv] using this
        rw [hξ_eq]
        simp only [map_sum, map_smul, effPairing_effectClass, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp_rw [hbDual_pair]
        rw [Finset.sum_eq_single j]
        · simp [vSub]
        · intro i _ hij; simp [hij]
        · simp
      have h0 : ∀ f : Module.Dual ℝ S.effectQuot,
          f (S.effectClass e) = f (∑ j : Fin (n + 1), v j e • bDual j) := by
        intro f
        obtain ⟨ξ, rfl⟩ := (nullSpanOrthEquivDual S).surjective f
        exact heq_dual ξ
      exact (Module.evalEquiv ℝ S.effectQuot).injective (LinearMap.ext h0)
    have hbDual_cone : ∀ i : Fin (n + 1),
        ∃ r : S.EffectIdx → ℝ, (∀ e, 0 ≤ r e) ∧ bDual i = ∑ e : S.EffectIdx, r e • S.effectClass e := by
      intro i
      obtain ⟨x_i, hx_i⟩ := Submodule.Quotient.mk_surjective S.nullSpan (bDual i)
      have hdot_nn : ∀ ξ ∈ responseCone S, 0 ≤ effDot S x_i ξ := by
        intro ξ hξ
        by_cases h0 : ξ = 0
        · simp [h0, effDot]
        · have hpos := unitDot_pos_of_mem_responseCone S hξ h0
          have hmem := smul_mem_XiM_of_mem_responseCone S hξ h0
          rw [hv_hull, convexHull_range_eq_exists_affineCombination] at hmem
          rcases hmem with ⟨t, c, hc_nn, hc_sum, hct⟩
          have hξ_eq : ξ = ∑ j ∈ t, (effDot S (unitVec S) ξ * c j) • v j := by
            rw [Finset.affineCombination_eq_linear_combination _ _ _ hc_sum] at hct
            have := congr_arg (fun z => effDot S (unitVec S) ξ • z) hct
            rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, Finset.smul_sum] at this
            conv_lhs => rw [← this]
            exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
          have hξ_orth : ξ ∈ nullSpanOrth S := responseCone_subset_nullSpanOrth S hXi hξ
          have hsub : (⟨ξ, hξ_orth⟩ : nullSpanOrth S) =
              ∑ j ∈ t, (effDot S (unitVec S) ξ * c j) • vSub j := by
            ext e
            have := congr_fun hξ_eq e
            simpa [vSub, Finset.sum_apply] using this
          have hpair : effDot S x_i ξ = effPairing S (bDual i) ⟨ξ, hξ_orth⟩ := by
            rw [← hx_i, effPairing_mk]
          rw [hpair, hsub, map_sum]
          refine Finset.sum_nonneg fun j hj => ?_
          rw [map_smul, smul_eq_mul, hbDual_pair]
          split_ifs
          · exact mul_nonneg (mul_nonneg hpos.le (hc_nn j hj)) zero_le_one
          · simp
      obtain ⟨r, w, hr, hw, heq⟩ := (farkas_responseCone S x_i).1 hdot_nn
      refine ⟨r, hr, ?_⟩
      rw [← hx_i, heq]
      have hw0 : S.nullSpan.mkQ w = 0 :=
        (Submodule.Quotient.mk_eq_zero S.nullSpan).2 (Submodule.mem_sup_left hw)
      have hr_sum : r = ∑ e : S.EffectIdx, r e • Pi.single e (1 : ℝ) := by
        ext e'; simp [Finset.sum_apply, Pi.single_apply]
      change S.nullSpan.mkQ (r + w) = _
      rw [map_add, hw0, add_zero]
      conv_lhs => rw [hr_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => by
        rw [map_smul]; rfl
    have hex_active : ∀ i : Fin (n + 1),
        ∃ e : S.EffectIdx, e ∉ S.nullEffects ∧ 0 < v i e ∧
          S.effectClass e = v i e • bDual i := by
      intro i
      obtain ⟨r, hr_nn, hbi_eq⟩ := hbDual_cone i
      have hbi_expand : bDual i = ∑ j : Fin (n + 1), (∑ e : S.EffectIdx, r e * v j e) • bDual j := by
        calc bDual i
            = ∑ e : S.EffectIdx, r e • S.effectClass e := hbi_eq
          _ = ∑ e : S.EffectIdx, r e • ∑ j : Fin (n + 1), v j e • bDual j := by
              refine Finset.sum_congr rfl fun e _ => by rw [heff_expand e]
          _ = ∑ e : S.EffectIdx, ∑ j : Fin (n + 1), (r e * v j e) • bDual j := by
              refine Finset.sum_congr rfl fun e _ => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
          _ = ∑ j : Fin (n + 1), (∑ e : S.EffectIdx, r e * v j e) • bDual j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_smul]
      have hcoeff : ∀ j : Fin (n + 1), ∑ e : S.EffectIdx, r e * v j e = if j = i then 1 else 0 := by
        have hzero : ∑ j : Fin (n + 1),
            ((∑ e : S.EffectIdx, r e * v j e) - (if j = i then 1 else 0)) • bDual j = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          rw [← hbi_expand]
          have hsingle : ∑ j : Fin (n + 1), (if j = i then (1 : ℝ) else 0) • bDual j = bDual i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · simp
          rw [hsingle, sub_self]
        intro j
        have := Fintype.linearIndependent_iff.1 hbDual_li _ hzero j
        linarith
      have hsum_one : ∑ e : S.EffectIdx, r e * v i e = 1 := by simpa using hcoeff i
      have hex_pos : ∃ e : S.EffectIdx, 0 < r e * v i e := by
        by_contra hall
        push Not at hall
        have h0 : ∑ e : S.EffectIdx, r e * v i e = 0 :=
          Finset.sum_eq_zero fun e _ =>
            le_antisymm (hall e) (mul_nonneg (hr_nn e) ((hv_mem i).1 e))
        linarith
      rcases hex_pos with ⟨e₀, he₀_pos⟩
      have hr_pos : 0 < r e₀ := by
        by_contra hle; push Not at hle
        have : r e₀ * v i e₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ((hv_mem i).1 e₀)
        linarith
      have hv_pos : 0 < v i e₀ := by
        by_contra hle; push Not at hle
        have : r e₀ * v i e₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hr_nn e₀) hle
        linarith
      have he₀_not_null : e₀ ∉ S.nullEffects := by
        intro hnull
        have h0 := (mem_nullEffects_iff S hXi e₀).1 hnull (v i) (hv_mem i)
        linarith
      have hv_other_zero : ∀ j : Fin (n + 1), j ≠ i → v j e₀ = 0 := by
        intro j hji
        have hsum0 : ∑ e : S.EffectIdx, r e * v j e = 0 := by simpa [hji] using hcoeff j
        have hterm0 : r e₀ * v j e₀ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
            mul_nonneg (hr_nn e) ((hv_mem j).1 e)).1 hsum0 e₀ (Finset.mem_univ e₀)
        exact (mul_eq_zero.1 hterm0).resolve_left hr_pos.ne'
      refine ⟨e₀, he₀_not_null, hv_pos, ?_⟩
      rw [heff_expand e₀, Finset.sum_eq_single i]
      · intro j _ hji; simp [hv_other_zero j hji]
      · simp
    choose B_fin hB_not_null hB_pos hB_eq using hex_active
    let castFin : Fin k ≃ Fin (n + 1) := finCongr hnk.symm
    refine ⟨fun i => B_fin (castFin i), fun i => hB_not_null (castFin i), ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin (n + 1), (c (castFin.symm j) * v j (B_fin j)) • bDual j = 0 := by
        rw [← Equiv.sum_comp castFin (fun j => (c (castFin.symm j) * v j (B_fin j)) • bDual j)]
        simpa [hB_eq, mul_smul] using hc
      intro i
      have h0 := Fintype.linearIndependent_iff.1 hbDual_li _ hc' (castFin i)
      simp only [Equiv.symm_apply_apply] at h0
      exact (mul_eq_zero.1 h0).resolve_right (hB_pos (castFin i)).ne'
    · intro e
      refine ⟨fun i => v (castFin i) e / v (castFin i) (B_fin (castFin i)),
        fun i => div_nonneg ((hv_mem (castFin i)).1 e) (hB_pos (castFin i)).le, ?_⟩
      rw [heff_expand e]
      rw [← Equiv.sum_comp castFin (fun j => v j e • bDual j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB_eq (castFin i), smul_smul, div_mul_cancel₀ _ (hB_pos (castFin i)).ne']
  · rintro ⟨B, _, hB_li, hB_gen⟩
    have hk_pos : 0 < k := by
      have := finrank_vectorSpan_XiM S hXi
      omega
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    let bEff : Module.Basis (Fin k) ℝ S.effectQuot :=
      basisOfLinearIndependentOfCardEqFinrank hB_li (Fintype.card_fin k)
    let ξDual : Fin k → nullSpanOrth S := fun i => (nullSpanOrthEquivDual S).symm (bEff.dualBasis i)
    have hξDual_apply : ∀ i j : Fin k, (ξDual i).1 (B j) = if i = j then 1 else 0 := by
      intro i j
      have h1 : effPairing S (S.effectClass (B j)) (ξDual i) = (ξDual i).1 (B j) :=
        effPairing_effectClass S (B j) (ξDual i)
      have h2 : effPairing S (S.effectClass (B j)) (ξDual i) =
          (nullSpanOrthEquivDual S (ξDual i)) (S.effectClass (B j)) := rfl
      rw [← h1, h2]
      dsimp only [ξDual]
      rw [(nullSpanOrthEquivDual S).apply_symm_apply]
      have hbj : bEff j = S.effectClass (B j) :=
        coe_basisOfLinearIndependentOfCardEqFinrank hB_li (Fintype.card_fin k) ▸ rfl
      rw [← hbj, Module.Basis.dualBasis_apply_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hξDual_cone : ∀ i : Fin k, (ξDual i).1 ∈ responseCone S := by
      intro i
      refine ⟨fun e => ?_, ((mem_nullSpanOrth_iff S (ξDual i).1).1 (ξDual i).2).1⟩
      obtain ⟨c, hc_nn, he_eq⟩ := hB_gen e
      have hval : (ξDual i).1 e = effPairing S (S.effectClass e) (ξDual i) :=
        (effPairing_effectClass S e (ξDual i)).symm
      rw [hval, he_eq, map_sum]
      simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        effPairing_effectClass, hξDual_apply]
      rw [Finset.sum_eq_single i]
      · simp [hc_nn i]
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    have hξDual_ne : ∀ i : Fin k, (ξDual i).1 ≠ 0 := by
      intro i h0
      have h1 := hξDual_apply i i
      simp [h0] at h1
    let α : Fin k → ℝ := fun i => effDot S (unitVec S) (ξDual i).1
    have hα_pos : ∀ i : Fin k, 0 < α i := fun i =>
      unitDot_pos_of_mem_responseCone S (hξDual_cone i) (hξDual_ne i)
    let castFin : Fin (n + 1) ≃ Fin k := finCongr hn.symm
    let v : Fin (n + 1) → (S.EffectIdx → ℝ) := fun j => (α (castFin j))⁻¹ • (ξDual (castFin j)).1
    have hv_mem : ∀ j : Fin (n + 1), v j ∈ S.XiM := fun j =>
      smul_mem_XiM_of_mem_responseCone S (hξDual_cone (castFin j)) (hξDual_ne (castFin j))
    have hξDual_li : LinearIndependent ℝ ξDual :=
      (bEff.dualBasis.linearIndependent).map' (nullSpanOrthEquivDual S).symm.toLinearMap
        (nullSpanOrthEquivDual S).symm.ker
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin k, (c (castFin.symm i) * (α i)⁻¹) • ξDual i = 0 := by
        ext e
        have he := congr_fun hc e
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
          Pi.zero_apply]
        rw [← Equiv.sum_comp castFin (fun i => c (castFin.symm i) * (α i)⁻¹ * (ξDual i).1 e)]
        simpa [v, Finset.sum_apply, mul_assoc] using he
      intro j
      have h0 := Fintype.linearIndependent_iff.1 hξDual_li _ hc' (castFin j)
      simp only [Equiv.symm_apply_apply] at h0
      exact (mul_eq_zero.1 h0).resolve_right (inv_ne_zero (hα_pos (castFin j)).ne')
    have hv_aff : AffineIndependent ℝ v := affineIndependent_of_linearIndependent hv_li
    refine ⟨n, v, hv_aff, ?_⟩
    apply le_antisymm
    · intro ξ hξ
      have hξ_c := (mem_XiM_iff_mem_responseCone S ξ).1 hξ
      have hξ_orth : ξ ∈ nullSpanOrth S := responseCone_subset_nullSpanOrth S hXi hξ_c.1
      have hξDual_card : Fintype.card (Fin k) = Module.finrank ℝ (nullSpanOrth S) := by
        rw [Fintype.card_fin, finrank_nullSpanOrth]
      let bξ : Module.Basis (Fin k) ℝ (nullSpanOrth S) :=
        basisOfLinearIndependentOfCardEqFinrank hξDual_li hξDual_card
      have hrepr : (⟨ξ, hξ_orth⟩ : nullSpanOrth S) = ∑ i : Fin k, bξ.repr ⟨ξ, hξ_orth⟩ i • ξDual i := by
        have := (bξ.sum_repr ⟨ξ, hξ_orth⟩).symm
        simpa [bξ] using this
      have hcoeff : ∀ i : Fin k, bξ.repr ⟨ξ, hξ_orth⟩ i = ξ (B i) := by
        intro i
        have hval := congr_fun (congr_arg Subtype.val hrepr) (B i)
        rw [Submodule.coe_sum, Finset.sum_apply] at hval
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at hval
        rw [hval]
        simp_rw [hξDual_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      let w : Fin (n + 1) → ℝ := fun j => ξ (B (castFin j)) * α (castFin j)
      have hw_nn : ∀ j, 0 ≤ w j := fun j =>
        mul_nonneg (hξ.1 (B (castFin j))) (hα_pos (castFin j)).le
      have hξ_comb : ξ = ∑ j : Fin (n + 1), w j • v j := by
        have hval := congr_arg Subtype.val hrepr
        rw [Submodule.coe_sum] at hval
        simp only [Submodule.coe_smul_of_tower] at hval
        rw [hval, ← Equiv.sum_comp castFin (fun i => bξ.repr ⟨ξ, hξ_orth⟩ i • (ξDual i).1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoeff (castFin j)]
        dsimp only [w, v]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hα_pos (castFin j)).ne', mul_one]
      have hw_sum : ∑ j : Fin (n + 1), w j = 1 := by
        have h1 : effDot S (unitVec S) ξ = 1 := hξ_c.2
        rw [hξ_comb] at h1
        have hlin : effDot S (unitVec S) (∑ j : Fin (n + 1), w j • v j) =
            ∑ j : Fin (n + 1), w j * effDot S (unitVec S) (v j) := by
          simp only [effDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hlin] at h1
        simpa [fun j => ((mem_XiM_iff_mem_responseCone S (v j)).1 (hv_mem j)).2] using h1
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, w, fun j _ => hw_nn j, hw_sum, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      exact hξ_comb.symm
    · apply convexHull_min
      · rintro _ ⟨j, rfl⟩; exact hv_mem j
      · intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
        refine ⟨fun e => add_nonneg (mul_nonneg ha (hξ₁.1 e)) (mul_nonneg hb (hξ₂.1 e)),
          fun y => ?_, fun s => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hξ₁.2.1 y, hξ₂.2.1 y, mul_one]
          exact hab
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          have h1 : ∑ e, S.eqM s e * (a * ξ₁ e) = a * ∑ e, S.eqM s e * ξ₁ e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          have h2 : ∑ e, S.eqM s e * (b * ξ₂ e) = b * ∑ e, S.eqM s e * ξ₂ e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          rw [h1, h2, hξ₁.2.2 s, hξ₂.2.2 s, mul_zero, mul_zero, add_zero]

/-- For every measurement `y`, the sum of its effect classes in `V_eff` equals `S.unitEffect`. -/
lemma sum_effectClass_eq_unitEffect (S : ContextualityScenario) (y : Fin S.nM) :
    ∑ b : Fin (S.o y), S.effectClass ⟨y, b⟩ = S.unitEffect := by
  have hmem : (∑ b : Fin (S.o y), Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ)) -
      (∑ b : Fin (S.o ⟨0, S.hnM⟩), Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ)) ∈
      S.nullSpan :=
    Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨y, rfl⟩))
  have h0 : S.nullSpan.mkQ
      ((∑ b : Fin (S.o y), Pi.single (⟨y, b⟩ : S.EffectIdx) (1 : ℝ)) -
       (∑ b : Fin (S.o ⟨0, S.hnM⟩), Pi.single (⟨⟨0, S.hnM⟩, b⟩ : S.EffectIdx) (1 : ℝ))) = 0 :=
    (Submodule.Quotient.mk_eq_zero S.nullSpan).2 hmem
  rw [map_sub, map_sum, map_sum] at h0
  exact sub_eq_zero.1 h0

/-- **Theorem 2(3), parent-measurement post-processing form (`xiM_isSimplex_iff_parent_measurement`):**
Assuming `Ξ_M` is nonempty, `Ξ_M` is a geometric simplex if and only if there exist
`k = finrank ℝ S.effectQuot` active effects rescaled by strictly positive scalars `α i > 0`
to form a linearly independent `k`-outcome parent measurement summing to `S.unitEffect`, of which
every measurement `M_y` is a stochastic post-processing in `V_eff`.

Writeup: Theorem 2(3), parent-measurement post-processing equivalence (§1, §6). -/
theorem xiM_isSimplex_iff_parent_measurement (S : ContextualityScenario) (hXi : S.XiM.Nonempty) :
    IsGeometricSimplex S.XiM ↔
      ∃ (B : Fin (Module.finrank ℝ S.effectQuot) → S.EffectIdx)
        (α : Fin (Module.finrank ℝ S.effectQuot) → ℝ),
        (∀ i, B i ∉ S.nullEffects) ∧
        (∀ i, 0 < α i) ∧
        LinearIndependent ℝ (fun i => α i • S.effectClass (B i)) ∧
        (∑ i, α i • S.effectClass (B i) = S.unitEffect) ∧
        ∀ y : Fin S.nM, ∃ P : Fin (S.o y) → Fin (Module.finrank ℝ S.effectQuot) → ℝ,
          (∀ b i, 0 ≤ P b i) ∧
          (∀ i, ∑ b, P b i = 1) ∧
          ∀ b, S.effectClass ⟨y, b⟩ = ∑ i, P b i • (α i • S.effectClass (B i)) := by
  rw [xiM_isSimplex_iff S hXi]
  set k := Module.finrank ℝ S.effectQuot
  constructor
  · rintro ⟨B, hB_active, hB_li, hB_gen⟩
    have hk_pos : 0 < k := by
      have := finrank_vectorSpan_XiM S hXi
      omega
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    choose c hc_nn hc_eq using hB_gen
    let α : Fin k → ℝ := fun i => ∑ b : Fin (S.o ⟨0, S.hnM⟩), c ⟨⟨0, S.hnM⟩, b⟩ i
    have hα_sum : ∑ i : Fin k, α i • S.effectClass (B i) = S.unitEffect := by
      rw [ContextualityScenario.unitEffect]
      calc ∑ i : Fin k, α i • S.effectClass (B i)
          = ∑ i : Fin k, ∑ b : Fin (S.o ⟨0, S.hnM⟩), c ⟨⟨0, S.hnM⟩, b⟩ i • S.effectClass (B i) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
        _ = ∑ b : Fin (S.o ⟨0, S.hnM⟩), ∑ i : Fin k, c ⟨⟨0, S.hnM⟩, b⟩ i • S.effectClass (B i) :=
            Finset.sum_comm
        _ = ∑ b : Fin (S.o ⟨0, S.hnM⟩), S.effectClass ⟨⟨0, S.hnM⟩, b⟩ :=
            Finset.sum_congr rfl fun b _ => (hc_eq _).symm
    let bEff : Module.Basis (Fin k) ℝ S.effectQuot :=
      basisOfLinearIndependentOfCardEqFinrank hB_li (Fintype.card_fin k)
    let ξDual : Fin k → nullSpanOrth S := fun i => (nullSpanOrthEquivDual S).symm (bEff.dualBasis i)
    have hξDual_apply : ∀ i j : Fin k, (ξDual i).1 (B j) = if i = j then 1 else 0 := by
      intro i j
      have h1 : effPairing S (S.effectClass (B j)) (ξDual i) = (ξDual i).1 (B j) :=
        effPairing_effectClass S (B j) (ξDual i)
      have h2 : effPairing S (S.effectClass (B j)) (ξDual i) =
          (nullSpanOrthEquivDual S (ξDual i)) (S.effectClass (B j)) := rfl
      rw [← h1, h2]
      dsimp only [ξDual]
      rw [(nullSpanOrthEquivDual S).apply_symm_apply]
      have hbj : bEff j = S.effectClass (B j) :=
        coe_basisOfLinearIndependentOfCardEqFinrank hB_li (Fintype.card_fin k) ▸ rfl
      rw [← hbj, Module.Basis.dualBasis_apply_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hξDual_cone : ∀ i : Fin k, (ξDual i).1 ∈ responseCone S := by
      intro i
      refine ⟨fun e => ?_, ((mem_nullSpanOrth_iff S (ξDual i).1).1 (ξDual i).2).1⟩
      have hval : (ξDual i).1 e = effPairing S (S.effectClass e) (ξDual i) :=
        (effPairing_effectClass S e (ξDual i)).symm
      rw [hval, hc_eq e, map_sum]
      simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        effPairing_effectClass, hξDual_apply]
      rw [Finset.sum_eq_single i]
      · simp [hc_nn e i]
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    have hξDual_ne : ∀ i : Fin k, (ξDual i).1 ≠ 0 := by
      intro i h0; have := hξDual_apply i i; simp [h0] at this
    have hα_pos : ∀ i : Fin k, 0 < α i := by
      intro i
      have hdot_pos := unitDot_pos_of_mem_responseCone S (hξDual_cone i) (hξDual_ne i)
      have hpair : effPairing S S.unitEffect (ξDual i) = effDot S (unitVec S) (ξDual i).1 := by
        rw [ContextualityScenario.unitEffect, map_sum]
        simp only [LinearMap.sum_apply, effPairing_effectClass, unitVec, effDot_sum_outcomes]
      rw [← hpair, ← hα_sum, map_sum] at hdot_pos
      simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        effPairing_effectClass, hξDual_apply] at hdot_pos
      rw [Finset.sum_eq_single i] at hdot_pos
      · simpa using hdot_pos
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    have hg_li : LinearIndependent ℝ (fun i => α i • S.effectClass (B i)) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i
      have hd' : ∑ j : Fin k, (d j * α j) • S.effectClass (B j) = 0 := by
        simpa [mul_smul] using hd
      have h0 := Fintype.linearIndependent_iff.1 hB_li _ hd' i
      exact (mul_eq_zero.1 h0).resolve_right (hα_pos i).ne'
    refine ⟨B, α, hB_active, hα_pos, hg_li, hα_sum, fun y => ?_⟩
    refine ⟨fun b i => c ⟨y, b⟩ i / α i,
      fun b i => div_nonneg (hc_nn ⟨y, b⟩ i) (hα_pos i).le,
      fun i => ?_,
      fun b => ?_⟩
    · have hsum_eq : ∑ j : Fin k, (∑ b : Fin (S.o y), c ⟨y, b⟩ j / α j) •
          (α j • S.effectClass (B j)) =
          ∑ j : Fin k, α j • S.effectClass (B j) := by
        have h1 : ∑ j : Fin k, (∑ b : Fin (S.o y), c ⟨y, b⟩ j / α j) •
            (α j • S.effectClass (B j)) = ∑ b : Fin (S.o y), S.effectClass ⟨y, b⟩ := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hc_eq ⟨y, b⟩]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, div_mul_cancel₀ _ (hα_pos j).ne']
        rw [h1, sum_effectClass_eq_unitEffect, ← hα_sum]
      have hdiff : ∑ j : Fin k, ((∑ b : Fin (S.o y), c ⟨y, b⟩ j / α j) - 1) •
          (α j • S.effectClass (B j)) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, one_smul]
        exact sub_eq_zero.2 hsum_eq
      have h0 := Fintype.linearIndependent_iff.1 hg_li _ hdiff i
      linarith
    · rw [hc_eq ⟨y, b⟩]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hα_pos i).ne']
  · rintro ⟨B, α, hB_active, hα_pos, hg_li, _, hpost⟩
    refine ⟨B, hB_active, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro d hd i
      have hd' : ∑ j : Fin k, (d j / α j) • (α j • S.effectClass (B j)) = 0 := by
        have : ∀ j, (d j / α j) • (α j • S.effectClass (B j)) = d j • S.effectClass (B j) :=
          fun j => by rw [smul_smul, div_mul_cancel₀ _ (hα_pos j).ne']
        simp_rw [this]
        exact hd
      have h0 := Fintype.linearIndependent_iff.1 hg_li _ hd' i
      exact (div_eq_zero_iff.1 h0).resolve_right (hα_pos i).ne'
    · rintro ⟨y, b⟩
      rcases hpost y with ⟨P, hP_nn, _, hP_eq⟩
      refine ⟨fun i => P b i * α i, fun i => mul_nonneg (hP_nn b i) (hα_pos i).le, ?_⟩
      rw [hP_eq b]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]

end XiMSimplex

end Contextuality
