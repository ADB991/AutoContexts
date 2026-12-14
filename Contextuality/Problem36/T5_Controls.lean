module

public import Contextuality.Problem36.T4_DirectCriterion
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# T5: End-to-End Concrete Controls

Proves all five concrete control theorems from `DESIGN.md`, completely verified with self-contained
explicit witnesses:
1. `no_prep_equiv_noncontextual`: any scenario with `S.rP = 0` has `IsGeometricSimplex S.SigmaP`
   and `S.NoncontextualSet = S.OperationalSet`.
2. `at_most_three_preps_noncontextual`: any scenario with `S.nP ≤ 3` has
   `IsGeometricSimplex S.SigmaP` and `S.NoncontextualSet = S.OperationalSet`.
3. `empty_xiM_control`: concrete scenario `nP = 1, nM = 2, o = ![3, 2]` with
   `[0|0] ≃ [1|0] ≃ [2|0] ≃ (1/2)[0|1] + (1/2)[1|1]` has `S.XiM = ∅` and
   `S.NoncontextualSet = S.OperationalSet`.
4. `bipyramid_single_povm_qubit_contextual`: concrete 5-preparation 3D-bipyramid scenario
   `(1/2) P_0 + (1/2) P_1 ≃ (1/3) P_2 + (1/3) P_3 + (1/3) P_4` with a single 4-outcome
   measurement satisfying `[0|0] + [2|0] ≃ [1|0] + [3|0]`; explicit 2×2 real symmetric qubit
   matrices achieve exact violation `1/36 > 0` of a linear noncontextuality inequality bounded
   by `0` on `S.NoncontextualSet`.
5. `asymmetric_four_prep_qubit_contextual`: unequal-weight 4-preparation scenario
   `(1/3) P_0 + (2/3) P_1 ≃ (1/5) P_2 + (4/5) P_3` with two unconstrained binary measurements;
   explicit 2×2 real symmetric qubit matrices achieve exact violation `3/625 > 0` of a linear
   noncontextuality inequality bounded by `0` on `S.NoncontextualSet`.
-/

@[expose] public section

namespace Contextuality

open scoped BigOperators ComplexOrder Matrix

/-! ### General Noncontextuality Helpers -/

section GeneralHelpers

/-- Every noncontextual behaviour is operational (`NC(S) ⊆ C(S)`). -/
lemma noncontextualSet_subset_operationalSet (S : ContextualityScenario) :
    S.NoncontextualSet ⊆ S.OperationalSet := by
  rintro p ⟨Λ, μ, ξ, hμ_nn, hμ_sum, hμ_eq, hξ_nn, hξ_sum, hξ_eq, hp⟩
  refine ⟨fun x e => ?_, fun x y => ?_, fun r e => ?_, fun s x => ?_⟩
  · rw [hp x e]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hμ_nn x l) (hξ_nn l e)
  · simp_rw [hp]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hξ_sum, mul_one]
    exact hμ_sum x
  · simp_rw [hp]
    have : ∑ x : Fin S.nP, S.eqP r x * ∑ l : Fin Λ, μ x l * ξ l e =
        ∑ l : Fin Λ, (∑ x : Fin S.nP, S.eqP r x * μ x l) * ξ l e := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp [hμ_eq r]
  · simp_rw [hp]
    have : ∑ e : S.EffectIdx, S.eqM s e * ∑ l : Fin Λ, μ x l * ξ l e =
        ∑ l : Fin Λ, μ x l * ∑ e : S.EffectIdx, S.eqM s e * ξ l e := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by ring
    rw [this]
    simp [hξ_eq s]

/-- If `S.SigmaP` is a geometric simplex, then `S.NoncontextualSet = S.OperationalSet`. -/
lemma isGeometricSimplex_sigmaP_implies_nc_eq_operational (S : ContextualityScenario)
    (hS : IsGeometricSimplex S.SigmaP) :
    S.NoncontextualSet = S.OperationalSet := by
  apply Set.Subset.antisymm (noncontextualSet_subset_operationalSet S)
  intro p hp
  obtain ⟨B, hB_card, hB_conv⟩ := (sigmaP_isSimplex_iff S).1 hS
  choose w hw_nn hw_sum hw_mem using hB_conv
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  have hB_span : Submodule.span ℝ (Set.range (fun i : B => S.prepVec (i : Fin S.nP))) = ⊤ := by
    rw [← span_range_prepVec S]
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have h0 : S.prepSubspace.mkQ
          (Pi.single x (1 : ℝ) - ∑ i : B, w x i • Pi.single (i : Fin S.nP) (1 : ℝ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero S.prepSubspace).2 (hw_mem x)
      rw [map_sub, map_sum] at h0
      simp_rw [map_smul] at h0
      have hq : S.prepVec x = ∑ i : B, w x i • S.prepVec (i : Fin S.nP) := sub_eq_zero.1 h0
      rw [hq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hB_li : LinearIndependent ℝ (fun i : B => S.prepVec (i : Fin S.nP)) := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    rw [Set.finrank, hB_span, finrank_top, finrank_prepQuot, Fintype.card_coe, hB_card]
  have hp_orth : ∀ (eff : S.EffectIdx) (v : Fin S.nP → ℝ),
      v ∈ S.prepSubspace → ∑ x : Fin S.nP, v x * p x eff = 0 := by
    intro eff v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨r, rfl⟩
      exact hp.2.2.1 r eff
    | zero => simp
    | add u₁ u₂ _ _ h₁ h₂ =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      linarith
    | smul c u _ h =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [h, mul_zero]
  refine ⟨B.card, fun x l => w x (eB l), fun l eff => p (eB l : Fin S.nP) eff,
    fun x l => hw_nn x (eB l),
    fun x => (Equiv.sum_comp eB (w x)).trans (hw_sum x),
    fun r l => ?_,
    fun l eff => hp.1 _ eff,
    fun l y => hp.2.1 _ y,
    fun s l => hp.2.2.2 s _,
    fun x eff => ?_⟩
  · have heq_zero : ∑ x : Fin S.nP, S.eqP r x • S.prepVec x = 0 := by
      have hvec : ∑ x : Fin S.nP, S.eqP r x • Pi.single x (1 : ℝ) = S.eqP r := by
        ext x'; simp [Finset.sum_apply, Pi.single_apply]
      have hmk : S.prepSubspace.mkQ (∑ x : Fin S.nP, S.eqP r x • Pi.single x (1 : ℝ)) = 0 := by
        rw [hvec]
        exact (Submodule.Quotient.mk_eq_zero S.prepSubspace).2
          (Submodule.subset_span ⟨r, rfl⟩)
      rw [map_sum] at hmk
      simpa [map_smul, ContextualityScenario.prepVec] using hmk
    have hcomb : ∑ i : B, (∑ x : Fin S.nP, S.eqP r x * w x i) • S.prepVec (i : Fin S.nP) = 0 := by
      calc ∑ i : B, (∑ x : Fin S.nP, S.eqP r x * w x i) • S.prepVec (i : Fin S.nP)
          = ∑ x : Fin S.nP, S.eqP r x • ∑ i : B, w x i • S.prepVec (i : Fin S.nP) := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
            rw [Finset.sum_comm]
        _ = ∑ x : Fin S.nP, S.eqP r x • S.prepVec x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h0 : S.prepSubspace.mkQ
                (Pi.single x (1 : ℝ) - ∑ i : B, w x i • Pi.single (i : Fin S.nP) (1 : ℝ)) = 0 :=
              (Submodule.Quotient.mk_eq_zero S.prepSubspace).2 (hw_mem x)
            rw [map_sub, map_sum] at h0
            simp_rw [map_smul] at h0
            have hq : S.prepVec x = ∑ i : B, w x i • S.prepVec (i : Fin S.nP) := sub_eq_zero.1 h0
            rw [hq]
        _ = 0 := heq_zero
    exact Fintype.linearIndependent_iff.1 hB_li _ hcomb (eB l)
  · have h0 := hp_orth eff _ (hw_mem x)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    have h1 : ∑ y : Fin S.nP, (Pi.single x (1 : ℝ) : Fin S.nP → ℝ) y * p y eff = p x eff := by
      simp [Pi.single_apply]
    have h2 : ∑ y : Fin S.nP,
        (∑ i : B, w x i * (Pi.single (i : Fin S.nP) (1 : ℝ) : Fin S.nP → ℝ) y) * p y eff =
        ∑ i : B, w x i * p (i : Fin S.nP) eff := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.single_apply]
    rw [h1, h2] at h0
    rw [Equiv.sum_comp eB (fun i : B => w x i * p (i : Fin S.nP) eff)]
    linarith

/-- If `S.XiM = ∅`, then `S.NoncontextualSet = S.OperationalSet` (both are empty). -/
lemma xiM_empty_implies_nc_eq_operational (S : ContextualityScenario) (h : S.XiM = ∅) :
    S.NoncontextualSet = S.OperationalSet := by
  have hop : S.OperationalSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem : p ⟨0, S.hnP⟩ ∈ S.XiM := ⟨hp.1 _, hp.2.1 _, fun s => hp.2.2.2 s _⟩
    rw [h] at hmem
    exact hmem
  have hnc : S.NoncontextualSet = ∅ :=
    Set.eq_empty_of_subset (noncontextualSet_subset_operationalSet S) hop
  rw [hnc, hop]

end GeneralHelpers

/-! ### Control 1: No Preparation Equivalences (`rP = 0`) -/

/-- **Control 1 (`no_prep_equiv_noncontextual`):** Every scenario with no preparation equivalences
(`S.rP = 0`) has a simplex preparation polytope `Σ_P` and admits no contextuality
(`NC(S) = C(S)`). -/
theorem no_prep_equiv_noncontextual (S : ContextualityScenario) (hrP : S.rP = 0) :
    IsGeometricSimplex S.SigmaP ∧ S.NoncontextualSet = S.OperationalSet := by
  have hbot : S.prepSubspace = ⊥ := by
    rw [ContextualityScenario.prepSubspace, Submodule.span_eq_bot]
    rintro _ ⟨r, rfl⟩
    have := r.isLt
    omega
  have hfin : Module.finrank ℝ S.prepSubspace = 0 := by rw [hbot, finrank_bot]
  have hsimplex : IsGeometricSimplex S.SigmaP := by
    rw [sigmaP_isSimplex_iff]
    refine ⟨Finset.univ, by simp [hfin], fun x => ?_⟩
    refine ⟨fun i => if (i : Fin S.nP) = x then 1 else 0,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp only
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin S.nP))
          (fun y => if y = x then (1 : ℝ) else 0)]
      simp
    · dsimp only
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin S.nP))
          (fun y => (if y = x then (1 : ℝ) else 0) • (Pi.single y (1 : ℝ) : Fin S.nP → ℝ))]
      simp
  exact ⟨hsimplex, isGeometricSimplex_sigmaP_implies_nc_eq_operational S hsimplex⟩

/-! ### Control 2: At Most Three Preparations (`nP ≤ 3`) -/

/-- **Control 2 (`at_most_three_preps_noncontextual`):** Every scenario with at most 3 preparations
(`S.nP ≤ 3`) has a simplex preparation polytope `Σ_P` and admits no contextuality
(`NC(S) = C(S)`). -/
theorem at_most_three_preps_noncontextual (S : ContextualityScenario) (hnP : S.nP ≤ 3) :
    IsGeometricSimplex S.SigmaP ∧ S.NoncontextualSet = S.OperationalSet := by
  have hlt := finrank_prepSubspace_lt S
  have hsimplex : IsGeometricSimplex S.SigmaP := by
    rw [sigmaP_isSimplex_iff]
    by_cases hdim0 : Module.finrank ℝ S.prepSubspace = 0
    · refine ⟨Finset.univ, by simp [hdim0], fun x => ?_⟩
      refine ⟨fun i => if (i : Fin S.nP) = x then 1 else 0,
        fun i => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · dsimp only
        rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin S.nP))
            (fun y => if y = x then (1 : ℝ) else 0)]
        simp
      · dsimp only
        rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin S.nP))
            (fun y => (if y = x then (1 : ℝ) else 0) • (Pi.single y (1 : ℝ) : Fin S.nP → ℝ))]
        simp
    · by_cases hcodim1 : S.nP - Module.finrank ℝ S.prepSubspace = 1
      · let x0 : Fin S.nP := ⟨0, S.hnP⟩
        have hker : LinearMap.ker (prepSumFunctional S) = ⊥ := by
          have hfin := finrank_vectorSpan_sigmaP S
          have hv : vectorSpan ℝ S.SigmaP = LinearMap.ker (prepSumFunctional S) := by
            rw [ContextualityScenario.SigmaP, ← direction_affineSpan, affineSpan_convexHull,
              direction_affineSpan, vectorSpan_range_prepVec_eq_ker]
          rw [hv, hcodim1] at hfin
          exact Submodule.finrank_eq_zero.1 (by omega)
        refine ⟨{x0}, by simp [hcodim1], fun x => ?_⟩
        refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
        have hdiff : S.prepVec x - S.prepVec x0 = 0 := by
          have hmem : S.prepVec x - S.prepVec x0 ∈ LinearMap.ker (prepSumFunctional S) := by
            simp [LinearMap.mem_ker]
          rw [hker] at hmem
          exact hmem
        have hq : S.prepSubspace.mkQ (Pi.single x (1 : ℝ) - Pi.single x0 (1 : ℝ)) = 0 := by
          rw [map_sub]; exact hdiff
        have hmem := (Submodule.Quotient.mk_eq_zero S.prepSubspace).1 hq
        simpa using hmem
      · have hnP3 : S.nP = 3 := by omega
        have hdim1 : Module.finrank ℝ S.prepSubspace = 1 := by omega
        have hne_bot : S.prepSubspace ≠ ⊥ := fun h => hdim0 (by rw [h, finrank_bot])
        obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hd_sum : ∑ x : Fin S.nP, d x = 0 := sum_eq_zero_of_mem_prepSubspace S hd_mem
        have hex_k : ∃ d' : Fin S.nP → ℝ, d' ∈ S.prepSubspace ∧
            ∃ k : Fin S.nP, 0 < d' k ∧ ∀ i : Fin S.nP, i ≠ k → d' i ≤ 0 := by
          let posSet : Finset (Fin S.nP) := Finset.univ.filter (fun i => 0 < d i)
          let negSet : Finset (Fin S.nP) := Finset.univ.filter (fun i => d i < 0)
          have hpos_ne : posSet.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hle : ∀ i, d i ≤ 0 := fun i => by
              by_contra hgt; push Not at hgt
              have : i ∈ posSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
              rw [hempty] at this; exact Finset.notMem_empty i this
            have hzero : ∀ i, d i = 0 := fun i => by
              have hneg_sum : ∑ j : Fin S.nP, (-d j) = 0 := by
                simp [Finset.sum_neg_distrib, hd_sum]
              have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.2 (hle j)).1
                hneg_sum i (Finset.mem_univ i)
              linarith
            exact hd_ne (funext hzero)
          have hneg_ne : negSet.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hge : ∀ i, 0 ≤ d i := fun i => by
              by_contra hlt'; push Not at hlt'
              have : i ∈ negSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt'⟩
              rw [hempty] at this; exact Finset.notMem_empty i this
            have hzero : ∀ i, d i = 0 := fun i =>
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hge j).1 hd_sum i (Finset.mem_univ i)
            exact hd_ne (funext hzero)
          have hdisj : Disjoint posSet negSet :=
            Finset.disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1 h2
          have hsum_card : posSet.card + negSet.card ≤ 3 := by
            rw [← Finset.card_union_of_disjoint hdisj]
            calc (posSet ∪ negSet).card ≤ (Finset.univ : Finset (Fin S.nP)).card :=
                  Finset.card_le_univ _
              _ = 3 := by simp [hnP3]
          have hpos_ge : 1 ≤ posSet.card := Finset.card_pos.2 hpos_ne
          have hneg_ge : 1 ≤ negSet.card := Finset.card_pos.2 hneg_ne
          by_cases hpos1 : posSet.card = 1
          · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hpos1
            have hk_pos : 0 < d k := by
              have : k ∈ posSet := by rw [hk]; exact Finset.mem_singleton_self k
              exact (Finset.mem_filter.1 this).2
            refine ⟨d, hd_mem, k, hk_pos, fun i hik => ?_⟩
            by_contra hgt; push Not at hgt
            have : i ∈ posSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
            rw [hk, Finset.mem_singleton] at this
            exact hik this
          · have hneg1 : negSet.card = 1 := by omega
            obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hneg1
            have hk_neg : d k < 0 := by
              have : k ∈ negSet := by rw [hk]; exact Finset.mem_singleton_self k
              exact (Finset.mem_filter.1 this).2
            refine ⟨-d, S.prepSubspace.neg_mem hd_mem, k, neg_pos.2 hk_neg, fun i hik => ?_⟩
            simp only [Pi.neg_apply, neg_nonpos]
            by_contra hlt'; push Not at hlt'
            have : i ∈ negSet := Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt'⟩
            rw [hk, Finset.mem_singleton] at this
            exact hik this
        rcases hex_k with ⟨d', hd'_mem, k, hdk_pos, hdi_le⟩
        have hd'_sum : ∑ x : Fin S.nP, d' x = 0 := sum_eq_zero_of_mem_prepSubspace S hd'_mem
        let B : Finset (Fin S.nP) := Finset.univ.erase k
        have hB_card : B.card = S.nP - Module.finrank ℝ S.prepSubspace := by
          have hc : B.card = S.nP - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
          omega
        refine ⟨B, hB_card, fun x => ?_⟩
        by_cases hxk : x = k
        · subst hxk
          refine ⟨fun i => -d' (i : Fin S.nP) / d' x,
            fun i => div_nonneg (neg_nonneg.2 (hdi_le i.1 (Finset.ne_of_mem_erase i.2))) hdk_pos.le,
            ?_, ?_⟩
          · have hsum_B : ∑ i : B, (-d' (i : Fin S.nP) / d' x) = -(∑ i ∈ B, d' i) / d' x := by
              rw [Finset.sum_coe_sort B (fun y => -d' y / d' x), ← Finset.sum_div,
                Finset.sum_neg_distrib]
            have hB_eq : ∑ i ∈ B, d' i = -d' x := by
              have h := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ x)
              linarith
            rw [hsum_B, hB_eq, neg_neg, div_self hdk_pos.ne']
          · have hvec_eq : Pi.single x (1 : ℝ) -
                ∑ i : B, (-d' (i : Fin S.nP) / d' x) • Pi.single (i : Fin S.nP) (1 : ℝ) =
                (d' x)⁻¹ • d' := by
              ext y
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
                Pi.single_apply]
              rw [Finset.sum_coe_sort B (fun z => -d' z / d' x * if y = z then 1 else 0)]
              by_cases hyx : y = x
              · subst hyx
                have hzero : ∑ z ∈ B, (-d' z / d' y * if y = z then 1 else 0) = 0 :=
                  Finset.sum_eq_zero fun z hz => by
                    have hne : z ≠ y := Finset.ne_of_mem_erase hz
                    simp [Ne.symm hne]
                rw [hzero]; simp [inv_mul_cancel₀ hdk_pos.ne']
              · have hyB : y ∈ B := Finset.mem_erase.2 ⟨hyx, Finset.mem_univ y⟩
                simp only [hyx, ↓reduceIte]
                rw [Finset.sum_eq_single y]
                · simp [div_eq_inv_mul]
                · intro z _ hzy; simp [Ne.symm hzy]
                · intro hni; exact (hni hyB).elim
            rw [hvec_eq]
            exact S.prepSubspace.smul_mem _ hd'_mem
        · have hxB : x ∈ B := Finset.mem_erase.2 ⟨hxk, Finset.mem_univ x⟩
          refine ⟨fun i => if (i : Fin S.nP) = x then 1 else 0,
            fun i => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
          · dsimp only
            rw [Finset.sum_coe_sort B (fun y => if y = x then (1 : ℝ) else 0)]
            simp [hxB]
          · dsimp only
            rw [Finset.sum_coe_sort B
                (fun y => (if y = x then (1 : ℝ) else 0) • (Pi.single y (1 : ℝ) : Fin S.nP → ℝ))]
            have h1 : ∑ y ∈ B, (if y = x then (1 : ℝ) else 0) • (Pi.single y (1 : ℝ) : Fin S.nP → ℝ) =
                Pi.single x (1 : ℝ) := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hyx; simp [hyx]
              · intro hni; exact (hni hxB).elim
            rw [h1, sub_self]
            exact S.prepSubspace.zero_mem
  exact ⟨hsimplex, isGeometricSimplex_sigmaP_implies_nc_eq_operational S hsimplex⟩

/-! ### Control 3: Empty `Ξ_M` Control -/

section Control3

/-- Concrete scenario for Control 3: `nP = 1`, `nM = 2`, `o = ![3, 2]`, with
`[0|0] ≃ [1|0] ≃ [2|0] ≃ (1/2)[0|1] + (1/2)[1|1]`. -/
noncomputable def emptyXiMScenario : ContextualityScenario where
  nP := 1
  hnP := by norm_num
  nM := 2
  hnM := by norm_num
  o := fun y => match y with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2
  ho := fun y => by fin_cases y <;> norm_num
  rP := 0
  eqP := Fin.elim0
  heqP := fun r => r.elim0
  rM := 3
  eqM := fun s e =>
    match s with
    | ⟨0, _⟩ =>
      match e with
      | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1
      | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => -1
      | _ => 0
    | ⟨1, _⟩ =>
      match e with
      | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
      | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => -1
      | _ => 0
    | ⟨2, _⟩ =>
      match e with
      | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1
      | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => -(1 / 2 : ℝ)
      | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => -(1 / 2 : ℝ)
      | _ => 0

abbrev em00 : emptyXiMScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
abbrev em01 : emptyXiMScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
abbrev em02 : emptyXiMScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
abbrev em10 : emptyXiMScenario.EffectIdx := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
abbrev em11 : emptyXiMScenario.EffectIdx := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

/-- **Control 3 (`empty_xiM_control`):** In `emptyXiMScenario` (`nP = 1, nM = 2, o = ![3, 2]` with
`[0|0] ≃ [1|0] ≃ [2|0] ≃ (1/2)[0|1] + (1/2)[1|1]`), the measurement response polytope `Ξ_M` is
empty and `NC(S) = C(S)`. -/
theorem empty_xiM_control :
    emptyXiMScenario.XiM = ∅ ∧
    emptyXiMScenario.NoncontextualSet = emptyXiMScenario.OperationalSet := by
  have hempty : emptyXiMScenario.XiM = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro ξ hξ
    have hnorm0 : ξ em00 + ξ em01 + ξ em02 = 1 := by
      have h := hξ.2.1 ⟨0, by decide⟩
      change ∑ b : Fin 3, ξ ⟨⟨0, by decide⟩, b⟩ = 1 at h
      rw [Fin.sum_univ_three] at h
      exact h
    have hnorm1 : ξ em10 + ξ em11 = 1 := by
      have h := hξ.2.1 ⟨1, by decide⟩
      change ∑ b : Fin 2, ξ ⟨⟨1, by decide⟩, b⟩ = 1 at h
      rw [Fin.sum_univ_two] at h
      exact h
    have hsum_eff : ∀ f : emptyXiMScenario.EffectIdx → ℝ,
        ∑ e : emptyXiMScenario.EffectIdx, f e = f em00 + f em01 + f em02 + (f em10 + f em11) := by
      intro f
      rw [Fintype.sum_sigma]
      change ∑ y : Fin 2, ∑ b : Fin (emptyXiMScenario.o y), f ⟨y, b⟩ = _
      rw [Fin.sum_univ_two]
      change (∑ b : Fin 3, f ⟨⟨0, by decide⟩, b⟩) + (∑ b : Fin 2, f ⟨⟨1, by decide⟩, b⟩) = _
      rw [Fin.sum_univ_three, Fin.sum_univ_two]
      rfl
    have heq0 : ξ em00 - ξ em01 = 0 := by
      have h := hξ.2.2 ⟨0, by decide⟩
      rw [hsum_eff] at h
      change (1 : ℝ) * ξ em00 + (-1) * ξ em01 + 0 * ξ em02 + (0 * ξ em10 + 0 * ξ em11) = 0 at h
      linarith
    have heq1 : ξ em01 - ξ em02 = 0 := by
      have h := hξ.2.2 ⟨1, by decide⟩
      rw [hsum_eff] at h
      change (0 : ℝ) * ξ em00 + 1 * ξ em01 + (-1) * ξ em02 + (0 * ξ em10 + 0 * ξ em11) = 0 at h
      linarith
    have heq2 : ξ em00 - (1 / 2) * ξ em10 - (1 / 2) * ξ em11 = 0 := by
      have h := hξ.2.2 ⟨2, by decide⟩
      rw [hsum_eff] at h
      change (1 : ℝ) * ξ em00 + 0 * ξ em01 + 0 * ξ em02 +
        (-(1 / 2) * ξ em10 + -(1 / 2) * ξ em11) = 0 at h
      linarith
    linarith
  exact ⟨hempty, xiM_empty_implies_nc_eq_operational emptyXiMScenario hempty⟩

end Control3

/-! ### Reusable Real-Qubit (2×2 Real Symmetric Matrix) Helpers -/

section RebitHelpers

/-- Real symmetric 2×2 matrix `[[a, b], [b, c]]` viewed over `ℂ`. -/
def symTwoMat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (c : ℂ)]]

lemma symTwoMat_posSemidef (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b ^ 2 ≤ a * c) :
    (symTwoMat a b c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symTwoMat, Matrix.conjTranspose]
  · rw [Complex.nonneg_iff]
    have hquad : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
      intro u v
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : b = 0 := by nlinarith [sq_nonneg b]
        subst hb0
        nlinarith [sq_nonneg v]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hmul : 0 ≤ a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
          have hid : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) =
              (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
          rw [hid]
          nlinarith [sq_nonneg (a * u + b * v), sq_nonneg v]
        nlinarith
    have hre : (star x ⬝ᵥ (Matrix.mulVec (symTwoMat a b c) x)).re =
        (a * (x 0).re ^ 2 + 2 * b * (x 0).re * (x 1).re + c * (x 1).re ^ 2) +
        (a * (x 0).im ^ 2 + 2 * b * (x 0).im * (x 1).im + c * (x 1).im ^ 2) := by
      simp [symTwoMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have him : (star x ⬝ᵥ (Matrix.mulVec (symTwoMat a b c) x)).im = 0 := by
      simp [symTwoMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    exact ⟨by rw [hre]; linarith [hquad (x 0).re (x 1).re, hquad (x 0).im (x 1).im], him.symm⟩

/-- Single-qubit real density matrix `ρ(u, w) = (1/2)(I + u σ_x + w σ_z)`. -/
noncomputable def rebitRho (u w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  symTwoMat ((1 + w) / 2) (u / 2) ((1 - w) / 2)

/-- Single-qubit real POVM effect `E(c, a, b) = c I + a σ_x + b σ_z`. -/
def rebitEff (c a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  symTwoMat (c + b) a (c - b)

lemma rebitRho_posSemidef (u w : ℝ) (h : u ^ 2 + w ^ 2 ≤ 1) :
    (rebitRho u w).PosSemidef := by
  have hw_le : w ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg (w - 1)]
  have hw_ge : -1 ≤ w := by nlinarith [sq_nonneg u, sq_nonneg (w + 1)]
  exact symTwoMat_posSemidef _ _ _ (by linarith) (by linarith) (by nlinarith)

lemma rebitRho_trace (u w : ℝ) : (rebitRho u w).trace = 1 := by
  simp only [rebitRho, symTwoMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_cast
  ring

lemma rebitEff_posSemidef (c a b : ℝ) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    (rebitEff c a b).PosSemidef := by
  have hb_le : b ≤ c := by nlinarith [sq_nonneg a, sq_nonneg (b - c)]
  have hb_ge : -c ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + c)]
  exact symTwoMat_posSemidef _ _ _ (by linarith) (by linarith) (by nlinarith)

lemma trace_rebitRho_mul_rebitEff (u w c a b : ℝ) :
    (rebitRho u w * rebitEff c a b).trace = ((c + a * u + b * w : ℝ) : ℂ) := by
  simp only [rebitRho, rebitEff, symTwoMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_cast
  ring

end RebitHelpers

/-! ### Control 4: 3D Bipyramid + Single 4-Outcome POVM (`τ = 1/36, η₂ = 1/6`) -/

section Control4

/-- Concrete scenario for Control 4: 5 preparations with 3D-bipyramid equivalence
`(1/2) P_0 + (1/2) P_1 ≃ (1/3) P_2 + (1/3) P_3 + (1/3) P_4` and one single 4-outcome measurement
with effect equivalence `[0|0] + [2|0] ≃ [1|0] + [3|0]`. -/
noncomputable def bipyramidScenario : ContextualityScenario where
  nP := 5
  hnP := by norm_num
  nM := 1
  hnM := by norm_num
  o := fun _ => 4
  ho := fun _ => by norm_num
  rP := 1
  eqP := fun _ => ![1 / 2, 1 / 2, -(1 / 3), -(1 / 3), -(1 / 3)]
  heqP := fun _ => by simp [Fin.sum_univ_five]; norm_num
  rM := 1
  eqM := fun _ e =>
    match e with
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => -1
    | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => 1
    | ⟨⟨0, _⟩, ⟨3, _⟩⟩ => -1

abbrev bpP0 : Fin bipyramidScenario.nP := ⟨0, by decide⟩
abbrev bpP1 : Fin bipyramidScenario.nP := ⟨1, by decide⟩
abbrev bpP2 : Fin bipyramidScenario.nP := ⟨2, by decide⟩
abbrev bpP3 : Fin bipyramidScenario.nP := ⟨3, by decide⟩
abbrev bpP4 : Fin bipyramidScenario.nP := ⟨4, by decide⟩

abbrev bpE0 : bipyramidScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
abbrev bpE1 : bipyramidScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
abbrev bpE2 : bipyramidScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
abbrev bpE3 : bipyramidScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩

/-- Explicit 2×2 real symmetric qubit density operators for Control 4 (`scripts/verify_controls.py`). -/
noncomputable def bipyramidRho (x : Fin bipyramidScenario.nP) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x with
  | ⟨0, _⟩ => rebitRho 1 0
  | ⟨1, _⟩ => rebitRho (-1) 0
  | ⟨2, _⟩ => rebitRho 0 1
  | ⟨3, _⟩ => rebitRho 0 (-(1 / 2))
  | ⟨4, _⟩ => rebitRho 0 (-(1 / 2))

/-- Explicit 2×2 real symmetric 4-outcome POVM for Control 4 (`τ = 1/36`, `η₂ = 1/6`). -/
noncomputable def bipyramidEff (e : bipyramidScenario.EffectIdx) : Matrix (Fin 2) (Fin 2) ℂ :=
  match e with
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => rebitEff (1 / 4) (35 / 144) (1 / 24)
  | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => rebitEff (1 / 4) (35 / 144) (-(1 / 24))
  | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => rebitEff (1 / 4) (-(35 / 144)) (-(1 / 24))
  | ⟨⟨0, _⟩, ⟨3, _⟩⟩ => rebitEff (1 / 4) (-(35 / 144)) (1 / 24)

/-- Explicit single-qubit behaviour `p(b | x, 0) = Tr(ρ_x E_b)` for Control 4. -/
noncomputable def bipyramidBehavior : bipyramidScenario.Behavior := fun x e =>
  let (u, w) : ℝ × ℝ :=
    match x with
    | ⟨0, _⟩ => (1, 0)
    | ⟨1, _⟩ => (-1, 0)
    | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (0, -(1 / 2))
    | ⟨4, _⟩ => (0, -(1 / 2))
  let (c, a, b) : ℝ × ℝ × ℝ :=
    match e with
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => (1 / 4, 35 / 144, 1 / 24)
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => (1 / 4, 35 / 144, -(1 / 24))
    | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => (1 / 4, -(35 / 144), -(1 / 24))
    | ⟨⟨0, _⟩, ⟨3, _⟩⟩ => (1 / 4, -(35 / 144), 1 / 24)
  c + a * u + b * w

/-- The linear noncontextuality functional for Control 4 (`≤ 0` on `NC`, equals `1/36` on
`bipyramidBehavior`). -/
noncomputable def bipyramidFunctional (p : bipyramidScenario.Behavior) : ℝ :=
  (1 / 3) * (p bpP2 bpE0 - p bpP2 bpE1 - p bpP2 bpE2 + p bpP2 bpE3) -
  (p bpP1 bpE0 + p bpP1 bpE1) -
  (p bpP0 bpE2 + p bpP0 bpE3)

/-- Every noncontextual behaviour of `bipyramidScenario` obeys `bipyramidFunctional p ≤ 0`. -/
theorem bipyramid_nc_bound (p : bipyramidScenario.Behavior)
    (hp : p ∈ bipyramidScenario.NoncontextualSet) :
    bipyramidFunctional p ≤ 0 := by
  rcases hp with ⟨Λ, μ, ξ, hμ_nn, _, hμ_eq, hξ_nn, _, hξ_eq, hp_eq⟩
  simp only [bipyramidFunctional, hp_eq]
  have hsum : (1 / 3 : ℝ) *
      ((∑ l, μ bpP2 l * ξ l bpE0) - (∑ l, μ bpP2 l * ξ l bpE1) -
       (∑ l, μ bpP2 l * ξ l bpE2) + (∑ l, μ bpP2 l * ξ l bpE3)) -
      ((∑ l, μ bpP1 l * ξ l bpE0) + (∑ l, μ bpP1 l * ξ l bpE1)) -
      ((∑ l, μ bpP0 l * ξ l bpE2) + (∑ l, μ bpP0 l * ξ l bpE3)) =
      ∑ l : Fin Λ,
        ((1 / 3) * μ bpP2 l * (ξ l bpE0 - ξ l bpE1 - ξ l bpE2 + ξ l bpE3) -
         μ bpP1 l * (ξ l bpE0 + ξ l bpE1) -
         μ bpP0 l * (ξ l bpE2 + ξ l bpE3)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  refine Finset.sum_nonpos fun l _ => ?_
  have heqP_l : (1 / 2 : ℝ) * μ bpP0 l + (1 / 2) * μ bpP1 l -
      (1 / 3) * μ bpP2 l - (1 / 3) * μ bpP3 l - (1 / 3) * μ bpP4 l = 0 := by
    have h := hμ_eq ⟨0, by decide⟩ l
    change ∑ x : Fin 5, bipyramidScenario.eqP ⟨0, by decide⟩ x * μ x l = 0 at h
    rw [Fin.sum_univ_five] at h
    simp [bipyramidScenario] at h
    change (2⁻¹ : ℝ) * μ bpP0 l + 2⁻¹ * μ bpP1 l + -(3⁻¹ * μ bpP2 l) +
      -(3⁻¹ * μ bpP3 l) + -(3⁻¹ * μ bpP4 l) = 0 at h
    linarith
  have hμ2_le : (1 / 3 : ℝ) * μ bpP2 l ≤ (1 / 2) * μ bpP0 l + (1 / 2) * μ bpP1 l := by
    linarith [hμ_nn bpP3 l, hμ_nn bpP4 l]
  have heqM_l : ξ l bpE0 - ξ l bpE1 + ξ l bpE2 - ξ l bpE3 = 0 := by
    have h := hξ_eq ⟨0, by decide⟩ l
    rw [Fintype.sum_sigma] at h
    change ∑ y : Fin 1, ∑ b : Fin (bipyramidScenario.o y),
      bipyramidScenario.eqM ⟨0, by decide⟩ ⟨y, b⟩ * ξ l ⟨y, b⟩ = 0 at h
    rw [Fin.sum_univ_one] at h
    change ∑ b : Fin 4, bipyramidScenario.eqM ⟨0, by decide⟩ ⟨⟨0, by decide⟩, b⟩ *
      ξ l ⟨⟨0, by decide⟩, b⟩ = 0 at h
    rw [Fin.sum_univ_four] at h
    simp [bipyramidScenario] at h
    change ξ l bpE0 + -(ξ l bpE1) + ξ l bpE2 + -(ξ l bpE3) = 0 at h
    linarith
  set z := ξ l bpE0 - ξ l bpE1 - ξ l bpE2 + ξ l bpE3
  have hz_le1 : z ≤ 2 * (ξ l bpE0 + ξ l bpE1) := by linarith [hξ_nn l bpE1]
  have hz_le2 : z ≤ 2 * (ξ l bpE2 + ξ l bpE3) := by linarith [hξ_nn l bpE2]
  by_cases hz : 0 ≤ z
  · have h1 : (1 / 3) * μ bpP2 l * z ≤ ((1 / 2) * μ bpP0 l + (1 / 2) * μ bpP1 l) * z :=
      mul_le_mul_of_nonneg_right hμ2_le hz
    have h2 : (1 / 2) * μ bpP0 l * z ≤ μ bpP0 l * (ξ l bpE2 + ξ l bpE3) := by
      nlinarith [hμ_nn bpP0 l]
    have h3 : (1 / 2) * μ bpP1 l * z ≤ μ bpP1 l * (ξ l bpE0 + ξ l bpE1) := by
      nlinarith [hμ_nn bpP1 l]
    linarith
  · push Not at hz
    have h1 : (1 / 3) * μ bpP2 l * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hμ_nn bpP2 l)) hz.le
    have h2 : 0 ≤ μ bpP1 l * (ξ l bpE0 + ξ l bpE1) :=
      mul_nonneg (hμ_nn bpP1 l) (add_nonneg (hξ_nn l bpE0) (hξ_nn l bpE1))
    have h3 : 0 ≤ μ bpP0 l * (ξ l bpE2 + ξ l bpE3) :=
      mul_nonneg (hμ_nn bpP0 l) (add_nonneg (hξ_nn l bpE2) (hξ_nn l bpE3))
    linarith

/-- `bipyramidBehavior` achieves exact violation `1/36` of `bipyramidFunctional`. -/
theorem bipyramid_qubit_val : bipyramidFunctional bipyramidBehavior = 1 / 36 := by
  simp [bipyramidFunctional, bipyramidBehavior]
  norm_num

/-- `bipyramidBehavior` belongs to the single-qubit quantum set `bipyramidScenario.QubitSet`. -/
theorem bipyramid_behavior_mem_qubitSet : bipyramidBehavior ∈ bipyramidScenario.QubitSet := by
  refine ⟨by norm_num, bipyramidRho, bipyramidEff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> exact rebitRho_posSemidef _ _ (by norm_num)
  · intro x
    fin_cases x <;> exact rebitRho_trace _ _
  · intro r
    fin_cases r
    change ∑ x : Fin 5, (bipyramidScenario.eqP ⟨0, by decide⟩ x : ℂ) • bipyramidRho x = 0
    rw [Fin.sum_univ_five]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bipyramidScenario, bipyramidRho, rebitRho, symTwoMat] <;>
      norm_cast <;> norm_num
  · rintro ⟨y, b⟩
    fin_cases y
    fin_cases b <;> exact rebitEff_posSemidef _ _ _ (by norm_num) (by norm_num)
  · intro y
    fin_cases y
    change ∑ b : Fin 4, bipyramidEff ⟨⟨0, by decide⟩, b⟩ = 1
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bipyramidEff, rebitEff, symTwoMat] <;>
      norm_cast <;> norm_num
  · intro s
    fin_cases s
    rw [Fintype.sum_sigma]
    change ∑ y : Fin 1, ∑ b : Fin (bipyramidScenario.o y),
      (bipyramidScenario.eqM ⟨0, by decide⟩ ⟨y, b⟩ : ℂ) • bipyramidEff ⟨y, b⟩ = 0
    rw [Fin.sum_univ_one]
    change ∑ b : Fin 4, (bipyramidScenario.eqM ⟨0, by decide⟩ ⟨⟨0, by decide⟩, b⟩ : ℂ) •
      bipyramidEff ⟨⟨0, by decide⟩, b⟩ = 0
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bipyramidScenario, bipyramidEff, rebitEff, symTwoMat] <;>
      norm_cast <;> norm_num
  · intro x e
    rcases e with ⟨y, b⟩
    fin_cases y
    fin_cases x <;> fin_cases b <;>
      simp only [bipyramidBehavior, bipyramidRho, bipyramidEff, trace_rebitRho_mul_rebitEff]

/-- **Control 4 (`bipyramid_single_povm_qubit_contextual`):** The 5-preparation 3D-bipyramid
scenario with a single 4-outcome measurement satisfying `[0|0] + [2|0] ≃ [1|0] + [3|0]` admits
an explicit single-qubit quantum behaviour outside `NoncontextualSet`.

Writeup: §7, control 1 (3D bipyramid to single 4-outcome POVM, 1/36 violation). -/
theorem bipyramid_single_povm_qubit_contextual :
    ∃ p ∈ bipyramidScenario.QubitSet, p ∉ bipyramidScenario.NoncontextualSet := by
  refine ⟨bipyramidBehavior, bipyramid_behavior_mem_qubitSet, fun hnc => ?_⟩
  have hle := bipyramid_nc_bound bipyramidBehavior hnc
  rw [bipyramid_qubit_val] at hle
  norm_num at hle

end Control4

/-! ### Control 5: Asymmetric 4-Preparation Scenario with Two Binary Measurements -/

section Control5

/-- Concrete scenario for Control 5: 4 preparations with unequal weights
`(1/3) P_0 + (2/3) P_1 ≃ (1/5) P_2 + (4/5) P_3` and two binary measurements (`rM = 0`). -/
noncomputable def asymmetricFourPrepScenario : ContextualityScenario where
  nP := 4
  hnP := by norm_num
  nM := 2
  hnM := by norm_num
  o := fun _ => 2
  ho := fun _ => by norm_num
  rP := 1
  eqP := fun _ => ![1 / 3, 2 / 3, -(1 / 5), -(4 / 5)]
  heqP := fun _ => by simp [Fin.sum_univ_four]; norm_num
  rM := 0
  eqM := Fin.elim0

abbrev afP0 : Fin asymmetricFourPrepScenario.nP := ⟨0, by decide⟩
abbrev afP1 : Fin asymmetricFourPrepScenario.nP := ⟨1, by decide⟩
abbrev afP2 : Fin asymmetricFourPrepScenario.nP := ⟨2, by decide⟩
abbrev afP3 : Fin asymmetricFourPrepScenario.nP := ⟨3, by decide⟩

abbrev afE00 : asymmetricFourPrepScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
abbrev afE01 : asymmetricFourPrepScenario.EffectIdx := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
abbrev afE10 : asymmetricFourPrepScenario.EffectIdx := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
abbrev afE11 : asymmetricFourPrepScenario.EffectIdx := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

/-- Explicit 2×2 real symmetric qubit density operators for Control 5:
Bloch vectors `(1, 0), (-1, 0), (-1/3, 4/5), (-1/3, -1/5)`. -/
noncomputable def asymmetricFourPrepRho (x : Fin asymmetricFourPrepScenario.nP) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match x with
  | ⟨0, _⟩ => rebitRho 1 0
  | ⟨1, _⟩ => rebitRho (-1) 0
  | ⟨2, _⟩ => rebitRho (-(1 / 3)) (4 / 5)
  | ⟨3, _⟩ => rebitRho (-(1 / 3)) (-(1 / 5))

/-- Explicit 2×2 real symmetric projective binary POVMs for Control 5 along `(24/25, ±7/25)`. -/
noncomputable def asymmetricFourPrepEff (e : asymmetricFourPrepScenario.EffectIdx) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match e with
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => rebitEff (1 / 2) (12 / 25) (7 / 50)
  | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => rebitEff (1 / 2) (-(12 / 25)) (-(7 / 50))
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => rebitEff (1 / 2) (12 / 25) (-(7 / 50))
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => rebitEff (1 / 2) (-(12 / 25)) (7 / 50)

/-- Explicit single-qubit behaviour `p(b | x, y) = Tr(ρ_x E_{b|y})` for Control 5. -/
noncomputable def asymmetricFourPrepBehavior : asymmetricFourPrepScenario.Behavior := fun x e =>
  let (u, w) : ℝ × ℝ :=
    match x with
    | ⟨0, _⟩ => (1, 0)
    | ⟨1, _⟩ => (-1, 0)
    | ⟨2, _⟩ => (-(1 / 3), 4 / 5)
    | ⟨3, _⟩ => (-(1 / 3), -(1 / 5))
  let (c, a, b) : ℝ × ℝ × ℝ :=
    match e with
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => (1 / 2, 12 / 25, 7 / 50)
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => (1 / 2, -(12 / 25), -(7 / 50))
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => (1 / 2, 12 / 25, -(7 / 50))
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => (1 / 2, -(12 / 25), 7 / 50)
  c + a * u + b * w

/-- The linear noncontextuality functional for Control 5 (`≤ 0` on `NC`, equals `3/625` on
`asymmetricFourPrepBehavior`). -/
noncomputable def asymmetricFourPrepFunctional (p : asymmetricFourPrepScenario.Behavior) : ℝ :=
  (1 / 5) * (p afP2 afE00 - p afP2 afE10) -
  (1 / 3) * (p afP0 afE01 + p afP0 afE11) -
  (2 / 3) * (p afP1 afE00 + p afP1 afE10)

/-- Every noncontextual behaviour of `asymmetricFourPrepScenario` obeys
`asymmetricFourPrepFunctional p ≤ 0`. -/
theorem asymmetric_four_prep_nc_bound (p : asymmetricFourPrepScenario.Behavior)
    (hp : p ∈ asymmetricFourPrepScenario.NoncontextualSet) :
    asymmetricFourPrepFunctional p ≤ 0 := by
  rcases hp with ⟨Λ, μ, ξ, hμ_nn, _, hμ_eq, hξ_nn, hξ_sum, _, hp_eq⟩
  simp only [asymmetricFourPrepFunctional, hp_eq]
  have hsum : (1 / 5 : ℝ) *
      ((∑ l, μ afP2 l * ξ l afE00) - (∑ l, μ afP2 l * ξ l afE10)) -
      (1 / 3) * ((∑ l, μ afP0 l * ξ l afE01) + (∑ l, μ afP0 l * ξ l afE11)) -
      (2 / 3) * ((∑ l, μ afP1 l * ξ l afE00) + (∑ l, μ afP1 l * ξ l afE10)) =
      ∑ l : Fin Λ,
        ((1 / 5) * μ afP2 l * (ξ l afE00 - ξ l afE10) -
         (1 / 3) * μ afP0 l * (ξ l afE01 + ξ l afE11) -
         (2 / 3) * μ afP1 l * (ξ l afE00 + ξ l afE10)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  refine Finset.sum_nonpos fun l _ => ?_
  have heqP_l : (1 / 3 : ℝ) * μ afP0 l + (2 / 3) * μ afP1 l -
      (1 / 5) * μ afP2 l - (4 / 5) * μ afP3 l = 0 := by
    have h := hμ_eq ⟨0, by decide⟩ l
    change ∑ x : Fin 4, asymmetricFourPrepScenario.eqP ⟨0, by decide⟩ x * μ x l = 0 at h
    rw [Fin.sum_univ_four] at h
    simp [asymmetricFourPrepScenario] at h
    change (3⁻¹ : ℝ) * μ afP0 l + 2 / 3 * μ afP1 l + -(5⁻¹ * μ afP2 l) +
      -(4 / 5 * μ afP3 l) = 0 at h
    linarith
  have hμ2_le : (1 / 5 : ℝ) * μ afP2 l ≤ (1 / 3) * μ afP0 l + (2 / 3) * μ afP1 l := by
    linarith [hμ_nn afP3 l]
  have hnorm0 : ξ l afE00 + ξ l afE01 = 1 := by
    have h := hξ_sum l ⟨0, by decide⟩
    change ∑ b : Fin 2, ξ l ⟨⟨0, by decide⟩, b⟩ = 1 at h
    rw [Fin.sum_univ_two] at h
    exact h
  have hnorm1 : ξ l afE10 + ξ l afE11 = 1 := by
    have h := hξ_sum l ⟨1, by decide⟩
    change ∑ b : Fin 2, ξ l ⟨⟨1, by decide⟩, b⟩ = 1 at h
    rw [Fin.sum_univ_two] at h
    exact h
  set z := ξ l afE00 - ξ l afE10
  have hz_le0 : z ≤ ξ l afE01 + ξ l afE11 := by linarith [hξ_nn l afE01]
  have hz_le1 : z ≤ ξ l afE00 + ξ l afE10 := by linarith [hξ_nn l afE10]
  by_cases hz : 0 ≤ z
  · have h1 : (1 / 5) * μ afP2 l * z ≤ ((1 / 3) * μ afP0 l + (2 / 3) * μ afP1 l) * z :=
      mul_le_mul_of_nonneg_right hμ2_le hz
    have h2 : (1 / 3) * μ afP0 l * z ≤ (1 / 3) * μ afP0 l * (ξ l afE01 + ξ l afE11) := by
      nlinarith [hμ_nn afP0 l]
    have h3 : (2 / 3) * μ afP1 l * z ≤ (2 / 3) * μ afP1 l * (ξ l afE00 + ξ l afE10) := by
      nlinarith [hμ_nn afP1 l]
    linarith
  · push Not at hz
    have h1 : (1 / 5) * μ afP2 l * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hμ_nn afP2 l)) hz.le
    have h2 : 0 ≤ (1 / 3) * μ afP0 l * (ξ l afE01 + ξ l afE11) :=
      mul_nonneg (mul_nonneg (by norm_num) (hμ_nn afP0 l)) (add_nonneg (hξ_nn l afE01) (hξ_nn l afE11))
    have h3 : 0 ≤ (2 / 3) * μ afP1 l * (ξ l afE00 + ξ l afE10) :=
      mul_nonneg (mul_nonneg (by norm_num) (hμ_nn afP1 l)) (add_nonneg (hξ_nn l afE00) (hξ_nn l afE10))
    linarith

/-- `asymmetricFourPrepBehavior` achieves exact violation `3/625` of
`asymmetricFourPrepFunctional`. -/
theorem asymmetric_four_prep_qubit_val :
    asymmetricFourPrepFunctional asymmetricFourPrepBehavior = 3 / 625 := by
  simp [asymmetricFourPrepFunctional, asymmetricFourPrepBehavior]
  norm_num

/-- `asymmetricFourPrepBehavior` belongs to the single-qubit quantum set
`asymmetricFourPrepScenario.QubitSet`. -/
theorem asymmetric_four_prep_behavior_mem_qubitSet :
    asymmetricFourPrepBehavior ∈ asymmetricFourPrepScenario.QubitSet := by
  refine ⟨by norm_num, asymmetricFourPrepRho, asymmetricFourPrepEff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> exact rebitRho_posSemidef _ _ (by norm_num)
  · intro x
    fin_cases x <;> exact rebitRho_trace _ _
  · intro r
    fin_cases r
    change ∑ x : Fin 4, (asymmetricFourPrepScenario.eqP ⟨0, by decide⟩ x : ℂ) •
      asymmetricFourPrepRho x = 0
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [asymmetricFourPrepScenario, asymmetricFourPrepRho, rebitRho, symTwoMat] <;>
      norm_cast <;> norm_num
  · rintro ⟨y, b⟩
    fin_cases y <;> fin_cases b <;> exact rebitEff_posSemidef _ _ _ (by norm_num) (by norm_num)
  · intro y
    fin_cases y
    · change ∑ b : Fin 2, asymmetricFourPrepEff ⟨⟨0, by decide⟩, b⟩ = 1
      rw [Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [asymmetricFourPrepEff, rebitEff, symTwoMat] <;>
        norm_cast <;> norm_num
    · change ∑ b : Fin 2, asymmetricFourPrepEff ⟨⟨1, by decide⟩, b⟩ = 1
      rw [Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [asymmetricFourPrepEff, rebitEff, symTwoMat] <;>
        norm_cast <;> norm_num
  · intro s
    exact s.elim0
  · intro x e
    rcases e with ⟨y, b⟩
    fin_cases x <;> fin_cases y <;> fin_cases b <;>
      simp only [asymmetricFourPrepBehavior, asymmetricFourPrepRho, asymmetricFourPrepEff,
        trace_rebitRho_mul_rebitEff]

/-- **Control 5 (`asymmetric_four_prep_qubit_contextual`):** The unequal-weight 4-preparation
scenario `(1/3) P_0 + (2/3) P_1 ≃ (1/5) P_2 + (4/5) P_3` with two unconstrained binary
measurements admits an explicit single-qubit quantum behaviour outside `NoncontextualSet`.

Writeup: §7, control 2 (unequal-weight 4-preparation scenario, 3/625 violation). -/
theorem asymmetric_four_prep_qubit_contextual :
    ∃ p ∈ asymmetricFourPrepScenario.QubitSet, p ∉ asymmetricFourPrepScenario.NoncontextualSet := by
  refine ⟨asymmetricFourPrepBehavior, asymmetric_four_prep_behavior_mem_qubitSet, fun hnc => ?_⟩
  have hle := asymmetric_four_prep_nc_bound asymmetricFourPrepBehavior hnc
  rw [asymmetric_four_prep_qubit_val] at hle
  norm_num at hle

end Control5

end Contextuality
