module

public import Contextuality.Scenario.Extensions
public import Contextuality.Problem36.T3_MainTheorem
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# T6a_MeasurableOntic: Arbitrary Measurable Ontic Spaces Equal Finite Ontic Spaces

Proves that for every finite prepare-and-measure contextuality scenario `S : ContextualityScenario`,
generalised-noncontextual ontological models on arbitrary measurable ontic spaces `(Λ, Σ)` realise
the exact same set of operational behaviours as models on finite ontic spaces:

  `S.MeasurableNoncontextualSet = S.NoncontextualSet`.

Structure of the proof:
1. `nc_subset_measurableNC`: every finite-ontic-space model embeds as a finite convex combination
   of Dirac measures on `Fin Λ` with the discrete σ-algebra.
2. `measurableNC_subset_closure_nc`: any measurable noncontextual model is approximated arbitrarily
   closely in sup-norm by finite-ontic-space models via an `N`-grid partition of the response cube
   `[0, 1]^{N_E}` into finitely many measurable cells `A g`.
3. `isCompact_noncontextualSet` and `isClosed_noncontextualSet`: `S.NoncontextualSet` is the
   continuous image of a compact polytope `W` built from the Minkowski–Weyl vertices of the
   normalised preparation-equivalence cone slice `K₁` and the measurement response polytope `Ξ_M`.
4. `measurableNC_eq_nc` and Theorem 1 corollaries (`measurableNC_subset_operational`,
   `non_simplex_implies_real_qubit_linear_witness_measurable`, `measurableNC_eq_operational_iff`,
   `quantum_eq_measurableNC_iff`, `qubit_subset_measurableNC_iff`).
5. `continuous_ontic_control`: non-vacuity control exhibiting a genuine continuous measurable
   ontological model on the uncountable ontic space `Λ = ℝ` with Lebesgue measure on `[0, 1]`.
-/

@[expose] public section

namespace Contextuality

open scoped ComplexOrder BigOperators
open MeasureTheory

/-! ### 1. Embedding `NC(𝕊) ⊆ NC_meas(𝕊)` -/

/-- Every finite-ontic-space generalised-noncontextual behaviour belongs to
`S.MeasurableNoncontextualSet`, realised on `Fin Λ` with the discrete σ-algebra and a finite
mixture of Dirac measures. -/
theorem nc_subset_measurableNC (S : ContextualityScenario) :
    S.NoncontextualSet ⊆ S.MeasurableNoncontextualSet := by
  classical
  intro p hp
  rcases hp with ⟨Λ, μ, ξ, hμ0, hμ1, hμP, hξ0, hξ1, hξM, hp⟩
  let μ' : Fin S.nP → Measure (Fin Λ) :=
    fun x => ∑ l : Fin Λ, ENNReal.ofReal (μ x l) • Measure.dirac l
  have hμ'_apply : ∀ (x : Fin S.nP) (A : Set (Fin Λ)),
      μ' x A = ENNReal.ofReal (∑ l : Fin Λ, if l ∈ A then μ x l else 0) := by
    intro x A
    have hnn : ∀ l ∈ (Finset.univ : Finset (Fin Λ)), 0 ≤ (if l ∈ A then μ x l else 0) := by
      intro l _
      split_ifs
      · exact hμ0 x l
      · exact le_rfl
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    simp only [μ', sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have hμ'_toReal : ∀ (x : Fin S.nP) (A : Set (Fin Λ)),
      (μ' x A).toReal = ∑ l : Fin Λ, if l ∈ A then μ x l else 0 := by
    intro x A
    rw [hμ'_apply x A, ENNReal.toReal_ofReal]
    refine Finset.sum_nonneg fun l _ => ?_
    split_ifs
    · exact hμ0 x l
    · exact le_rfl
  refine ⟨Fin Λ, inferInstance, μ', ξ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_⟩
    rw [hμ'_apply x Set.univ]
    simp [hμ1 x]
  · intro r A _
    simp_rw [hμ'_toReal]
    calc
      ∑ x : Fin S.nP, S.eqP r x * ∑ l : Fin Λ, (if l ∈ A then μ x l else 0)
          = ∑ x : Fin S.nP, ∑ l : Fin Λ, S.eqP r x * (if l ∈ A then μ x l else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
      _ = ∑ l : Fin Λ, ∑ x : Fin S.nP, S.eqP r x * (if l ∈ A then μ x l else 0) :=
            Finset.sum_comm
      _ = ∑ l : Fin Λ, if l ∈ A then ∑ x : Fin S.nP, S.eqP r x * μ x l else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs <;> simp
      _ = 0 := Finset.sum_eq_zero fun l _ => by
            split_ifs
            · exact hμP r l
            · rfl
  · intro e
    exact Measurable.of_discrete
  · intro l
    exact ⟨hξ0 l, hξ1 l, fun s => hξM s l⟩
  · intro x e
    have hfin : ∀ l : Fin Λ, IsFiniteMeasure (ENNReal.ofReal (μ x l) • Measure.dirac l) := by
      intro l
      exact ⟨by simp⟩
    have hint : ∀ l ∈ (Finset.univ : Finset (Fin Λ)),
        Integrable (fun a => ξ a e) (ENNReal.ofReal (μ x l) • Measure.dirac l) := by
      intro l _
      have := hfin l
      exact Integrable.of_finite
    rw [hp x e]
    change ∑ l : Fin Λ, μ x l * ξ l e =
      ∫ a, ξ a e ∂(∑ l : Fin Λ, ENNReal.ofReal (μ x l) • Measure.dirac l)
    rw [integral_finsetSum_measure hint]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hμ0 x l)]

/-! ### 2. Grid Approximation `NC_meas(𝕊) ⊆ closure NC(𝕊)` -/

/-- Every measurable noncontextual behaviour lies in the closure of `S.NoncontextualSet`:
partitioning `[0, 1]^{N_E}` into an `N`-grid of measurable cells yields finite-ontic-space models
uniformly within `1 / N` of `p`. -/
theorem measurableNC_subset_closure_nc (S : ContextualityScenario) :
    S.MeasurableNoncontextualSet ⊆ closure S.NoncontextualSet := by
  classical
  intro p hp
  rcases hp with ⟨Λ, instM, μ, ξ, hprob, heqP, hmeas, hxiM, hp⟩
  let : MeasurableSpace Λ := instM
  have : ∀ x, IsProbabilityMeasure (μ x) := hprob
  -- Every response value lies in `[0, 1]`.
  have hξ_nonneg : ∀ l e, 0 ≤ ξ l e := fun l e => (hxiM l).1 e
  have hξ_le_one : ∀ l e, ξ l e ≤ 1 := by
    intro l e
    rcases e with ⟨y, b⟩
    have hle : ξ l ⟨y, b⟩ ≤ ∑ b' : Fin (S.o y), ξ l ⟨y, b'⟩ :=
      Finset.single_le_sum (fun b' _ => (hxiM l).1 ⟨y, b'⟩) (Finset.mem_univ b)
    linarith [(hxiM l).2.1 y]
  -- Extract a basepoint `ξ₀ ∈ S.XiM` since `μ ⟨0, S.hnP⟩` is a probability measure.
  have hΛ_ne : Nonempty Λ := by
    by_contra hemp
    have : IsEmpty Λ := not_nonempty_iff.mp hemp
    have h1 : μ ⟨0, S.hnP⟩ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr ‹IsEmpty Λ›, measure_empty] at h1
    exact zero_ne_one h1
  let ξ₀ : S.EffectIdx → ℝ := ξ (Classical.arbitrary Λ)
  have hξ₀_mem : ξ₀ ∈ S.XiM := hxiM (Classical.arbitrary Λ)
  -- Use `Metric.mem_closure_iff` on `S.Behavior = Fin S.nP → S.EffectIdx → ℝ`.
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_inv_lt : (1 : ℝ) / (N : ℝ) < ε := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hn
  -- Grid index type `G` and bucket assignment.
  let G := S.EffectIdx → Fin (N + 1)
  let bucket : Λ → G := fun l e =>
    ⟨min N ⌊(N : ℝ) * ξ l e⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  -- Characterise each coordinate bucket as an interval condition on `ξ l e`.
  have hbucket_lt : ∀ (l : Λ) (e : S.EffectIdx) (k : Fin (N + 1)),
      k.val < N →
      (bucket l e = k ↔
        (k.val : ℝ) / (N : ℝ) ≤ ξ l e ∧ ξ l e < ((k.val : ℝ) + 1) / (N : ℝ)) := by
    intro l e k hk
    have hprod_nn : 0 ≤ (N : ℝ) * ξ l e := mul_nonneg hN_pos.le (hξ_nonneg l e)
    constructor
    · intro hEq
      have hval : min N ⌊(N : ℝ) * ξ l e⌋₊ = k.val := congrArg Fin.val hEq
      have hfl_eq : ⌊(N : ℝ) * ξ l e⌋₊ = k.val := by omega
      have hfl := (Nat.floor_eq_iff hprod_nn).mp hfl_eq
      exact ⟨(div_le_iff₀ hN_pos).mpr (by linarith [hfl.1]),
             (lt_div_iff₀ hN_pos).mpr (by linarith [hfl.2])⟩
    · rintro ⟨hlo, hhi⟩
      have hlo' : (k.val : ℝ) ≤ (N : ℝ) * ξ l e := by
        have := (div_le_iff₀ hN_pos).mp hlo; linarith
      have hhi' : (N : ℝ) * ξ l e < (k.val : ℝ) + 1 := by
        have := (lt_div_iff₀ hN_pos).mp hhi; linarith
      have hfl_eq : ⌊(N : ℝ) * ξ l e⌋₊ = k.val :=
        (Nat.floor_eq_iff hprod_nn).mpr ⟨hlo', hhi'⟩
      apply Fin.ext
      change min N ⌊(N : ℝ) * ξ l e⌋₊ = k.val
      omega
  have hbucket_eq : ∀ (l : Λ) (e : S.EffectIdx) (k : Fin (N + 1)),
      k.val = N → (bucket l e = k ↔ 1 ≤ ξ l e) := by
    intro l e k hk
    have hprod_nn : 0 ≤ (N : ℝ) * ξ l e := mul_nonneg hN_pos.le (hξ_nonneg l e)
    constructor
    · intro hEq
      have hval : min N ⌊(N : ℝ) * ξ l e⌋₊ = k.val := congrArg Fin.val hEq
      have hle : N ≤ ⌊(N : ℝ) * ξ l e⌋₊ := by omega
      have hle' : (N : ℝ) ≤ (N : ℝ) * ξ l e := (Nat.le_floor_iff hprod_nn).mp hle
      nlinarith
    · intro h1
      have hle' : (N : ℝ) ≤ (N : ℝ) * ξ l e := by nlinarith
      have hle : N ≤ ⌊(N : ℝ) * ξ l e⌋₊ := (Nat.le_floor_iff hprod_nn).mpr hle'
      apply Fin.ext
      change min N ⌊(N : ℝ) * ξ l e⌋₊ = k.val
      omega
  -- Measurable cells `A g = bucket ⁻¹' {g}`.
  let A : G → Set Λ := fun g => bucket ⁻¹' {g}
  have hA_meas : ∀ g : G, MeasurableSet (A g) := by
    intro g
    have hA_eq : A g = ⋂ e : S.EffectIdx, {l : Λ | bucket l e = g e} := by
      ext l
      simp only [A, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact funext_iff
    rw [hA_eq]
    refine MeasurableSet.iInter fun e => ?_
    by_cases hk : (g e).val < N
    · have hset : {l : Λ | bucket l e = g e} =
          (fun l => ξ l e) ⁻¹' Set.Ico (((g e).val : ℝ) / (N : ℝ))
            ((((g e).val : ℝ) + 1) / (N : ℝ)) := by
        ext l
        exact hbucket_lt l e (g e) hk
      rw [hset]
      exact measurableSet_Ico.preimage (hmeas e)
    · have hk_eq : (g e).val = N := by omega
      have hset : {l : Λ | bucket l e = g e} = (fun l => ξ l e) ⁻¹' Set.Ici (1 : ℝ) := by
        ext l
        exact hbucket_eq l e (g e) hk_eq
      rw [hset]
      exact measurableSet_Ici.preimage (hmeas e)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro g₁ g₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro l h1 h2
    exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hA_union : (⋃ g : G, A g) = Set.univ := by
    ext l
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨bucket l, rfl⟩
  -- Finite-grid response representatives and weights.
  let ξ_fin : G → S.EffectIdx → ℝ := fun g =>
    if h : (A g).Nonempty then ξ h.choose else ξ₀
  have hξ_fin_mem : ∀ g : G, ξ_fin g ∈ S.XiM := by
    intro g
    dsimp [ξ_fin]
    split_ifs with h
    · exact hxiM h.choose
    · exact hξ₀_mem
  let μ_fin : Fin S.nP → G → ℝ := fun x g => (μ x (A g)).toReal
  have hμ_fin_sum : ∀ x : Fin S.nP, ∑ g : G, μ_fin x g = 1 := by
    intro x
    have hsum_enn : (∑ g : G, μ x (A g)) = 1 := by
      have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset G)) A :=
        fun g₁ _ g₂ _ hne => hA_disj hne
      have hbi := measure_biUnion_finset hpd (fun g _ => hA_meas g) (μ := μ x)
      have hunion : (⋃ g ∈ (Finset.univ : Finset G), A g) = Set.univ := by
        simpa using hA_union
      rw [hunion, measure_univ] at hbi
      exact hbi.symm
    have hne_top : ∀ g ∈ (Finset.univ : Finset G), μ x (A g) ≠ ⊤ :=
      fun g _ => measure_ne_top (μ x) (A g)
    calc
      ∑ g : G, (μ x (A g)).toReal = (∑ g : G, μ x (A g)).toReal :=
        (ENNReal.toReal_sum hne_top).symm
      _ = (1 : ENNReal).toReal := by rw [hsum_enn]
      _ = 1 := ENNReal.toReal_one
  let p_fin : S.Behavior := fun x e => ∑ g : G, μ_fin x g * ξ_fin g e
  -- Verify `p_fin ∈ S.NoncontextualSet` by reindexing `G ≃ Fin (Fintype.card G)`.
  have hp_fin_NC : p_fin ∈ S.NoncontextualSet := by
    let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨Fintype.card G,
      fun x l => μ_fin x (eG.symm l),
      fun l => ξ_fin (eG.symm l),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x l; exact ENNReal.toReal_nonneg
    · intro x
      rw [Equiv.sum_comp eG.symm (fun g => μ_fin x g)]
      exact hμ_fin_sum x
    · intro r l
      exact heqP r (A (eG.symm l)) (hA_meas (eG.symm l))
    · intro l e; exact (hξ_fin_mem (eG.symm l)).1 e
    · intro l y; exact (hξ_fin_mem (eG.symm l)).2.1 y
    · intro s l; exact (hξ_fin_mem (eG.symm l)).2.2 s
    · intro x e
      dsimp [p_fin]
      exact (Equiv.sum_comp eG.symm (fun g => μ_fin x g * ξ_fin g e)).symm
  -- Oscillation bound on each cell `A g`.
  have hosc : ∀ (g : G) (l : Λ) (e : S.EffectIdx),
      l ∈ A g → |ξ l e - ξ_fin g e| ≤ 1 / (N : ℝ) := by
    intro g l e hl
    have hne : (A g).Nonempty := ⟨l, hl⟩
    have hξg : ξ_fin g e = ξ hne.choose e := by simp [ξ_fin, hne]
    rw [hξg]
    have hl1 : bucket l e = g e := congrFun (Set.mem_singleton_iff.mp hl) e
    have hl2 : bucket hne.choose e = g e := congrFun (Set.mem_singleton_iff.mp hne.choose_spec) e
    by_cases hk : (g e).val < N
    · have ⟨hlo1, hhi1⟩ := (hbucket_lt l e (g e) hk).mp hl1
      have ⟨hlo2, hhi2⟩ := (hbucket_lt hne.choose e (g e) hk).mp hl2
      rw [abs_le]
      have hdiff : (((g e).val : ℝ) + 1) / (N : ℝ) - ((g e).val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        ring
      constructor <;> linarith
    · have hk_eq : (g e).val = N := by omega
      have h1 : 1 ≤ ξ l e := (hbucket_eq l e (g e) hk_eq).mp hl1
      have h2 : 1 ≤ ξ hne.choose e := (hbucket_eq hne.choose e (g e) hk_eq).mp hl2
      have h1' : ξ l e = 1 := le_antisymm (hξ_le_one l e) h1
      have h2' : ξ hne.choose e = 1 := le_antisymm (hξ_le_one hne.choose e) h2
      rw [h1', h2', sub_self, abs_zero]
      positivity
  -- Bound `|p x e - p_fin x e| ≤ 1 / N < ε` for all `x, e`.
  refine ⟨p_fin, hp_fin_NC, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro x
  rw [dist_pi_lt_iff hε]
  intro e
  rw [Real.dist_eq]
  have hint : Integrable (fun l => ξ l e) (μ x) :=
    Integrable.of_mem_Icc 0 1 (hmeas e).aemeasurable
      (Filter.Eventually.of_forall fun l => ⟨hξ_nonneg l e, hξ_le_one l e⟩)
  have hp_decomp : p x e = ∑ g : G, ∫ l in A g, ξ l e ∂(μ x) := by
    rw [hp x e, ← setIntegral_univ, ← hA_union]
    exact integral_iUnion_fintype hA_meas hA_disj (fun g => hint.integrableOn)
  have hpfin_decomp : p_fin x e = ∑ g : G, ∫ _ in A g, ξ_fin g e ∂(μ x) := by
    dsimp [p_fin, μ_fin]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hdiff_eq : p x e - p_fin x e =
      ∑ g : G, ∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x) := by
    rw [hp_decomp, hpfin_decomp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (integral_sub hint.integrableOn (integrable_const _)).symm
  have hcell_bound : ∀ g : G,
      |∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x)| ≤ (1 / (N : ℝ)) * μ_fin x g := by
    intro g
    have hhi : ∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x) ≤ (1 / (N : ℝ)) * μ_fin x g := by
      have hmono := setIntegral_mono_on (hint.integrableOn.sub (integrable_const _))
        (integrable_const (1 / (N : ℝ))) (hA_meas g)
        (fun l hl => (abs_le.mp (hosc g l e hl)).2)
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hmono
      exact hmono
    have hlo : -((1 / (N : ℝ)) * μ_fin x g) ≤ ∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x) := by
      have hmono := setIntegral_mono_on (integrable_const (-(1 / (N : ℝ))))
        (hint.integrableOn.sub (integrable_const _)) (hA_meas g)
        (fun l hl => (abs_le.mp (hosc g l e hl)).1)
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
      have hmono' : ((μ x) (A g)).toReal * -(1 / (N : ℝ)) ≤
          ∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x) := hmono
      change -((1 / (N : ℝ)) * ((μ x) (A g)).toReal) ≤ _
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  calc
    |p x e - p_fin x e|
        = |∑ g : G, ∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x)| := by rw [hdiff_eq]
    _ ≤ ∑ g : G, |∫ l in A g, (ξ l e - ξ_fin g e) ∂(μ x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : G, (1 / (N : ℝ)) * μ_fin x g := Finset.sum_le_sum fun g _ => hcell_bound g
    _ = (1 / (N : ℝ)) * ∑ g : G, μ_fin x g := (Finset.mul_sum ..).symm
    _ = 1 / (N : ℝ) := by rw [hμ_fin_sum x, mul_one]
    _ < ε := hN_inv_lt

/-! ### 3. Compactness and Closedness of `NC(𝕊)` -/

/-- The normalised slice `K₁` of nonnegative preparation-equivalence solutions in `ℝ^{n_P}` is a
V-polytope (via Minkowski–Weyl duality `isVPolytope_iff_isBoundedHPolytope`). -/
private theorem isVPolytope_prepConeSlice (S : ContextualityScenario) :
    IsVPolytope {u : Fin S.nP → ℝ |
      (∀ x, 0 ≤ u x) ∧ (∀ r, ∑ x, S.eqP r x * u x = 0) ∧ ∑ x, u x = 1} := by
  classical
  rw [isVPolytope_iff_isBoundedHPolytope]
  let fNN (x : Fin S.nP) : (Fin S.nP → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => u x
      linear := LinearMap.proj x
      map_vadd' := fun _ _ => by simp [vadd_eq_add, add_comm] }
  let fSumGe : (Fin S.nP → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => (∑ x : Fin S.nP, u x) - 1
      linear :=
        { toFun := fun u => ∑ x : Fin S.nP, u x
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Finset.sum_add_distrib]
        ring }
  let fSumLe : (Fin S.nP → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => 1 - ∑ x : Fin S.nP, u x
      linear :=
        { toFun := fun u => -(∑ x : Fin S.nP, u x)
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]; ring
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Finset.sum_add_distrib]
        ring }
  let fEqGe (r : Fin S.rP) : (Fin S.nP → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => ∑ x : Fin S.nP, S.eqP r x * u x
      linear :=
        { toFun := fun u => ∑ x : Fin S.nP, S.eqP r x * u x
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          mul_add, Finset.sum_add_distrib] }
  let fEqLe (r : Fin S.rP) : (Fin S.nP → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => -(∑ x : Fin S.nP, S.eqP r x * u x)
      linear :=
        { toFun := fun u => -(∑ x : Fin S.nP, S.eqP r x * u x)
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun _ _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun _ _ => by ring }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
        ring }
  let F : Finset ((Fin S.nP → ℝ) →ᵃ[ℝ] ℝ) :=
    (Finset.univ.image fNN) ∪
    {fSumGe, fSumLe} ∪
    (Finset.univ.image fEqGe) ∪
    (Finset.univ.image fEqLe)
  constructor
  · refine ⟨F, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, heq, hsum⟩ f hf
      simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with (((⟨x, rfl⟩ | (rfl | rfl)) | ⟨r, rfl⟩) | ⟨r, rfl⟩)
      · exact hnn x
      · change 0 ≤ (∑ x : Fin S.nP, u x) - 1; linarith
      · change 0 ≤ 1 - ∑ x : Fin S.nP, u x; linarith
      · change 0 ≤ ∑ x : Fin S.nP, S.eqP r x * u x; linarith [heq r]
      · change 0 ≤ -(∑ x : Fin S.nP, S.eqP r x * u x); linarith [heq r]
    · intro hF
      have hmem : ∀ f, f ∈ F → 0 ≤ f u := hF
      refine ⟨fun x => ?_, fun r => ?_, ?_⟩
      · exact hmem (fNN x) (by simp [F])
      · have h1 : 0 ≤ fEqGe r u := hmem (fEqGe r) (by simp [F])
        have h2 : 0 ≤ fEqLe r u := hmem (fEqLe r) (by simp [F])
        change 0 ≤ ∑ x, S.eqP r x * u x at h1
        change 0 ≤ -(∑ x, S.eqP r x * u x) at h2
        linarith
      · have h1 : 0 ≤ fSumGe u := hmem fSumGe (by simp [F])
        have h2 : 0 ≤ fSumLe u := hmem fSumLe (by simp [F])
        change 0 ≤ (∑ x, u x) - 1 at h1
        change 0 ≤ 1 - ∑ x, u x at h2
        linarith
  · intro ℓ
    refine ⟨∑ x : Fin S.nP, |ℓ (Pi.single x (1 : ℝ))|, fun u hu => ?_⟩
    have hu_eq : u = ∑ x : Fin S.nP, u x • Pi.single x (1 : ℝ) := by
      ext x'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_eq]
    rw [map_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [map_smul, smul_eq_mul]
    have hnn : 0 ≤ u x := hu.1 x
    have hle1 : u x ≤ 1 := by
      have hsingle : u x ≤ ∑ x' : Fin S.nP, u x' :=
        Finset.single_le_sum (fun x' _ => hu.1 x') (Finset.mem_univ x)
      linarith [hu.2.2]
    calc
      u x * ℓ (Pi.single x 1)
          ≤ u x * |ℓ (Pi.single x 1)| := mul_le_mul_of_nonneg_left (le_abs_self _) hnn
      _ ≤ 1 * |ℓ (Pi.single x 1)| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |ℓ (Pi.single x 1)| := one_mul _

/-- The noncontextual polytope `S.NoncontextualSet` is compact in `S.Behavior`. -/
theorem isCompact_noncontextualSet (S : ContextualityScenario) :
    IsCompact S.NoncontextualSet := by
  classical
  let K₁ : Set (Fin S.nP → ℝ) :=
    {u | (∀ x, 0 ≤ u x) ∧ (∀ r, ∑ x, S.eqP r x * u x = 0) ∧ ∑ x, u x = 1}
  obtain ⟨G, hG⟩ := isVPolytope_prepConeSlice S
  obtain ⟨V, hV⟩ := isVPolytope_xiM S
  have hG_mem : ∀ g : G, g.1 ∈ K₁ := fun g => by
    change g.1 ∈ {u : Fin S.nP → ℝ |
      (∀ x, 0 ≤ u x) ∧ (∀ r, ∑ x, S.eqP r x * u x = 0) ∧ ∑ x, u x = 1}
    rw [hG]
    exact subset_convexHull ℝ (G : Set (Fin S.nP → ℝ)) (Finset.mem_coe.mpr g.2)
  have hV_mem : ∀ v : V, v.1 ∈ S.XiM := fun v => by
    rw [hV]
    exact subset_convexHull ℝ (V : Set (S.EffectIdx → ℝ)) (Finset.mem_coe.mpr v.2)
  let W : Set (G × V → ℝ) :=
    {w | (∀ gv, 0 ≤ w gv) ∧ (∀ x : Fin S.nP, ∑ gv : G × V, w gv * gv.1.1 x = 1)}
  let L : (G × V → ℝ) → S.Behavior :=
    fun w x e => ∑ gv : G × V, w gv * gv.1.1 x * gv.2.1 e
  -- 1. `S.NoncontextualSet = L '' W`.
  have hEq : S.NoncontextualSet = L '' W := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨Λ, μ, ξ, hμ0, hμ1, hμP, hξ0, hξ1, hξM, hp⟩
      -- Decompose each column `μ · l` into a nonnegative combination of `G`.
      have hα_ex : ∀ l : Fin Λ,
          ∃ α : G → ℝ, (∀ g, 0 ≤ α g) ∧ ∀ x : Fin S.nP, μ x l = ∑ g : G, α g * g.1 x := by
        intro l
        let s : ℝ := ∑ x : Fin S.nP, μ x l
        have hs_nn : 0 ≤ s := Finset.sum_nonneg fun x _ => hμ0 x l
        by_cases hs0 : s = 0
        · refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
          have hx0 : μ x l = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hμ0 x' l)).mp hs0 x (Finset.mem_univ x)
          simp [hx0]
        · let u : Fin S.nP → ℝ := fun x => s⁻¹ * μ x l
          have hu_mem : u ∈ convexHull ℝ (G : Set (Fin S.nP → ℝ)) := by
            rw [← hG]
            refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hs_nn) (hμ0 x l), ?_, ?_⟩
            · intro r
              calc
                ∑ x : Fin S.nP, S.eqP r x * (s⁻¹ * μ x l)
                    = s⁻¹ * ∑ x : Fin S.nP, S.eqP r x * μ x l := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hμP r l, mul_zero]
            · rw [← Finset.mul_sum]
              exact inv_mul_cancel₀ hs0
          rw [mem_convexHull_finset_iff] at hu_mem
          rcases hu_mem with ⟨a, ha_nn, _, ha_eq⟩
          refine ⟨fun g => s * a g.1,
            fun g => mul_nonneg hs_nn (ha_nn g.1 g.2), fun x => ?_⟩
          have hux := congrFun ha_eq x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hux
          calc
            μ x l = s * u x := by dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
            _ = s * ∑ g ∈ G, a g * g x := by rw [← hux]
            _ = ∑ g ∈ G, (s * a g) * g x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ g : G, (s * a g.1) * g.1 x := (Finset.sum_coe_sort G (fun g => (s * a g) * g x)).symm
      -- Decompose each response vector `ξ l` into a convex combination of `V`.
      have hβ_ex : ∀ l : Fin Λ,
          ∃ β : V → ℝ, (∀ v, 0 ≤ β v) ∧ (∑ v : V, β v = 1) ∧
            ∀ e : S.EffectIdx, ξ l e = ∑ v : V, β v * v.1 e := by
        intro l
        have hξl : ξ l ∈ convexHull ℝ (V : Set (S.EffectIdx → ℝ)) := by
          rw [← hV]
          exact ⟨hξ0 l, hξ1 l, fun s => hξM s l⟩
        rw [mem_convexHull_finset_iff] at hξl
        rcases hξl with ⟨b, hb_nn, hb_sum, hb_eq⟩
        refine ⟨fun v => b v.1, fun v => hb_nn v.1 v.2, ?_, fun e => ?_⟩
        · rw [Finset.sum_coe_sort V b]; exact hb_sum
        · have hbe := congrFun hb_eq e
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hbe
          rw [← hbe, Finset.sum_coe_sort V (fun v => b v * v e)]
      choose α hα_nn hα_eq using hα_ex
      choose β hβ_nn hβ_sum hβ_eq using hβ_ex
      let w : G × V → ℝ := fun gv => ∑ l : Fin Λ, α l gv.1 * β l gv.2
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · intro gv
        exact Finset.sum_nonneg fun l _ => mul_nonneg (hα_nn l gv.1) (hβ_nn l gv.2)
      · intro x
        calc
          ∑ gv : G × V, w gv * gv.1.1 x
              = ∑ g : G, ∑ v : V, (∑ l : Fin Λ, α l g * β l v) * g.1 x := Fintype.sum_prod_type _
          _ = ∑ g : G, ∑ v : V, ∑ l : Fin Λ, α l g * β l v * g.1 x := by
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_mul ..
          _ = ∑ g : G, ∑ l : Fin Λ, ∑ v : V, α l g * β l v * g.1 x :=
              Finset.sum_congr rfl fun g _ => Finset.sum_comm
          _ = ∑ l : Fin Λ, ∑ g : G, ∑ v : V, α l g * β l v * g.1 x := Finset.sum_comm
          _ = ∑ l : Fin Λ, (∑ g : G, α l g * g.1 x) * (∑ v : V, β l v) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ l : Fin Λ, μ x l * 1 := by
              refine Finset.sum_congr rfl fun l _ => by rw [← hα_eq l x, hβ_sum l]
          _ = 1 := by simp [hμ1 x]
      · ext x e
        dsimp [L]
        calc
          ∑ gv : G × V, w gv * gv.1.1 x * gv.2.1 e
              = ∑ g : G, ∑ v : V, (∑ l : Fin Λ, α l g * β l v) * g.1 x * v.1 e :=
                Fintype.sum_prod_type _
          _ = ∑ g : G, ∑ v : V, ∑ l : Fin Λ, α l g * β l v * g.1 x * v.1 e := by
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => by
                rw [Finset.sum_mul, Finset.sum_mul]
          _ = ∑ g : G, ∑ l : Fin Λ, ∑ v : V, α l g * β l v * g.1 x * v.1 e :=
              Finset.sum_congr rfl fun g _ => Finset.sum_comm
          _ = ∑ l : Fin Λ, ∑ g : G, ∑ v : V, α l g * β l v * g.1 x * v.1 e := Finset.sum_comm
          _ = ∑ l : Fin Λ, (∑ g : G, α l g * g.1 x) * (∑ v : V, β l v * v.1 e) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ l : Fin Λ, μ x l * ξ l e := by
              refine Finset.sum_congr rfl fun l _ => by rw [← hα_eq l x, ← hβ_eq l e]
          _ = p x e := (hp x e).symm
    · rintro ⟨w, ⟨hw_nn, hw_sum⟩, rfl⟩
      let eGV : G × V ≃ Fin (Fintype.card (G × V)) := Fintype.equivFin (G × V)
      refine ⟨Fintype.card (G × V),
        fun x l => w (eGV.symm l) * (eGV.symm l).1.1 x,
        fun l => (eGV.symm l).2.1,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x l
        exact mul_nonneg (hw_nn (eGV.symm l)) ((hG_mem (eGV.symm l).1).1 x)
      · intro x
        rw [Equiv.sum_comp eGV.symm (fun gv => w gv * gv.1.1 x)]
        exact hw_sum x
      · intro r l
        calc
          ∑ x : Fin S.nP, S.eqP r x * (w (eGV.symm l) * (eGV.symm l).1.1 x)
              = w (eGV.symm l) * ∑ x : Fin S.nP, S.eqP r x * (eGV.symm l).1.1 x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [(hG_mem (eGV.symm l).1).2.1 r, mul_zero]
      · intro l e; exact (hV_mem (eGV.symm l).2).1 e
      · intro l y; exact (hV_mem (eGV.symm l).2).2.1 y
      · intro s l; exact (hV_mem (eGV.symm l).2).2.2 s
      · intro x e
        dsimp [L]
        exact (Equiv.sum_comp eGV.symm (fun gv => w gv * gv.1.1 x * gv.2.1 e)).symm
  -- 2. `W` is compact (closed subset of the box `[0, nP]^{G × V}`).
  have hW_closed : IsClosed W := by
    have hW_eq : W = (⋂ gv : G × V, {w : G × V → ℝ | 0 ≤ w gv}) ∩
        (⋂ x : Fin S.nP, {w : G × V → ℝ | ∑ gv : G × V, w gv * gv.1.1 x = 1}) := by
      ext w
      simp [W]
    rw [hW_eq]
    refine IsClosed.inter (isClosed_iInter fun gv => ?_) (isClosed_iInter fun x => ?_)
    · exact isClosed_le continuous_const (continuous_apply gv)
    · refine isClosed_eq ?_ continuous_const
      fun_prop
  have hW_sub : W ⊆ Set.pi Set.univ (fun _ : G × V => Set.Icc (0 : ℝ) (S.nP : ℝ)) := by
    intro w ⟨hw_nn, hw_sum⟩ gv _
    refine ⟨hw_nn gv, ?_⟩
    have hle : w gv ≤ ∑ gv' : G × V, w gv' :=
      Finset.single_le_sum (fun gv' _ => hw_nn gv') (Finset.mem_univ gv)
    have htot : ∑ gv' : G × V, w gv' = (S.nP : ℝ) := by
      calc
        ∑ gv' : G × V, w gv'
            = ∑ gv' : G × V, w gv' * (∑ x : Fin S.nP, gv'.1.1 x) := by
              refine Finset.sum_congr rfl fun gv' _ => by rw [(hG_mem gv'.1).2.2, mul_one]
        _ = ∑ gv' : G × V, ∑ x : Fin S.nP, w gv' * gv'.1.1 x := by
              refine Finset.sum_congr rfl fun gv' _ => Finset.mul_sum ..
        _ = ∑ x : Fin S.nP, ∑ gv' : G × V, w gv' * gv'.1.1 x := Finset.sum_comm
        _ = ∑ _x : Fin S.nP, (1 : ℝ) := Finset.sum_congr rfl fun x _ => hw_sum x
        _ = (S.nP : ℝ) := by simp
    linarith
  have hW_compact : IsCompact W :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hW_closed hW_sub
  -- 3. `L` is continuous, hence `S.NoncontextualSet = L '' W` is compact.
  have hL_cont : Continuous L := by
    refine continuous_pi fun x => continuous_pi fun e => ?_
    fun_prop
  rw [hEq]
  exact hW_compact.image hL_cont

/-- The noncontextual polytope `S.NoncontextualSet` is closed in `S.Behavior`. -/
theorem isClosed_noncontextualSet (S : ContextualityScenario) :
    IsClosed S.NoncontextualSet :=
  (isCompact_noncontextualSet S).isClosed

/-! ### 4. Headline Equality and Theorem 1 Corollaries -/

/-- **Main Theorem (T6a):** For every finite prepare-and-measure contextuality scenario `S`,
arbitrary measurable ontic spaces realise the exact same set of noncontextual behaviours as
finite ontic spaces: `NC_meas(𝕊) = NC(𝕊)`.

Writeup: Theorem 1 (NC_meas = NC) and Proposition 1 (§1, §5). -/
theorem measurableNC_eq_nc (S : ContextualityScenario) :
    S.MeasurableNoncontextualSet = S.NoncontextualSet :=
  Set.Subset.antisymm
    ((measurableNC_subset_closure_nc S).trans (isClosed_noncontextualSet S).closure_eq.subset)
    (nc_subset_measurableNC S)

/-- Every measurable noncontextual behaviour is a valid operational behaviour. -/
theorem measurableNC_subset_operational (S : ContextualityScenario) :
    S.MeasurableNoncontextualSet ⊆ S.OperationalSet := by
  rw [measurableNC_eq_nc]
  exact (nc_subset_quantum S).trans (quantum_subset_operational S)

/-- Explicit linear noncontextuality inequality separating a real-qubit behaviour from all
arbitrary-measurable-ontic-space noncontextual models whenever `Ξ_M ≠ ∅` and neither `Σ_P` nor
`Ξ_M` is a geometric simplex.

Writeup: Theorem 1, linear noncontextuality inequality over NC_meas and real-qubit violation (§1, §4–§5). -/
theorem non_simplex_implies_real_qubit_linear_witness_measurable (S : ContextualityScenario)
    (hne : S.XiM.Nonempty) (hP : ¬ IsGeometricSimplex S.SigmaP)
    (hM : ¬ IsGeometricSimplex S.XiM) :
    ∃ (coeff : Fin S.nP → S.EffectIdx → ℝ) (bound : ℝ),
      (∀ p ∈ S.MeasurableNoncontextualSet, ∑ x, ∑ e, coeff x e * p x e ≤ bound) ∧
      ∃ (p : S.Behavior)
        (ρ : Fin S.nP → Matrix (Fin 2) (Fin 2) ℂ)
        (E : S.EffectIdx → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x i j, (ρ x i j).im = 0) ∧
        (∀ e i j, (E e i j).im = 0) ∧
        (∀ x, (ρ x).PosSemidef) ∧
        (∀ x, (ρ x).trace = 1) ∧
        (∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0) ∧
        (∀ e, (E e).PosSemidef) ∧
        (∀ y, ∑ b : Fin (S.o y), E ⟨y, b⟩ = 1) ∧
        (∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0) ∧
        (∀ x e, (p x e : ℂ) = ((ρ x) * (E e)).trace) ∧
        bound < ∑ x, ∑ e, coeff x e * p x e := by
  rcases non_simplex_implies_real_qubit_linear_witness S hne hP hM with
    ⟨coeff, bound, hNC, p, ρ, E, hρ_psd, hρ_tr, hρ_eq, hρ_real,
      hE_psd, hE_sum, hE_eq, hE_real, hborn, hviol⟩
  refine ⟨coeff, bound, ?_, p, ρ, E,
    fun x i j => (hρ_real x i j).1,
    fun e i j => (hE_real e i j).1,
    hρ_psd, hρ_tr, hρ_eq, hE_psd, hE_sum, hE_eq, hborn, hviol⟩
  intro q hq
  rw [measurableNC_eq_nc] at hq
  exact hNC q hq

/-- Theorem 1 (GPT vs measurable noncontextuality): `NC_meas(𝕊) = C(𝕊)` if and only if
`Ξ_M = ∅`, or `Σ_P` is a geometric simplex, or `Ξ_M` is a geometric simplex. -/
theorem measurableNC_eq_operational_iff (S : ContextualityScenario) :
    S.MeasurableNoncontextualSet = S.OperationalSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  rw [measurableNC_eq_nc]
  exact nc_eq_operational_iff S

/-- Theorem 1 (quantum vs measurable noncontextuality): `Q(𝕊) = NC_meas(𝕊)` if and only if
`Ξ_M = ∅`, or `Σ_P` is a geometric simplex, or `Ξ_M` is a geometric simplex. -/
theorem quantum_eq_measurableNC_iff (S : ContextualityScenario) :
    S.QuantumSet = S.MeasurableNoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  rw [measurableNC_eq_nc]
  exact quantum_eq_nc_iff S

/-- Theorem 1 (single-qubit vs measurable noncontextuality): `Q_{ℂ²}(𝕊) ⊆ NC_meas(𝕊)` if and only
if `Ξ_M = ∅`, or `Σ_P` is a geometric simplex, or `Ξ_M` is a geometric simplex. -/
theorem qubit_subset_measurableNC_iff (S : ContextualityScenario) :
    S.QubitSet ⊆ S.MeasurableNoncontextualSet ↔
      S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM := by
  rw [measurableNC_eq_nc]
  exact qubit_subset_nc_iff S

/-! ### 5. Non-Vacuity Control on an Uncountable Continuous Ontic Space -/

/-- Minimal scenario with 1 preparation, 1 binary measurement, and no operational equivalences,
used for the continuous measurable ontic space control. -/
abbrev continuousOnticScenario : ContextualityScenario where
  nP := 1
  hnP := Nat.one_pos
  nM := 1
  hnM := Nat.one_pos
  o := fun _ => 2
  ho := fun _ => by norm_num
  rP := 0
  eqP := Fin.elim0
  heqP := fun r => Fin.elim0 r
  rM := 0
  eqM := Fin.elim0

/-- **Non-vacuity control on a genuine uncountable continuous ontic space `Λ = ℝ`:**
on `continuousOnticScenario` (1 preparation, 1 binary measurement, no equivalences), the restricted
Lebesgue probability measure `μ 0 = volume.restrict (Set.Icc (0 : ℝ) 1)` and the continuous
response function `ξ l ⟨0, 0⟩ = max 0 (min 1 l)`, `ξ l ⟨0, 1⟩ = 1 - max 0 (min 1 l)` explicitly
satisfy every condition of `MeasurableNoncontextualSet` on the uncountable ontic space `ℝ`,
yielding `p 0 ⟨0, 0⟩ = 1 / 2` and `p 0 ⟨0, 1⟩ = 1 / 2`.

Writeup: §7, control 3 (uncountable [0, 1] Lebesgue ontic space). -/
theorem continuous_ontic_control :
    Uncountable ℝ ∧ Infinite ℝ ∧
    let μ : Fin continuousOnticScenario.nP → Measure ℝ :=
      fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)
    let ξ : ℝ → continuousOnticScenario.EffectIdx → ℝ :=
      fun l e => if e.2.val = 0 then max 0 (min 1 l) else 1 - max 0 (min 1 l)
    let p : continuousOnticScenario.Behavior := fun _ _ => (1 / 2 : ℝ)
    (∀ x, IsProbabilityMeasure (μ x)) ∧
    (∀ r A, MeasurableSet A →
      ∑ x, continuousOnticScenario.eqP r x * (μ x A).toReal = 0) ∧
    (∀ e, Continuous (fun l => ξ l e)) ∧
    (∀ e, Measurable (fun l => ξ l e)) ∧
    (∀ l, ξ l ∈ continuousOnticScenario.XiM) ∧
    (∀ x e, p x e = ∫ l, ξ l e ∂(μ x)) ∧
    p 0 ⟨0, 0⟩ = 1 / 2 ∧
    p 0 ⟨0, 1⟩ = 1 / 2 ∧
    p ∈ continuousOnticScenario.MeasurableNoncontextualSet ∧
    p ∈ continuousOnticScenario.NoncontextualSet := by
  let μ : Fin continuousOnticScenario.nP → Measure ℝ :=
    fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)
  let ξ : ℝ → continuousOnticScenario.EffectIdx → ℝ :=
    fun l e => if e.2.val = 0 then max 0 (min 1 l) else 1 - max 0 (min 1 l)
  let p : continuousOnticScenario.Behavior := fun _ _ => (1 / 2 : ℝ)
  have hprob : ∀ x : Fin continuousOnticScenario.nP, IsProbabilityMeasure (μ x) := by
    intro _
    refine ⟨?_⟩
    simp [μ, Measure.restrict_apply, Real.volume_Icc]
  have heqP : ∀ r A, MeasurableSet A →
      ∑ x, continuousOnticScenario.eqP r x * (μ x A).toReal = 0 :=
    fun r => Fin.elim0 r
  have hcont : ∀ e : continuousOnticScenario.EffectIdx, Continuous (fun l => ξ l e) := by
    intro e
    dsimp [ξ]
    split_ifs
    · exact continuous_const.max (continuous_const.min continuous_id)
    · exact continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))
  have hmeas : ∀ e : continuousOnticScenario.EffectIdx, Measurable (fun l => ξ l e) :=
    fun e => (hcont e).measurable
  have hxiM : ∀ l : ℝ, ξ l ∈ continuousOnticScenario.XiM := by
    intro l
    have hclamp0 : 0 ≤ max (0 : ℝ) (min 1 l) := le_max_left _ _
    have hclamp1 : max (0 : ℝ) (min 1 l) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    refine ⟨?_, ?_, fun s => Fin.elim0 s⟩
    · intro e
      dsimp [ξ]
      split_ifs
      · exact hclamp0
      · linarith
    · intro y
      have hy : y = (0 : Fin 1) := Subsingleton.elim y 0
      subst hy
      rw [Fin.sum_univ_two]
      change max (0 : ℝ) (min 1 l) + (1 - max (0 : ℝ) (min 1 l)) = 1
      ring
  have hint0 : ∫ l in Set.Icc (0 : ℝ) 1, max 0 (min 1 l) ∂volume = (1 / 2 : ℝ) := by
    have hcongr : ∫ l in Set.Icc (0 : ℝ) 1, max 0 (min 1 l) ∂volume =
        ∫ l in Set.Icc (0 : ℝ) 1, l ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun l hl => ?_
      rw [min_eq_right hl.2, max_eq_right hl.1]
    rw [hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hp_int : ∀ x e, p x e = ∫ l, ξ l e ∂(μ x) := by
    intro x e
    dsimp [p, μ, ξ]
    split_ifs
    · exact hint0.symm
    · have h1 : ∫ l in Set.Icc (0 : ℝ) 1, (1 - max 0 (min 1 l)) ∂volume =
          (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂volume) -
          ∫ l in Set.Icc (0 : ℝ) 1, max 0 (min 1 l) ∂volume := by
        have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := hprob x
        have hint_clamp : Integrable (fun l : ℝ => max 0 (min 1 l))
            (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          Integrable.of_mem_Icc 0 1
            (continuous_const.max (continuous_const.min continuous_id)).measurable.aemeasurable
            (Filter.Eventually.of_forall fun l => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
        exact integral_sub (integrable_const _) hint_clamp
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, hint0]
      norm_num
  have hp_meas : p ∈ continuousOnticScenario.MeasurableNoncontextualSet :=
    ⟨ℝ, inferInstance, μ, ξ, hprob, heqP, hmeas, hxiM, hp_int⟩
  have hp_nc : p ∈ continuousOnticScenario.NoncontextualSet :=
    (measurableNC_eq_nc continuousOnticScenario) ▸ hp_meas
  exact ⟨inferInstance, inferInstance, hprob, heqP, hcont, hmeas, hxiM, hp_int, rfl, rfl,
    hp_meas, hp_nc⟩

end Contextuality
