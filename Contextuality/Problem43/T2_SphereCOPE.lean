module

public import Contextuality.Scenario.COPEDefs
public import Contextuality.Scenario.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# T2_SphereCOPE: Basic COPE Properties, Spherical COPE Construction, Rank Criterion, and Global Distance Lower Bound

This file proves Target P43-T2 for OpenContexts Problem #43:
1. Basic properties of `COPEMatrix` (`noncontextualClass_nonempty`, `tvDist_nonneg`, `dNC_nonneg`,
   `dNC_eq_zero_of_mem`, `le_dNC`, `tvDist_binary_eq`) and the bridge `COPEMatrix.toScenario`
   identifying `C.NoncontextualClass` with `C.toScenario.NoncontextualSet`.
2. Construction `sphericalCOPE` of the binary-outcome spherical COPE matrix
   `C_{(k,x), j} = (1 + (-1)^k s (a_x · v_j)) / 2`.
3. Exact rank characterisation (`sphericalCOPE_rank_iff`, `sphericalCOPE_rank_eq_succ`),
   fragment identity (`sphericalCOPE_fragment_eq`), and fragment rank criterion
   (`sphericalCOPE_fragment_rank_iff`, `sphericalCOPE_fragment_prep_span`).
4. Global noncontextual deviation lower bound (`sphericalCOPE_dNC_lower`, Lemma 2 of
   `problems/problem43/proof.md`): for `(1/4)`-nets containing the coordinate basis,
   `C.rank = d + 1` and `s / 2 - 512 / (961 * d) ≤ C.dNC`.
5. Controls `control_tomographic_core_noncontextual` and `control_distinct_sphericalCOPE`.
-/

@[expose] public section

namespace Contextuality

open scoped Matrix

/-! ## Section 1: Basic COPE properties and bridge to `ContextualityScenario` -/

namespace COPEMatrix

/-- Any vector `z` in `ker C` sums to zero, because summing the rows of a single measurement
gives the all-ones vector. -/
theorem sum_eq_zero_of_ker (C : COPEMatrix) (z : Fin C.nP → ℝ)
    (hz : ∀ e, ∑ j, C.entry e j * z j = 0) : ∑ j, z j = 0 := by
  let x0 : Fin C.nM := ⟨0, C.hnM⟩
  have h1 : ∑ k : Fin (C.o x0), ∑ j, C.entry ⟨x0, k⟩ j * z j = 0 :=
    Finset.sum_eq_zero fun k _ => hz ⟨x0, k⟩
  rw [Finset.sum_comm] at h1
  have h2 : ∀ j, ∑ k : Fin (C.o x0), C.entry ⟨x0, k⟩ j * z j = z j := fun j => by
    rw [← Finset.sum_mul, C.norm x0 j, one_mul]
  simpa [h2] using h1

/-- Every matrix `D ∈ C.NoncontextualClass` has outcome sums equal to `1` for every measurement
and preparation. -/
theorem sum_eq_one_of_mem_noncontextualClass (C : COPEMatrix)
    {D : C.RowIdx → Fin C.nP → ℝ} (hD : D ∈ C.NoncontextualClass) :
    ∀ x j, ∑ k : Fin (C.o x), D ⟨x, k⟩ j = 1 := by
  rcases hD with ⟨Λ, R', P', _, hR1, _, hP1, _, _, hfact⟩
  intro x j
  simp_rw [hfact]
  rw [Finset.sum_comm]
  have h1 : ∀ l : Fin Λ, ∑ k : Fin (C.o x), R' ⟨x, k⟩ l * P' l j = P' l j := fun l => by
    rw [← Finset.sum_mul, hR1 x l, one_mul]
  simp_rw [h1]
  exact hP1 j

/-- The noncontextual comparison class `𝒩_C` is always nonempty: collapsing all preparations onto
the first preparation `P_0` gives a 1-ontic-state factorisation respecting `ker C` and `ker Cᵀ`. -/
theorem noncontextualClass_nonempty (C : COPEMatrix) : C.NoncontextualClass.Nonempty := by
  let j0 : Fin C.nP := ⟨0, C.hnP⟩
  refine ⟨fun e _ => C.entry e j0, 1, fun e _ => C.entry e j0, fun _ _ => 1,
    fun e _ => C.nonneg e j0,
    fun x _ => C.norm x j0,
    fun _ _ => zero_le_one,
    fun _ => by simp,
    fun z hz _ => by simpa using C.sum_eq_zero_of_ker z hz,
    fun η hη _ => hη j0,
    fun e j => by simp⟩

/-- The total-variation distance `C.tvDist D` is always nonnegative. -/
theorem tvDist_nonneg (C : COPEMatrix) (D : C.RowIdx → Fin C.nP → ℝ) : 0 ≤ C.tvDist D := by
  unfold tvDist
  have hmem : (⟨0, C.hnP⟩, ⟨0, C.hnM⟩) ∈ (Finset.univ : Finset (Fin C.nP × Fin C.nM)) :=
    Finset.mem_univ _
  refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin C.nP × Fin C.nM =>
    (1 / 2 : ℝ) * ∑ k : Fin (C.o p.2), |C.entry ⟨p.2, k⟩ p.1 - D ⟨p.2, k⟩ p.1|) hmem)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total-variation distance from `C` to itself is zero. -/
theorem tvDist_self (C : COPEMatrix) : C.tvDist C.entry = 0 := by
  refine le_antisymm ?_ (C.tvDist_nonneg C.entry)
  unfold tvDist
  exact Finset.sup'_le _ _ fun _ _ => by simp

/-- The noncontextual deviation `d_NC(C)` is always nonnegative. -/
theorem dNC_nonneg (C : COPEMatrix) : 0 ≤ C.dNC := by
  unfold dNC
  rcases C.noncontextualClass_nonempty with ⟨D0, hD0⟩
  exact le_csInf ⟨C.tvDist D0, D0, hD0, rfl⟩ fun t ht => by
    rcases ht with ⟨D, _, rfl⟩
    exact C.tvDist_nonneg D

/-- If `C` lies in its own noncontextual class `𝒩_C`, then `d_NC(C) = 0`. -/
theorem dNC_eq_zero_of_mem (C : COPEMatrix) (h : C.entry ∈ C.NoncontextualClass) :
    C.dNC = 0 := by
  refine le_antisymm ?_ C.dNC_nonneg
  unfold dNC
  have hbdd : BddBelow {t : ℝ | ∃ D ∈ C.NoncontextualClass, t = C.tvDist D} :=
    ⟨0, fun t ⟨D, _, ht⟩ => ht ▸ C.tvDist_nonneg D⟩
  exact (csInf_le hbdd ⟨C.entry, h, rfl⟩).trans_eq C.tvDist_self

/-- Lower-bound principle for `d_NC(C)`: any uniform lower bound on `C.tvDist D` over `D ∈ 𝒩_C`
bounds `C.dNC` from below. -/
theorem le_dNC (C : COPEMatrix) {b : ℝ}
    (hb : ∀ D ∈ C.NoncontextualClass, b ≤ C.tvDist D) : b ≤ C.dNC := by
  unfold dNC
  rcases C.noncontextualClass_nonempty with ⟨D0, hD0⟩
  exact le_csInf ⟨C.tvDist D0, D0, hD0, rfl⟩ fun t ⟨D, hD, ht⟩ => ht ▸ hb D hD

/-- For a binary-outcome COPE matrix (`∀ x, C.o x = 2`) and any outcome-normalised matrix `D`,
the total-variation distance `C.tvDist D` equals the maximum over `(j, x)` of the single-outcome
absolute difference `|C_{(0,x), j} - D_{(0,x), j}|`. -/
theorem tvDist_binary_eq (C : COPEMatrix) (hbin : ∀ x, C.o x = 2)
    {D : C.RowIdx → Fin C.nP → ℝ}
    (hD : ∀ x j, ∑ k : Fin (C.o x), D ⟨x, k⟩ j = 1) :
    C.tvDist D = Finset.sup' (Finset.univ : Finset (Fin C.nP × Fin C.nM))
      ⟨(⟨0, C.hnP⟩, ⟨0, C.hnM⟩), Finset.mem_univ _⟩
      (fun p => |C.entry ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1 -
                 D ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1|) := by
  unfold tvDist
  refine Finset.sup'_congr _ rfl fun p _ => ?_
  have hsum_eq : ∀ f : Fin (C.o p.2) → ℝ,
      ∑ k : Fin (C.o p.2), f k =
        f ⟨0, by rw [hbin p.2]; omega⟩ + f ⟨1, by rw [hbin p.2]; omega⟩ := fun f => by
    have h1 := Equiv.sum_comp (finCongr (hbin p.2)).symm f
    rw [← h1, Fin.sum_univ_two]
    rfl
  have hCnorm := hsum_eq (fun k => C.entry ⟨p.2, k⟩ p.1)
  rw [C.norm p.2 p.1] at hCnorm
  have hDnorm := hsum_eq (fun k => D ⟨p.2, k⟩ p.1)
  rw [hD p.2 p.1] at hDnorm
  have hdiff1 :
      C.entry ⟨p.2, ⟨1, by rw [hbin p.2]; omega⟩⟩ p.1 -
        D ⟨p.2, ⟨1, by rw [hbin p.2]; omega⟩⟩ p.1 =
        -(C.entry ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1 -
          D ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1) := by
    linarith
  rw [hsum_eq, hdiff1, abs_neg]
  ring

/-- Corollary of `tvDist_binary_eq`: for a binary-outcome COPE matrix and outcome-normalised `D`,
each individual entry difference `|C_{(0,x), j} - D_{(0,x), j}|` is bounded above by `C.tvDist D`. -/
theorem abs_sub_le_tvDist_binary (C : COPEMatrix) (hbin : ∀ x, C.o x = 2)
    {D : C.RowIdx → Fin C.nP → ℝ}
    (hD : ∀ x j, ∑ k : Fin (C.o x), D ⟨x, k⟩ j = 1)
    (j : Fin C.nP) (x : Fin C.nM) :
    |C.entry ⟨x, ⟨0, by rw [hbin x]; omega⟩⟩ j -
      D ⟨x, ⟨0, by rw [hbin x]; omega⟩⟩ j| ≤ C.tvDist D := by
  rw [C.tvDist_binary_eq hbin hD]
  exact Finset.le_sup' (f := fun p : Fin C.nP × Fin C.nM =>
    |C.entry ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1 -
     D ⟨p.2, ⟨0, by rw [hbin p.2]; omega⟩⟩ p.1|) (Finset.mem_univ (j, x))

/-- The preparation operational-equivalence kernel `ker C ⊆ ℝ^{n_P}`. -/
def kerP (C : COPEMatrix) : Submodule ℝ (Fin C.nP → ℝ) :=
  LinearMap.ker C.toMatrix.mulVecLin

/-- The measurement operational-equivalence kernel `ker Cᵀ ⊆ ℝ^{RowIdx}`. -/
def kerM (C : COPEMatrix) : Submodule ℝ (C.RowIdx → ℝ) :=
  LinearMap.ker C.toMatrix.transpose.mulVecLin

/-- Membership in `C.kerP` is equivalent to annihilating every row of `C`. -/
theorem mem_kerP_iff (C : COPEMatrix) (z : Fin C.nP → ℝ) :
    z ∈ C.kerP ↔ ∀ e, ∑ j, C.entry e j * z j = 0 := by
  rw [kerP, LinearMap.mem_ker, funext_iff]
  rfl

/-- Membership in `C.kerM` is equivalent to annihilating every column of `C`. -/
theorem mem_kerM_iff (C : COPEMatrix) (η : C.RowIdx → ℝ) :
    η ∈ C.kerM ↔ ∀ j, ∑ e, η e * C.entry e j = 0 := by
  rw [kerM, LinearMap.mem_ker, funext_iff]
  constructor
  · intro h j
    have hj : ∑ e, C.entry e j * η e = 0 := h j
    simpa [mul_comm] using hj
  · intro h j
    change ∑ e, C.entry e j * η e = 0
    simpa [mul_comm] using h j

/-- The `ContextualityScenario` canonically associated to a COPE matrix `C`, whose prescribed
preparation equivalences form a basis of `ker C` and whose measurement equivalences form a basis
of `ker Cᵀ`. -/
noncomputable def toScenario (C : COPEMatrix) : ContextualityScenario where
  nP := C.nP
  hnP := C.hnP
  nM := C.nM
  hnM := C.hnM
  o := C.o
  ho := C.ho
  rP := Module.finrank ℝ C.kerP
  eqP := fun r => (Module.finBasis ℝ C.kerP r : Fin C.nP → ℝ)
  heqP := fun r =>
    C.sum_eq_zero_of_ker _ ((C.mem_kerP_iff _).mp (Module.finBasis ℝ C.kerP r).property)
  rM := Module.finrank ℝ C.kerM
  eqM := fun s => (Module.finBasis ℝ C.kerM s : C.RowIdx → ℝ)

/-- Bridge theorem: the noncontextual comparison class `C.NoncontextualClass` coincides (up to
transposing `(e, j) ↔ (j, e)`) with `C.toScenario.NoncontextualSet`. -/
theorem noncontextualClass_eq_scenario_noncontextualSet (C : COPEMatrix)
    (D : C.RowIdx → Fin C.nP → ℝ) :
    D ∈ C.NoncontextualClass ↔ (fun j e => D e j) ∈ C.toScenario.NoncontextualSet := by
  constructor
  · rintro ⟨Λ, R', P', hR0, hR1, hP0, hP1, hkerP, hkerM, hfact⟩
    refine ⟨Λ, fun j l => P' l j, fun l e => R' e l,
      fun j l => hP0 l j,
      fun j => hP1 j,
      fun r l => ?_,
      fun l e => hR0 e l,
      fun l x => hR1 x l,
      fun s l => ?_,
      fun j e => ?_⟩
    · have hr := (C.mem_kerP_iff _).mp (Module.finBasis ℝ C.kerP r).property
      have h0 : ∑ j : Fin C.nP, P' l j * (Module.finBasis ℝ C.kerP r : Fin C.nP → ℝ) j = 0 :=
        hkerP _ hr l
      change ∑ j : Fin C.nP, (Module.finBasis ℝ C.kerP r : Fin C.nP → ℝ) j * P' l j = 0
      simpa [mul_comm] using h0
    · have hs := (C.mem_kerM_iff _).mp (Module.finBasis ℝ C.kerM s).property
      exact hkerM _ hs l
    · simpa [mul_comm] using hfact e j
  · rintro ⟨Λ, μ, ξ, hμ0, hμ1, hμeq, hξ0, hξ1, hξeq, hfact⟩
    refine ⟨Λ, fun e l => ξ l e, fun l j => μ j l,
      fun e l => hξ0 l e,
      fun x l => hξ1 l x,
      fun l j => hμ0 j l,
      fun j => hμ1 j,
      fun z hz l => ?_,
      fun η hη l => ?_,
      fun e j => ?_⟩
    · let bP := Module.finBasis ℝ C.kerP
      let φ : C.kerP →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ j : Fin C.nP, μ j l * (v : Fin C.nP → ℝ) j
          map_add' := fun u v => by
            change ∑ j : Fin C.nP, μ j l * ((u : Fin C.nP → ℝ) j + (v : Fin C.nP → ℝ) j) = _
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            change ∑ j : Fin C.nP, μ j l * (c * (v : Fin C.nP → ℝ) j) =
              c * ∑ j : Fin C.nP, μ j l * (v : Fin C.nP → ℝ) j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      have hφ_zero : φ = 0 := bP.ext fun r => by
        change ∑ j : Fin C.nP, μ j l * (bP r : Fin C.nP → ℝ) j = 0
        have hr : ∑ j : Fin C.nP, (bP r : Fin C.nP → ℝ) j * μ j l = 0 := hμeq r l
        simpa [mul_comm] using hr
      have hmem : z ∈ C.kerP := (C.mem_kerP_iff z).mpr hz
      have h0 : φ ⟨z, hmem⟩ = 0 := by rw [hφ_zero]; rfl
      exact h0
    · let bM := Module.finBasis ℝ C.kerM
      let ψ : C.kerM →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ e : C.RowIdx, (v : C.RowIdx → ℝ) e * ξ l e
          map_add' := fun u v => by
            change ∑ e : C.RowIdx, ((u : C.RowIdx → ℝ) e + (v : C.RowIdx → ℝ) e) * ξ l e = _
            simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            change ∑ e : C.RowIdx, (c * (v : C.RowIdx → ℝ) e) * ξ l e =
              c * ∑ e : C.RowIdx, (v : C.RowIdx → ℝ) e * ξ l e
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring }
      have hψ_zero : ψ = 0 := bM.ext fun s => by
        change ∑ e : C.RowIdx, (bM s : C.RowIdx → ℝ) e * ξ l e = 0
        exact hξeq s l
      have hmem : η ∈ C.kerM := (C.mem_kerM_iff η).mpr hη
      have h0 : ψ ⟨η, hmem⟩ = 0 := by rw [hψ_zero]; rfl
      exact h0
    · simpa [mul_comm] using hfact j e

end COPEMatrix

/-! ## Section 2: Spherical COPE matrix construction -/

private lemma abs_dot_le_one_of_unit {d : ℕ} {u w : Fin d → ℝ}
    (hu : ∑ i, (u i) ^ 2 = 1) (hw : ∑ i, (w i) ^ 2 = 1) :
    |∑ i, u i * w i| ≤ 1 := by
  have hcs : (∑ i : Fin d, u i * w i) ^ 2 ≤ (∑ i : Fin d, (u i) ^ 2) * (∑ i : Fin d, (w i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [hu, hw, mul_one] at hcs
  have h1 : |∑ i : Fin d, u i * w i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simpa [sq_abs] using hcs
  nlinarith [abs_nonneg (∑ i : Fin d, u i * w i)]

/-- Construct the binary-outcome spherical COPE matrix `C^{(d, s)}` from unit preparation vectors
`v : Fin nP → (Fin d → ℝ)`, unit measurement vectors `a : Fin nM → (Fin d → ℝ)`, and noise/visibility
parameter `s ∈ [0, 1]`, with entries `C_{(k,x), j} = (1 + (-1)^k s (a_x · v_j)) / 2`. -/
noncomputable def sphericalCOPE {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : COPEMatrix where
  nP := nP
  hnP := hnP
  nM := nM
  hnM := hnM
  o := fun _ => 2
  ho := fun _ => by norm_num
  entry := fun ⟨x, k⟩ j =>
    if k.val = 0 then (1 + s * ∑ i, a x i * v j i) / 2
    else (1 - s * ∑ i, a x i * v j i) / 2
  nonneg := fun ⟨x, k⟩ j => by
    dsimp only
    have habs : |∑ i, a x i * v j i| ≤ 1 := abs_dot_le_one_of_unit (ha x) (hv j)
    have hlo : -1 ≤ ∑ i, a x i * v j i := (abs_le.mp habs).1
    have hhi : ∑ i, a x i * v j i ≤ 1 := (abs_le.mp habs).2
    split_ifs
    · nlinarith
    · nlinarith
  norm := fun x j => by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    ring

/-! ## Section 3: Rank characterisation and fragment rank criterion -/

private noncomputable def sphericalAM {d nM : ℕ} (a : Fin nM → (Fin d → ℝ)) :
    Matrix (Σ _ : Fin nM, Fin 2) (Option (Fin d)) ℝ
  | ⟨_, _⟩, none => 1 / 2
  | ⟨x, k⟩, some i => if k.val = 0 then a x i / 2 else -(a x i) / 2

private noncomputable def sphericalEP {d nP : ℕ} (v : Fin nP → (Fin d → ℝ)) (s : ℝ) :
    Matrix (Option (Fin d)) (Fin nP) ℝ
  | none, _ => 1
  | some i, j => s * v j i

private lemma sphericalCOPE_toMatrix_eq_mul {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (sphericalCOPE hnP hnM v hv a ha s hs0 hs1).toMatrix =
      sphericalAM a * sphericalEP v s := by
  ext ⟨x, k⟩ j
  change (if k.val = 0 then (1 + s * ∑ i, a x i * v j i) / 2
          else (1 - s * ∑ i, a x i * v j i) / 2) =
    ∑ r : Option (Fin d), sphericalAM a ⟨x, k⟩ r * sphericalEP v s r j
  rw [Fintype.sum_option]
  simp only [sphericalAM, sphericalEP, mul_one]
  split_ifs
  · have : ∑ i : Fin d, a x i / 2 * (s * v j i) = (s * ∑ i : Fin d, a x i * v j i) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  · have : ∑ i : Fin d, -(a x i) / 2 * (s * v j i) = -(s * ∑ i : Fin d, a x i * v j i) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

private lemma span_range_eq_top_iff_orth {d n : ℕ} (u : Fin n → (Fin d → ℝ)) :
    Submodule.span ℝ (Set.range u) = ⊤ ↔
      ∀ w : Fin d → ℝ, (∀ j, ∑ i, u j i * w i = 0) → w = 0 := by
  constructor
  · intro hspan w hw
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ i, y i * w i
        map_add' := fun y₁ y₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hle : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr fun y ⟨j, hj⟩ => by
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← hj]
        exact hw j
    rw [hspan, top_le_iff] at hle
    have hw_ker : φ w = 0 := by
      rw [← LinearMap.mem_ker, hle]
      trivial
    have hsq : ∑ i : Fin d, (w i) ^ 2 = 0 := by
      simpa [φ, sq] using hw_ker
    ext i
    have hi : (w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (w k)).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro horth
    by_contra hne
    have hlt : Submodule.span ℝ (Set.range u) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := (Submodule.span ℝ (Set.range u)).exists_le_ker_of_lt_top hlt
    let w : Fin d → ℝ := fun i => φ (Pi.single i 1)
    have hφ_eval : ∀ y : Fin d → ℝ, φ y = ∑ i, y i * w i := fun y => by
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [w]
    have hw0 : w = 0 := horth w fun j => by
      rw [← hφ_eval]
      exact hφ_ker (Submodule.subset_span ⟨j, rfl⟩)
    apply hφ_ne
    apply LinearMap.ext
    intro y
    rw [hφ_eval, hw0]
    simp

private lemma sphericalAM_injective_iff {d nM : ℕ} (hnM : 0 < nM) (a : Fin nM → (Fin d → ℝ)) :
    Function.Injective (sphericalAM a).mulVecLin ↔ Submodule.span ℝ (Set.range a) = ⊤ := by
  rw [span_range_eq_top_iff_orth, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hker w hw
    let z : Option (Fin d) → ℝ
      | none => 0
      | some i => w i
    have hz : z ∈ LinearMap.ker (sphericalAM a).mulVecLin := by
      rw [LinearMap.mem_ker]
      ext ⟨x, k⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_option,
        sphericalAM, z, mul_zero, zero_add, Pi.zero_apply]
      split_ifs
      · have : ∑ i : Fin d, a x i / 2 * w i = (∑ i : Fin d, a x i * w i) / 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hw x, zero_div]
      · have : ∑ i : Fin d, -(a x i) / 2 * w i = -(∑ i : Fin d, a x i * w i) / 2 := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hw x]; ring
    have hz0 := hker z hz
    ext i
    exact congrFun hz0 (some i)
  · intro horth z hz
    rw [LinearMap.mem_ker] at hz
    have heval : ∀ (x : Fin nM) (k : Fin 2),
        ((sphericalAM a).mulVec z) ⟨x, k⟩ = 0 := fun x k => by
      simpa [Matrix.mulVecLin_apply] using congrFun hz ⟨x, k⟩
    have h0 : ∀ x : Fin nM, z none / 2 + (∑ i : Fin d, a x i * z (some i)) / 2 = 0 := fun x => by
      have h := heval x 0
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, sphericalAM, Fin.val_zero,
        ↓reduceIte] at h
      have hsum : ∑ i : Fin d, a x i / 2 * z (some i) =
          (∑ i : Fin d, a x i * z (some i)) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h1 : ∀ x : Fin nM, z none / 2 - (∑ i : Fin d, a x i * z (some i)) / 2 = 0 := fun x => by
      have h := heval x 1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, sphericalAM, Fin.val_one,
        one_ne_zero, ↓reduceIte] at h
      have hsum : ∑ i : Fin d, -(a x i) / 2 * z (some i) =
          -(∑ i : Fin d, a x i * z (some i)) / 2 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hnone : z none = 0 := by
      have ha0 := h0 ⟨0, hnM⟩
      have ha1 := h1 ⟨0, hnM⟩
      linarith
    have hsome : (fun i => z (some i)) = 0 := horth (fun i => z (some i)) fun x => by
      have ha0 := h0 x
      linarith
    ext r
    cases r with
    | none => exact hnone
    | some i => exact congrFun hsome i

private lemma sphericalEP_transpose_injective_iff {d nP : ℕ}
    (v : Fin nP → (Fin d → ℝ)) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (sphericalEP v s)ᵀ.mulVecLin ↔
      ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hker c₀ b hcb
    let w : Option (Fin d) → ℝ
      | none => c₀
      | some i => b i / s
    have hw : w ∈ LinearMap.ker (sphericalEP v s)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_option, sphericalEP, w, one_mul, Pi.zero_apply]
      have hsum : ∑ i : Fin d, s * v j i * (b i / s) = ∑ i : Fin d, b i * v j i :=
        Finset.sum_congr rfl fun i _ => by field_simp
      rw [hsum]
      exact hcb j
    have hw0 := hker w hw
    refine ⟨congrFun hw0 none, ?_⟩
    ext i
    have hi : b i / s = 0 := congrFun hw0 (some i)
    exact (div_eq_zero_iff.mp hi).resolve_right hs
  · intro haff w hw
    rw [LinearMap.mem_ker] at hw
    have hcb : ∀ j, w none + ∑ i : Fin d, (s * w (some i)) * v j i = 0 := fun j => by
      have hj := congrFun hw j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_option, sphericalEP, one_mul, Pi.zero_apply] at hj
      have hsum : ∑ i : Fin d, (s * w (some i)) * v j i =
          ∑ i : Fin d, s * v j i * w (some i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      exact hj
    obtain ⟨hnone, hb⟩ := haff (w none) (fun i => s * w (some i)) hcb
    ext r
    cases r with
    | none => exact hnone
    | some i =>
      have hi : s * w (some i) = 0 := congrFun hb i
      exact (mul_eq_zero.mp hi).resolve_left hs

private lemma matrix_rank_eq_card_iff_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    A.rank = Fintype.card n ↔ Function.Injective A.mulVecLin := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hcard : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi ℝ
  rw [hcard] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n ↔ _
  omega

private lemma matrix_rank_eq_card_iff_surjective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (E : Matrix m n ℝ) :
    E.rank = Fintype.card m ↔ Function.Surjective E.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  change Module.finrank ℝ (LinearMap.range E.mulVecLin) = Fintype.card m ↔ _
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_pi ℝ).symm)
  · intro h
    rw [h, finrank_top, Module.finrank_pi ℝ]

private lemma matrix_mul_rank_eq_card_iff {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℝ) (E : Matrix k n ℝ) :
    (A * E).rank = Fintype.card k ↔
      Function.Injective A.mulVecLin ∧ Function.Surjective E.mulVecLin := by
  constructor
  · intro hr
    have hA_le : A.rank ≤ Fintype.card k := by
      have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_pi ℝ] at this
      change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ Fintype.card k
      omega
    have hE_le : E.rank ≤ Fintype.card k := by
      have := Submodule.finrank_le (LinearMap.range E.mulVecLin)
      rw [Module.finrank_pi ℝ] at this
      exact this
    have hA_ge : Fintype.card k ≤ A.rank := hr ▸ Matrix.rank_mul_le_left A E
    have hE_ge : Fintype.card k ≤ E.rank := hr ▸ Matrix.rank_mul_le_right A E
    exact ⟨(matrix_rank_eq_card_iff_injective A).mp (le_antisymm hA_le hA_ge),
      (matrix_rank_eq_card_iff_surjective E).mp (le_antisymm hE_le hE_ge)⟩
  · rintro ⟨hA, hE⟩
    have hrange : LinearMap.range (A * E).mulVecLin = LinearMap.range A.mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hE,
        Submodule.map_top]
    change Module.finrank ℝ (LinearMap.range (A * E).mulVecLin) = Fintype.card k
    rw [hrange]
    exact (matrix_rank_eq_card_iff_injective A).mpr hA

/-- Exact rank criterion for `sphericalCOPE`: when `0 < s`, the spherical COPE matrix has rank
`d + 1` if and only if the preparations `v` affinely span `ℝ^d` and the measurement vectors `a`
linearly span `ℝ^d`. -/
theorem sphericalCOPE_rank_iff {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).rank = d + 1 ↔
      (∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0) ∧
      Submodule.span ℝ (Set.range a) = ⊤ := by
  have hcard : Fintype.card (Option (Fin d)) = d + 1 := by simp
  rw [COPEMatrix.rank, sphericalCOPE_toMatrix_eq_mul, ← hcard]
  change (sphericalAM a * sphericalEP v s).rank = Fintype.card (Option (Fin d)) ↔ _
  rw [matrix_mul_rank_eq_card_iff, sphericalAM_injective_iff hnM a]
  have hE_iff : Function.Surjective (sphericalEP v s).mulVecLin ↔
      ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0 := by
    rw [← matrix_rank_eq_card_iff_surjective, ← Matrix.rank_transpose,
      matrix_rank_eq_card_iff_injective, sphericalEP_transpose_injective_iff v (ne_of_gt hs0)]
  rw [hE_iff, and_comm]

/-- If `0 < s`, `a` linearly spans `ℝ^d`, and `v` affinely spans `ℝ^d`, then the spherical COPE
matrix has rank `d + 1`. -/
theorem sphericalCOPE_rank_eq_succ {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hspanA : Submodule.span ℝ (Set.range a) = ⊤)
    (haffV : ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0) :
    (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).rank = d + 1 :=
  (sphericalCOPE_rank_iff hnP hnM v hv a ha s hs0 hs1).mpr ⟨haffV, hspanA⟩

/-- A fragment of a spherical COPE matrix is itself the spherical COPE matrix on the selected
preparations `v ∘ F.selP` and measurements `a ∘ F.selM`. -/
theorem sphericalCOPE_fragment_eq {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (F : (sphericalCOPE hnP hnM v hv a ha s hs0 hs1).Fragment) :
    (sphericalCOPE hnP hnM v hv a ha s hs0 hs1).fragment F =
      sphericalCOPE F.hkP F.hkM (fun j => v (F.selP j)) (fun j => hv (F.selP j))
        (fun x => a (F.selM x)) (fun x => ha (F.selM x)) s hs0 hs1 :=
  rfl

/-- Fragment rank criterion (Lemma 1 of `problems/problem43/proof.md`): for `0 < s`, a fragment `F` of
`sphericalCOPE` has rank `d + 1` if and only if `{v (F.selP j)}` affinely spans `ℝ^d` and
`{a (F.selM x)}` linearly spans `ℝ^d`. -/
theorem sphericalCOPE_fragment_rank_iff {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (F : (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).Fragment) :
    ((sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).fragment F).rank = d + 1 ↔
      (∀ c₀ : ℝ, ∀ b : Fin d → ℝ,
        (∀ j, c₀ + ∑ i, b i * v (F.selP j) i = 0) → c₀ = 0 ∧ b = 0) ∧
      Submodule.span ℝ (Set.range (fun x => a (F.selM x))) = ⊤ := by
  rw [sphericalCOPE_fragment_eq]
  exact sphericalCOPE_rank_iff F.hkP F.hkM _ _ _ _ s hs0 hs1

/-- Any rank-`(d + 1)` fragment of `sphericalCOPE` (`0 < s`) has both preparation vectors and
measurement vectors linearly spanning `ℝ^d`. -/
theorem sphericalCOPE_fragment_prep_span {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (F : (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).Fragment)
    (hrank : ((sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).fragment F).rank = d + 1) :
    Submodule.span ℝ (Set.range (fun j => v (F.selP j))) = ⊤ ∧
    Submodule.span ℝ (Set.range (fun x => a (F.selM x))) = ⊤ := by
  obtain ⟨haffV, hspanA⟩ := (sphericalCOPE_fragment_rank_iff hnP hnM v hv a ha s hs0 hs1 F).mp hrank
  refine ⟨(span_range_eq_top_iff_orth _).mpr fun w hw => ?_, hspanA⟩
  exact (haffV 0 w fun j => by simpa [mul_comm] using hw j).2

/-! ## Section 4: Global noncontextual deviation lower bound (Lemma 2) -/

/-- Factoring a linear functional `ψ` through a surjective linear map `f` whenever `ker f ≤ ker ψ`. -/
private lemma exists_linearMap_comp_eq_of_ker_le {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) (ψ : V →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker f ≤ LinearMap.ker ψ) :
    ∃ φ : W →ₗ[ℝ] ℝ, φ.comp f = ψ := by
  refine ⟨(LinearMap.ker f).liftQ ψ hker ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap, ?_⟩
  ext x
  simp [LinearMap.quotKerEquivOfSurjective_symm_apply]

/-- Global distance lower bound (Lemma 2 of `problems/problem43/proof.md`): if `v` and `a` are unit-sphere
`(1/4)`-nets containing the coordinate basis `{±e_i}` (for `v`) and `{e_i}` (for `a`), then the
spherical COPE matrix `C` has rank `d + 1` and satisfies `d_NC(C) ≥ s / 2 - 512 / (961 * d)`. -/
theorem sphericalCOPE_dNC_lower {d nP nM : ℕ} (hd : 0 < d) (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hv_pos : ∀ i : Fin d, ∃ j, v j = Pi.single i 1)
    (hv_neg : ∀ i : Fin d, ∃ j, v j = -Pi.single i 1)
    (ha_pos : ∀ i : Fin d, ∃ x, a x = Pi.single i 1)
    (hv_net : ∀ u : Fin d → ℝ, (∑ i, (u i) ^ 2 = 1) →
      ∃ j, ∑ i, (u i - v j i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2)
    (ha_net : ∀ u : Fin d → ℝ, (∑ i, (u i) ^ 2 = 1) →
      ∃ x, ∑ i, (u i - a x i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 ∨
           ∑ i, (u i + a x i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2) :
    let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
    C.rank = d + 1 ∧ s / 2 - 512 / (961 * (d : ℝ)) ≤ C.dNC := by
  intro C
  -- Step 1: `a` linearly spans `ℝ^d` and `v` affinely spans `ℝ^d`, so `C.rank = d + 1`.
  have hspanA : Submodule.span ℝ (Set.range a) = ⊤ :=
    (span_range_eq_top_iff_orth a).mpr fun w hw => by
      ext i
      obtain ⟨x, hx⟩ := ha_pos i
      have h := hw x
      rw [hx] at h
      simpa [Pi.single_apply] using h
  have haffV : ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0 := by
    intro c₀ b hcb
    have hpm : ∀ i : Fin d, c₀ + b i = 0 ∧ c₀ - b i = 0 := fun i => by
      obtain ⟨jp, hjp⟩ := hv_pos i
      obtain ⟨jm, hjm⟩ := hv_neg i
      have hp := hcb jp
      have hm := hcb jm
      rw [hjp] at hp
      rw [hjm] at hm
      simp [Pi.single_apply] at hp hm
      exact ⟨hp, by linarith⟩
    have hc0 : c₀ = 0 := by
      obtain ⟨hp, hm⟩ := hpm ⟨0, hd⟩
      linarith
    refine ⟨hc0, ?_⟩
    ext i
    rw [Pi.zero_apply]
    obtain ⟨hp, _⟩ := hpm i
    linarith
  have hrank : C.rank = d + 1 :=
    sphericalCOPE_rank_eq_succ hnP hnM v hv a ha s hs0 hs1 hspanA haffV
  refine ⟨hrank, C.le_dNC fun D hD => ?_⟩
  -- Step 2: Factor `P'` through `E_P` and `R'` through `A_M`.
  have hD_norm : ∀ x j, ∑ k : Fin (C.o x), D ⟨x, k⟩ j = 1 :=
    C.sum_eq_one_of_mem_noncontextualClass hD
  rcases hD with ⟨Λ, R', P', hR0, hR1, hP0, hP1, hkerP, hkerM, hfact⟩
  have hAM_inj : Function.Injective (sphericalAM a).mulVecLin :=
    (sphericalAM_injective_iff hnM a).mpr hspanA
  have hEP_surj : Function.Surjective (sphericalEP v s).mulVecLin := by
    rw [← matrix_rank_eq_card_iff_surjective, ← Matrix.rank_transpose,
      matrix_rank_eq_card_iff_injective]
    exact (sphericalEP_transpose_injective_iff v (ne_of_gt hs0)).mpr haffV
  have hAMt_surj : Function.Surjective (sphericalAM a)ᵀ.mulVecLin := by
    rw [← matrix_rank_eq_card_iff_surjective, Matrix.rank_transpose,
      matrix_rank_eq_card_iff_injective]
    exact hAM_inj
  have hCmat : C.toMatrix = sphericalAM a * sphericalEP v s :=
    sphericalCOPE_toMatrix_eq_mul hnP hnM v hv a ha s (le_of_lt hs0) hs1
  -- Factor each row `l` of `P'` as `P' l j = p l + s * (ut l · v j)`.
  have hP_repr : ∀ l : Fin Λ, ∃ (pl : ℝ) (ul : Fin d → ℝ),
      ∀ j : Fin nP, P' l j = pl + s * ∑ i, ul i * v j i := fun l => by
    let ψ : (Fin nP → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ j : Fin nP, P' l j * z j
        map_add' := fun z₁ z₂ => by
          change ∑ j : Fin nP, P' l j * (z₁ j + z₂ j) = _
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          change ∑ j : Fin nP, P' l j * (c * z j) = c * ∑ j : Fin nP, P' l j * z j
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    have hker : LinearMap.ker (sphericalEP v s).mulVecLin ≤ LinearMap.ker ψ := fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      have hCz : ∀ e, ∑ j, C.entry e j * z j = 0 := fun e => by
        have hmul : (sphericalAM a * sphericalEP v s).mulVec z = 0 := by
          rw [← Matrix.mulVec_mulVec, show (sphericalEP v s).mulVec z = 0 from hz,
            Matrix.mulVec_zero]
        have hmulC : C.toMatrix.mulVec z = 0 := by rw [hCmat]; exact hmul
        simpa [COPEMatrix.toMatrix, Matrix.mulVec, dotProduct] using congrFun hmulC e
      exact hkerP z hCz l
    obtain ⟨φ, hφ⟩ := exists_linearMap_comp_eq_of_ker_le _ hEP_surj ψ hker
    refine ⟨φ (Pi.single none 1), fun i => φ (Pi.single (some i) 1), fun j => ?_⟩
    have h1 : φ ((sphericalEP v s).mulVecLin (Pi.single j 1)) = ψ (Pi.single j 1) := by
      have := congrArg (fun f : (Fin nP → ℝ) →ₗ[ℝ] ℝ => f (Pi.single j 1)) hφ
      simpa using this
    have hψj : ψ (Pi.single j 1) = P' l j := by
      change ∑ j₁ : Fin nP, P' l j₁ * (Pi.single j (1 : ℝ) : Fin nP → ℝ) j₁ = P' l j
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hEPj : (sphericalEP v s).mulVecLin (Pi.single j 1) =
        Pi.single none (1 : ℝ) + ∑ i : Fin d, (s * v j i) • Pi.single (some i) (1 : ℝ) := by
      ext r
      cases r with
      | none =>
        simp [Matrix.mulVec, dotProduct, sphericalEP, Pi.single_apply]
      | some i =>
        simp [Matrix.mulVec, dotProduct, sphericalEP, Pi.single_apply]
    rw [hψj, hEPj, map_add, map_sum] at h1
    rw [← h1]
    have hsum : ∑ i : Fin d, φ ((s * v j i) • Pi.single (some i) (1 : ℝ)) =
        s * ∑ i : Fin d, φ (Pi.single (some i) 1) * v j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    rw [hsum]
  choose p ut hP_eq using hP_repr
  -- Factor each column `l` of `R'` as `R' ⟨x, k⟩ l = (1 + (-1)^k (a x · w l)) / 2`.
  have hR_repr : ∀ l : Fin Λ, ∃ wl : Fin d → ℝ,
      (∀ x : Fin nM, R' ⟨x, (0 : Fin 2)⟩ l = (1 + ∑ i, a x i * wl i) / 2) ∧
      (∀ x : Fin nM, R' ⟨x, (1 : Fin 2)⟩ l = (1 - ∑ i, a x i * wl i) / 2) := fun l => by
    let χ : ((Σ _ : Fin nM, Fin 2) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun η => ∑ e : (Σ _ : Fin nM, Fin 2), η e * R' e l
        map_add' := fun η₁ η₂ => by
          change ∑ e : (Σ _ : Fin nM, Fin 2), (η₁ e + η₂ e) * R' e l = _
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c η => by
          change ∑ e : (Σ _ : Fin nM, Fin 2), (c * η e) * R' e l =
            c * ∑ e : (Σ _ : Fin nM, Fin 2), η e * R' e l
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring }
    have hker : LinearMap.ker (sphericalAM a)ᵀ.mulVecLin ≤ LinearMap.ker χ := fun η hη => by
      rw [LinearMap.mem_ker] at hη ⊢
      have hCη : ∀ j, ∑ e, η e * C.entry e j = 0 := fun j => by
        have hmul : (sphericalAM a * sphericalEP v s)ᵀ.mulVec η = 0 := by
          rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
            show (sphericalAM a)ᵀ.mulVec η = 0 from hη, Matrix.mulVec_zero]
        have hmulC : C.toMatrixᵀ.mulVec η = 0 := by rw [hCmat]; exact hmul
        have hj : ∑ e : C.RowIdx, C.entry e j * η e = 0 := congrFun hmulC j
        change ∑ e : C.RowIdx, η e * C.entry e j = 0
        simpa [mul_comm] using hj
      exact hkerM η hCη l
    obtain ⟨θ, hθ⟩ := exists_linearMap_comp_eq_of_ker_le _ hAMt_surj χ hker
    let r0 : ℝ := θ (Pi.single none 1)
    let wl : Fin d → ℝ := fun i => θ (Pi.single (some i) 1)
    have hR0_eval : ∀ x : Fin nM,
        R' ⟨x, (0 : Fin 2)⟩ l = r0 / 2 + (∑ i, a x i * wl i) / 2 := fun x => by
      let e0 : (Σ _ : Fin nM, Fin 2) := ⟨x, 0⟩
      have h1 : θ ((sphericalAM a)ᵀ.mulVecLin (Pi.single e0 1)) = χ (Pi.single e0 1) := by
        have := congrArg (fun f : ((Σ _ : Fin nM, Fin 2) → ℝ) →ₗ[ℝ] ℝ => f (Pi.single e0 1)) hθ
        simpa using this
      have hχ : χ (Pi.single e0 1) = R' e0 l := by
        change ∑ e : (Σ _ : Fin nM, Fin 2),
          (Pi.single e0 (1 : ℝ) : (Σ _ : Fin nM, Fin 2) → ℝ) e * R' e l = R' e0 l
        rw [Finset.sum_eq_single e0]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ e0) h
      have hAMe : (sphericalAM a)ᵀ.mulVecLin (Pi.single e0 1) =
          (1 / 2 : ℝ) • Pi.single none (1 : ℝ) +
          ∑ i : Fin d, (a x i / 2) • Pi.single (some i) (1 : ℝ) := by
        ext r
        cases r with
        | none => simp [sphericalAM, e0]
        | some i => simp [sphericalAM, Pi.single_apply, e0]
      rw [hχ, hAMe, map_add, map_smul, map_sum] at h1
      change R' e0 l = _
      rw [← h1]
      have hsum : ∑ i : Fin d, θ ((a x i / 2) • Pi.single (some i) (1 : ℝ)) =
          (∑ i : Fin d, a x i * wl i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
      rw [hsum, smul_eq_mul]
      ring
    have hR1_eval : ∀ x : Fin nM,
        R' ⟨x, (1 : Fin 2)⟩ l = r0 / 2 - (∑ i, a x i * wl i) / 2 := fun x => by
      let e1 : (Σ _ : Fin nM, Fin 2) := ⟨x, 1⟩
      have h1 : θ ((sphericalAM a)ᵀ.mulVecLin (Pi.single e1 1)) = χ (Pi.single e1 1) := by
        have := congrArg (fun f : ((Σ _ : Fin nM, Fin 2) → ℝ) →ₗ[ℝ] ℝ => f (Pi.single e1 1)) hθ
        simpa using this
      have hχ : χ (Pi.single e1 1) = R' e1 l := by
        change ∑ e : (Σ _ : Fin nM, Fin 2),
          (Pi.single e1 (1 : ℝ) : (Σ _ : Fin nM, Fin 2) → ℝ) e * R' e l = R' e1 l
        rw [Finset.sum_eq_single e1]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ e1) h
      have hAMe : (sphericalAM a)ᵀ.mulVecLin (Pi.single e1 1) =
          (1 / 2 : ℝ) • Pi.single none (1 : ℝ) +
          ∑ i : Fin d, (-(a x i) / 2) • Pi.single (some i) (1 : ℝ) := by
        ext r
        cases r with
        | none => simp [sphericalAM, e1]
        | some i => simp [sphericalAM, Pi.single_apply, e1]
      rw [hχ, hAMe, map_add, map_smul, map_sum] at h1
      change R' e1 l = _
      rw [← h1]
      have hsum : ∑ i : Fin d, θ ((-(a x i) / 2) • Pi.single (some i) (1 : ℝ)) =
          -(∑ i : Fin d, a x i * wl i) / 2 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
      rw [hsum, smul_eq_mul]
      ring
    have hr0 : r0 = 1 := by
      let x0 : Fin nM := ⟨0, hnM⟩
      have ha0 := hR0_eval x0
      have ha1 := hR1_eval x0
      have hnorm : R' ⟨x0, (0 : Fin 2)⟩ l + R' ⟨x0, (1 : Fin 2)⟩ l = 1 := by
        have h := hR1 x0 l
        change ∑ k : Fin 2, R' ⟨x0, k⟩ l = 1 at h
        simpa [Fin.sum_univ_two] using h
      linarith
    refine ⟨wl, fun x => ?_, fun x => ?_⟩
    · rw [hR0_eval x, hr0]; ring
    · rw [hR1_eval x, hr0]; ring
  choose w hw0 hw1 using hR_repr
  -- Step 3: Nonnegativity & normalisation of `p`, zero sum of `ut`, and norm bounds on `ut`, `w`.
  have hp_nonneg : ∀ l : Fin Λ, 0 ≤ p l := fun l => by
    obtain ⟨jp, hjp⟩ := hv_pos ⟨0, hd⟩
    obtain ⟨jm, hjm⟩ := hv_neg ⟨0, hd⟩
    have h1 := hP0 l jp
    have h2 := hP0 l jm
    rw [hP_eq l jp, hjp] at h1
    rw [hP_eq l jm, hjm] at h2
    simp [Pi.single_apply] at h1 h2
    linarith
  have hp_sum_u_sum : (∑ l : Fin Λ, p l = 1) ∧ (∀ i : Fin d, ∑ l : Fin Λ, ut l i = 0) := by
    have hcb : ∀ j : Fin nP,
        ((∑ l : Fin Λ, p l) - 1) + ∑ i : Fin d, (s * ∑ l : Fin Λ, ut l i) * v j i = 0 := by
      intro j
      have h1 := hP1 j
      simp_rw [hP_eq] at h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at h1
      have h2 : s * ∑ i : Fin d, ∑ l : Fin Λ, ut l i * v j i =
          ∑ i : Fin d, (s * ∑ l : Fin Λ, ut l i) * v j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; ring
      linarith
    obtain ⟨h1, h2⟩ := haffV _ _ hcb
    refine ⟨by linarith, fun i => ?_⟩
    have hi : s * ∑ l : Fin Λ, ut l i = 0 := congrFun h2 i
    exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hs0)
  have hu_bound : ∀ l : Fin Λ,
      Real.sqrt (∑ i : Fin d, (ut l i) ^ 2) ≤ 32 / (31 * s) * p l := fun l => by
    set N := Real.sqrt (∑ i : Fin d, (ut l i) ^ 2)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    by_cases hNzero : N = 0
    · rw [hNzero]
      exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) (hp_nonneg l)
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNzero)
      have hNsq : N ^ 2 = ∑ i : Fin d, (ut l i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      let u : Fin d → ℝ := fun i => -(ut l i) / N
      have hu_unit : ∑ i : Fin d, (u i) ^ 2 = 1 := by
        have h1 : ∑ i : Fin d, (u i) ^ 2 = (∑ i : Fin d, (ut l i) ^ 2) / N ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by simp only [u]; ring
        rw [h1, ← hNsq, div_self (pow_ne_zero 2 hNzero)]
      obtain ⟨j, hj⟩ := hv_net u hu_unit
      have hexp : ∑ i : Fin d, (u i - v j i) ^ 2 =
          2 - 2 * ∑ i : Fin d, u i * v j i := by
        have h : ∑ i : Fin d, (u i - v j i) ^ 2 =
            ∑ i : Fin d, (u i) ^ 2 - 2 * ∑ i : Fin d, u i * v j i +
              ∑ i : Fin d, (v j i) ^ 2 := by
          have : ∀ i : Fin d, (u i - v j i) ^ 2 =
              (u i) ^ 2 - 2 * (u i * v j i) + (v j i) ^ 2 := fun i => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h, hu_unit, hv j]; ring
      have hdot_u : 31 / 32 ≤ ∑ i : Fin d, u i * v j i := by linarith
      have hdot_rel : ∑ i : Fin d, u i * v j i = -(∑ i : Fin d, ut l i * v j i) / N := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by simp only [u]; ring
      have hdot_ut : ∑ i : Fin d, ut l i * v j i ≤ -(31 / 32) * N := by
        rw [hdot_rel, le_div_iff₀ hNpos] at hdot_u
        linarith
      have hPj : 0 ≤ p l + s * ∑ i : Fin d, ut l i * v j i := by
        rw [← hP_eq l j]; exact hP0 l j
      have h31 : (31 / 32 : ℝ) * s * N ≤ p l := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 31 * s)]
      linarith
  have hw_bound : ∀ l : Fin Λ,
      Real.sqrt (∑ i : Fin d, (w l i) ^ 2) ≤ 32 / 31 := fun l => by
    have hdot_le : ∀ x : Fin nM, |∑ i : Fin d, a x i * w l i| ≤ 1 := fun x => by
      have h0 : 0 ≤ R' ⟨x, (0 : Fin 2)⟩ l := hR0 ⟨x, (0 : Fin 2)⟩ l
      have h1 : 0 ≤ R' ⟨x, (1 : Fin 2)⟩ l := hR0 ⟨x, (1 : Fin 2)⟩ l
      rw [hw0 l x] at h0
      rw [hw1 l x] at h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set M := Real.sqrt (∑ i : Fin d, (w l i) ^ 2)
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    by_cases hMzero : M = 0
    · rw [hMzero]; norm_num
    · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMzero)
      have hMsq : M ^ 2 = ∑ i : Fin d, (w l i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      let u : Fin d → ℝ := fun i => w l i / M
      have hu_unit : ∑ i : Fin d, (u i) ^ 2 = 1 := by
        have h1 : ∑ i : Fin d, (u i) ^ 2 = (∑ i : Fin d, (w l i) ^ 2) / M ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by simp only [u]; ring
        rw [h1, ← hMsq, div_self (pow_ne_zero 2 hMzero)]
      obtain ⟨x, hx⟩ := ha_net u hu_unit
      have habs_u : 31 / 32 ≤ |∑ i : Fin d, a x i * u i| := by
        rcases hx with hx | hx
        · have hexp : ∑ i : Fin d, (u i - a x i) ^ 2 =
              2 - 2 * ∑ i : Fin d, a x i * u i := by
            have h : ∑ i : Fin d, (u i - a x i) ^ 2 =
                ∑ i : Fin d, (u i) ^ 2 - 2 * ∑ i : Fin d, a x i * u i +
                  ∑ i : Fin d, (a x i) ^ 2 := by
              have : ∀ i : Fin d, (u i - a x i) ^ 2 =
                  (u i) ^ 2 - 2 * (a x i * u i) + (a x i) ^ 2 := fun i => by ring
              simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [h, hu_unit, ha x]; ring
          have hge : 31 / 32 ≤ ∑ i : Fin d, a x i * u i := by linarith
          exact hge.trans (le_abs_self _)
        · have hexp : ∑ i : Fin d, (u i + a x i) ^ 2 =
              2 + 2 * ∑ i : Fin d, a x i * u i := by
            have h : ∑ i : Fin d, (u i + a x i) ^ 2 =
                ∑ i : Fin d, (u i) ^ 2 + 2 * ∑ i : Fin d, a x i * u i +
                  ∑ i : Fin d, (a x i) ^ 2 := by
              have : ∀ i : Fin d, (u i + a x i) ^ 2 =
                  (u i) ^ 2 + 2 * (a x i * u i) + (a x i) ^ 2 := fun i => by ring
              simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [h, hu_unit, ha x]; ring
          have hle : ∑ i : Fin d, a x i * u i ≤ -(31 / 32) := by linarith
          have hneg : 31 / 32 ≤ -(∑ i : Fin d, a x i * u i) := by linarith
          exact hneg.trans (neg_le_abs _)
      have hrel : ∑ i : Fin d, a x i * u i = (∑ i : Fin d, a x i * w l i) / M := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by simp only [u]; ring
      rw [hrel, abs_div, abs_of_pos hMpos, le_div_iff₀ hMpos] at habs_u
      have h1 := hdot_le x
      linarith
  -- Step 4: Expand `D_{(0,x), j}`, bound `Tr(L)` via Cauchy-Schwarz, and apply pigeonhole.
  let c0 : Fin d → ℝ := fun i => ∑ l : Fin Λ, p l * w l i
  let L : Fin d → Fin d → ℝ := fun i r => ∑ l : Fin Λ, w l i * ut l r
  have hD_eval : ∀ (x : Fin nM) (j : Fin nP),
      D ⟨x, (0 : Fin 2)⟩ j =
        (1 + ∑ i : Fin d, a x i * c0 i +
          s * ∑ i : Fin d, ∑ r : Fin d, a x i * L i r * v j r) / 2 := by
    intro x j
    have hfx : D ⟨x, (0 : Fin 2)⟩ j = ∑ l : Fin Λ, R' ⟨x, (0 : Fin 2)⟩ l * P' l j :=
      hfact ⟨x, (0 : Fin 2)⟩ j
    rw [hfx]
    simp_rw [hw0, hP_eq]
    have hsplit : ∀ l : Fin Λ,
        (1 + ∑ i : Fin d, a x i * w l i) / 2 * (p l + s * ∑ r : Fin d, ut l r * v j r) =
          (p l + s * ∑ r : Fin d, ut l r * v j r +
            ∑ i : Fin d, a x i * (p l * w l i) +
            s * ∑ i : Fin d, ∑ r : Fin d, a x i * (w l i * ut l r) * v j r) / 2 := fun l => by
      have hA : (∑ i : Fin d, a x i * w l i) * p l = ∑ i : Fin d, a x i * (p l * w l i) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      have hB : (∑ i : Fin d, a x i * w l i) * (s * ∑ r : Fin d, ut l r * v j r) =
          s * ∑ i : Fin d, ∑ r : Fin d, a x i * (w l i * ut l r) * v j r := by
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
    congr 1
    have hterm1 : ∑ l : Fin Λ, p l = 1 := hp_sum_u_sum.1
    have hterm2 : ∑ l : Fin Λ, s * ∑ r : Fin d, ut l r * v j r = 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ r : Fin d, ∑ l : Fin Λ, ut l r * v j r = 0 := fun r => by
        rw [← Finset.sum_mul, hp_sum_u_sum.2 r, zero_mul]
      simp [this]
    have hterm3 : ∑ l : Fin Λ, ∑ i : Fin d, a x i * (p l * w l i) =
        ∑ i : Fin d, a x i * c0 i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by simp only [c0, Finset.mul_sum]
    have hterm4 : ∑ l : Fin Λ, s * ∑ i : Fin d, ∑ r : Fin d, a x i * (w l i * ut l r) * v j r =
        s * ∑ i : Fin d, ∑ r : Fin d, a x i * L i r * v j r := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by
          simp only [L, Finset.mul_sum, Finset.sum_mul]
    rw [hterm1, hterm2, hterm3, hterm4, add_zero]
  have htrace : ∑ i : Fin d, L i i ≤ 1024 / (961 * s) := by
    calc
      ∑ i : Fin d, L i i
          = ∑ l : Fin Λ, ∑ i : Fin d, w l i * ut l i := by
            simp only [L]; rw [Finset.sum_comm]
      _ ≤ ∑ l : Fin Λ, Real.sqrt (∑ i : Fin d, (w l i) ^ 2) *
            Real.sqrt (∑ i : Fin d, (ut l i) ^ 2) :=
            Finset.sum_le_sum fun l _ => Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (w l) (ut l)
      _ ≤ ∑ l : Fin Λ, (32 / 31) * (32 / (31 * s) * p l) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul (hw_bound l) (hu_bound l) (Real.sqrt_nonneg _) (by norm_num)
      _ = (1024 / (961 * s)) * ∑ l : Fin Λ, p l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = 1024 / (961 * s) := by rw [hp_sum_u_sum.1, mul_one]
  -- Pigeonhole: some `i0` satisfies `L i0 i0 ≤ 1024 / (961 * s * d)`.
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpigeon : ∃ i0 : Fin d, L i0 i0 ≤ 1024 / (961 * s * (d : ℝ)) := by
    by_contra h
    push Not at h
    have hsum_gt : ∑ _ : Fin d, (1024 / (961 * s * (d : ℝ))) < ∑ i : Fin d, L i i :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
    have hsimp : (d : ℝ) * (1024 / (961 * s * (d : ℝ))) = 1024 / (961 * s) := by
      field_simp
    linarith
  obtain ⟨i0, hi0⟩ := hpigeon
  obtain ⟨x0, hx0⟩ := ha_pos i0
  obtain ⟨jp, hjp⟩ := hv_pos i0
  obtain ⟨jm, hjm⟩ := hv_neg i0
  -- Evaluate `C` and `D` at `(x0, jp)` and `(x0, jm)`.
  have hCp : C.entry ⟨x0, (0 : Fin 2)⟩ jp = (1 + s) / 2 := by
    simp [C, sphericalCOPE, hx0, hjp, Pi.single_apply]
  have hCm : C.entry ⟨x0, (0 : Fin 2)⟩ jm = (1 - s) / 2 := by
    simp [C, sphericalCOPE, hx0, hjm, Pi.single_apply]
    ring
  have hDp : D ⟨x0, (0 : Fin 2)⟩ jp = (1 + c0 i0 + s * L i0 i0) / 2 := by
    rw [hD_eval x0 jp, hx0, hjp]
    simp [Pi.single_apply]
  have hDm : D ⟨x0, (0 : Fin 2)⟩ jm = (1 + c0 i0 - s * L i0 i0) / 2 := by
    rw [hD_eval x0 jm, hx0, hjm]
    simp [Pi.single_apply]
    ring
  have htv_p : |C.entry ⟨x0, (0 : Fin 2)⟩ jp - D ⟨x0, (0 : Fin 2)⟩ jp| ≤ C.tvDist D :=
    C.abs_sub_le_tvDist_binary (fun _ => rfl) hD_norm jp x0
  have htv_m : |C.entry ⟨x0, (0 : Fin 2)⟩ jm - D ⟨x0, (0 : Fin 2)⟩ jm| ≤ C.tvDist D :=
    C.abs_sub_le_tvDist_binary (fun _ => rfl) hD_norm jm x0
  have hdiff :
      (C.entry ⟨x0, (0 : Fin 2)⟩ jp - D ⟨x0, (0 : Fin 2)⟩ jp) -
      (C.entry ⟨x0, (0 : Fin 2)⟩ jm - D ⟨x0, (0 : Fin 2)⟩ jm) =
      s - s * L i0 i0 := by
    rw [hCp, hCm, hDp, hDm]; ring
  have hsL : s * L i0 i0 ≤ 1024 / (961 * (d : ℝ)) := by
    have hmul : s * L i0 i0 ≤ s * (1024 / (961 * s * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hi0 (le_of_lt hs0)
    have hsimp : s * (1024 / (961 * s * (d : ℝ))) = 1024 / (961 * (d : ℝ)) := by
      field_simp
    linarith
  have htri :
      (C.entry ⟨x0, (0 : Fin 2)⟩ jp - D ⟨x0, (0 : Fin 2)⟩ jp) -
      (C.entry ⟨x0, (0 : Fin 2)⟩ jm - D ⟨x0, (0 : Fin 2)⟩ jm) ≤
      2 * C.tvDist D := by
    have h1 := le_abs_self (C.entry ⟨x0, (0 : Fin 2)⟩ jp - D ⟨x0, (0 : Fin 2)⟩ jp)
    have h2 := neg_le_abs (C.entry ⟨x0, (0 : Fin 2)⟩ jm - D ⟨x0, (0 : Fin 2)⟩ jm)
    linarith
  have hdiv : (1024 : ℝ) / (961 * (d : ℝ)) = 2 * (512 / (961 * (d : ℝ))) := by ring
  linarith

/-! ## Section 5: Controls -/

/-- Control: any COPE matrix whose rank equals its number of preparations `nP` (a tomographic core
with trivial preparation kernel `ker C = {0}`) is automatically noncontextual, with `d_NC(C) = 0`. -/
theorem control_tomographic_core_noncontextual (C : COPEMatrix) (h : C.rank = C.nP) :
    C.entry ∈ C.NoncontextualClass ∧ C.dNC = 0 := by
  have hmem : C.entry ∈ C.NoncontextualClass := by
    have hinj : Function.Injective C.toMatrix.mulVecLin :=
      (matrix_rank_eq_card_iff_injective C.toMatrix).mp (by simpa [COPEMatrix.rank] using h)
    refine ⟨C.nP, C.entry, fun l j => if l = j then (1 : ℝ) else 0,
      C.nonneg, C.norm,
      fun l j => by dsimp only; split_ifs <;> norm_num,
      fun j => by simp,
      fun z hz l => ?_,
      fun η hη l => hη l,
      fun e j => by simp⟩
    have hz_ker : C.toMatrix.mulVecLin z = 0 := by
      ext e
      exact hz e
    have hz0 : z = 0 := hinj (hz_ker.trans (map_zero _).symm)
    simp [hz0]
  exact ⟨hmem, C.dNC_eq_zero_of_mem hmem⟩

/-- Control: when `0 < s`, `v` is injective and linearly spans `ℝ^d`, and `a` has no equal or
antipodal pairs and linearly spans `ℝ^d`, the spherical COPE matrix has pairwise distinct columns
and no two distinct measurements have identical or outcome-swapped rows. -/
theorem control_distinct_sphericalCOPE {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hv_inj : Function.Injective v)
    (ha_dist : ∀ x₁ x₂ : Fin nM, x₁ ≠ x₂ → a x₁ ≠ a x₂ ∧ a x₁ ≠ -a x₂)
    (hspanA : Submodule.span ℝ (Set.range a) = ⊤)
    (hspanV : Submodule.span ℝ (Set.range v) = ⊤) :
    let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
    Function.Injective (fun j e => C.entry e j) ∧
    ∀ x₁ x₂ : Fin nM, x₁ ≠ x₂ →
      (∃ j : Fin nP,
        C.entry ⟨x₁, ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩⟩ j ≠
        C.entry ⟨x₂, ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩⟩ j) ∧
      (∃ j : Fin nP,
        C.entry ⟨x₁, ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩⟩ j ≠
        C.entry ⟨x₂, ⟨1, by dsimp [C, sphericalCOPE]; norm_num⟩⟩ j) := by
  intro C
  refine ⟨?_, ?_⟩
  · intro j₁ j₂ hj
    have hdiff : v j₁ - v j₂ = 0 := (span_range_eq_top_iff_orth a).mp hspanA (v j₁ - v j₂) fun x => by
      have h0 := congrFun hj ⟨x, ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩⟩
      simp only [C, sphericalCOPE, ↓reduceIte] at h0
      have hdot : ∑ i : Fin d, a x i * v j₁ i = ∑ i : Fin d, a x i * v j₂ i := by
        have hmul : s * ∑ i : Fin d, a x i * v j₁ i = s * ∑ i : Fin d, a x i * v j₂ i := by
          linarith
        exact mul_left_cancel₀ (ne_of_gt hs0) hmul
      have : ∑ i : Fin d, a x i * (v j₁ - v j₂) i =
          (∑ i : Fin d, a x i * v j₁ i) - (∑ i : Fin d, a x i * v j₂ i) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    exact hv_inj (sub_eq_zero.mp hdiff)
  · intro x₁ x₂ hne
    obtain ⟨hne_eq, hne_neg⟩ := ha_dist x₁ x₂ hne
    constructor
    · by_contra h
      push Not at h
      have hzero : a x₁ - a x₂ = 0 :=
        (span_range_eq_top_iff_orth v).mp hspanV (a x₁ - a x₂) fun j => by
          have hj := h j
          simp only [C, sphericalCOPE, ↓reduceIte] at hj
          have hmul : s * ∑ i : Fin d, a x₁ i * v j i = s * ∑ i : Fin d, a x₂ i * v j i := by
            linarith
          have hdot := mul_left_cancel₀ (ne_of_gt hs0) hmul
          have : ∑ i : Fin d, v j i * (a x₁ - a x₂) i =
              (∑ i : Fin d, a x₁ i * v j i) - (∑ i : Fin d, a x₂ i * v j i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          linarith
      exact hne_eq (sub_eq_zero.mp hzero)
    · by_contra h
      push Not at h
      have hzero : a x₁ + a x₂ = 0 :=
        (span_range_eq_top_iff_orth v).mp hspanV (a x₁ + a x₂) fun j => by
          have hj := h j
          simp only [C, sphericalCOPE, ↓reduceIte, one_ne_zero] at hj
          have hmul : s * ∑ i : Fin d, a x₁ i * v j i = -(s * ∑ i : Fin d, a x₂ i * v j i) := by
            linarith
          have hdot : ∑ i : Fin d, a x₁ i * v j i = -(∑ i : Fin d, a x₂ i * v j i) :=
            mul_left_cancel₀ (ne_of_gt hs0) (by linarith)
          have : ∑ i : Fin d, v j i * (a x₁ + a x₂) i =
              (∑ i : Fin d, a x₁ i * v j i) + (∑ i : Fin d, a x₂ i * v j i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
          linarith
      exact hne_neg (eq_neg_of_add_eq_zero_left hzero)

/-- For `0 ≤ s ≤ 1 / 2`, every entry of `sphericalCOPE` lies in `[1 / 4, 3 / 4]`. -/
theorem sphericalCOPE_entry_mem_Icc {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    let C := sphericalCOPE hnP hnM v hv a ha s hs0 (by linarith)
    ∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4 := by
  intro C ⟨x, k⟩ j
  have hdot := abs_le.mp (abs_dot_le_one_of_unit (ha x) (hv j))
  have hsdot_hi : s * ∑ i : Fin d, a x i * v j i ≤ 1 / 2 := by nlinarith
  have hsdot_lo : -(1 / 2 : ℝ) ≤ s * ∑ i : Fin d, a x i * v j i := by nlinarith
  simp only [C, sphericalCOPE]
  split_ifs <;> constructor <;> linarith

/-- Under the same distinctness and spanning hypotheses as `control_distinct_sphericalCOPE`,
`sphericalCOPE` satisfies `COPEMatrix.IsExtremalDistinct` (Assumption 3 of `arXiv:2512.10000`):
all preparation columns are pairwise distinct and extreme, no two distinct measurements have
identical rows even up to outcome permutation, and every effect row is extreme (by strict
convexity of the unit sphere `S^{d-1}`). -/
theorem sphericalCOPE_isExtremalDistinct {d nP nM : ℕ} (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hv_inj : Function.Injective v)
    (ha_dist : ∀ x₁ x₂ : Fin nM, x₁ ≠ x₂ → a x₁ ≠ a x₂ ∧ a x₁ ≠ -a x₂)
    (hspanA : Submodule.span ℝ (Set.range a) = ⊤)
    (hspanV : Submodule.span ℝ (Set.range v) = ⊤) :
    (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).IsExtremalDistinct := by
  let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
  obtain ⟨hinj, hmeas⟩ :=
    control_distinct_sphericalCOPE hnP hnM v hv a ha s hs0 hs1 hv_inj ha_dist hspanA hspanV
  refine ⟨hinj, ?_, ?_, ?_⟩
  · intro (j₀ : Fin nP) (w : Fin nP → ℝ) hw_nonneg hw0 hw_sum heq
    have hw_sum' : ∑ j : Fin nP, w j = 1 := hw_sum
    -- Recover the vector identity `v j₀ = ∑ j, w j • v j` via `span (range a) = ⊤`.
    have hv_eq : v j₀ - ∑ j : Fin nP, w j • v j = 0 :=
      (span_range_eq_top_iff_orth a).mp hspanA _ fun x => by
        have h0 := heq ⟨x, ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩⟩
        simp only [sphericalCOPE, ↓reduceIte] at h0
        have hrhs : ∑ j : Fin nP, w j * ((1 + s * ∑ i : Fin d, a x i * v j i) / 2) =
            (1 + s * ∑ i : Fin d, a x i * ∑ j : Fin nP, w j * v j i) / 2 := by
          have h1 : ∀ j : Fin nP,
              w j * ((1 + s * ∑ i : Fin d, a x i * v j i) / 2) =
              w j / 2 + (s / 2) * ∑ i : Fin d, a x i * (w j * v j i) := fun j => by
            have h2 : ∑ i : Fin d, a x i * (w j * v j i) =
                w j * ∑ i : Fin d, a x i * v j i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h2]; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, hw_sum', ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have h3 : ∑ i : Fin d, ∑ j : Fin nP, a x i * (w j * v j i) =
              ∑ i : Fin d, a x i * ∑ j : Fin nP, w j * v j i :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          rw [h3]; ring
        have h0' : (1 + s * ∑ i : Fin d, a x i * v j₀ i) / 2 =
            ∑ j : Fin nP, w j * ((1 + s * ∑ i : Fin d, a x i * v j i) / 2) := h0
        have hmul : s * ∑ i : Fin d, a x i * v j₀ i =
            s * ∑ i : Fin d, a x i * ∑ j : Fin nP, w j * v j i := by
          linarith [h0', hrhs]
        have hdot := mul_left_cancel₀ (ne_of_gt hs0) hmul
        have hsub : ∑ i : Fin d, a x i * (v j₀ - ∑ j : Fin nP, w j • v j) i =
            (∑ i : Fin d, a x i * v j₀ i) -
            (∑ i : Fin d, a x i * ∑ j : Fin nP, w j * v j i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          ring
        linarith
    have hv_coord : ∀ i : Fin d, v j₀ i = ∑ j : Fin nP, w j * v j i := fun i => by
      have hi := congrFun (sub_eq_zero.mp hv_eq) i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    -- Take inner product with `v j₀`: `1 = ∑ j, w j * (v j₀ · v j)`.
    have hdot_sum : ∑ j : Fin nP, w j * ∑ i : Fin d, v j₀ i * v j i = 1 := by
      have h1 : ∑ i : Fin d, v j₀ i * (∑ j : Fin nP, w j * v j i) = 1 := by
        calc ∑ i : Fin d, v j₀ i * (∑ j : Fin nP, w j * v j i)
            = ∑ i : Fin d, (v j₀ i) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [← hv_coord i, sq]
          _ = 1 := hv j₀
      rw [← h1]
      calc ∑ j : Fin nP, w j * ∑ i : Fin d, v j₀ i * v j i
          = ∑ j : Fin nP, ∑ i : Fin d, w j * (v j₀ i * v j i) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin d, ∑ j : Fin nP, w j * (v j₀ i * v j i) := Finset.sum_comm
        _ = ∑ i : Fin d, v j₀ i * ∑ j : Fin nP, w j * v j i :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    -- For every `j ≠ j₀`, `v j₀ · v j < 1`; since `w j₀ = 0` and `∑ w = 1`, some `w j₁ > 0`.
    have hdot_le : ∀ j : Fin nP, ∑ i : Fin d, v j₀ i * v j i ≤ 1 := fun j =>
      (abs_le.mp (abs_dot_le_one_of_unit (hv j₀) (hv j))).2
    have hdot_lt : ∀ j : Fin nP, j ≠ j₀ → ∑ i : Fin d, v j₀ i * v j i < 1 := fun j hne => by
      have hv_ne : v j₀ ≠ v j := fun h => hne (hv_inj h.symm)
      have hex : ∃ i : Fin d, v j₀ i ≠ v j i := by
        by_contra hall
        push Not at hall
        exact hv_ne (funext hall)
      obtain ⟨i₁, hi₁⟩ := hex
      have hsq_pos : 0 < ∑ i : Fin d, (v j₀ i - v j i) ^ 2 := by
        have h1 : 0 < (v j₀ i₁ - v j i₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₁)
        have h2 : (v j₀ i₁ - v j i₁) ^ 2 ≤ ∑ i : Fin d, (v j₀ i - v j i) ^ 2 :=
          Finset.single_le_sum (f := fun i => (v j₀ i - v j i) ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ i₁)
        linarith
      have hexp : ∑ i : Fin d, (v j₀ i - v j i) ^ 2 =
          (∑ i : Fin d, (v j₀ i) ^ 2) + (∑ i : Fin d, (v j i) ^ 2) -
          2 * ∑ i : Fin d, v j₀ i * v j i := by
        have : ∀ i : Fin d, (v j₀ i - v j i) ^ 2 =
            (v j₀ i) ^ 2 + (v j i) ^ 2 - 2 * (v j₀ i * v j i) := fun i => by ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hv j₀, hv j] at hexp
      linarith
    have hex_pos : ∃ j₁ : Fin nP, j₁ ≠ j₀ ∧ 0 < w j₁ := by
      by_contra hall
      push Not at hall
      have hzero : ∀ j : Fin nP, w j = 0 := fun j => by
        by_cases hj : j = j₀
        · rw [hj, hw0]
        · exact le_antisymm (hall j hj) (hw_nonneg j)
      have : ∑ j : Fin nP, w j = 0 := Finset.sum_eq_zero fun j _ => hzero j
      linarith [hw_sum']
    obtain ⟨j₁, hj₁_ne, hj₁_pos⟩ := hex_pos
    have hlt_sum : ∑ j : Fin nP, w j * ∑ i : Fin d, v j₀ i * v j i < ∑ j : Fin nP, w j :=
      Finset.sum_lt_sum
        (fun j _ => by
          calc w j * ∑ i : Fin d, v j₀ i * v j i ≤ w j * 1 :=
                mul_le_mul_of_nonneg_left (hdot_le j) (hw_nonneg j)
            _ = w j := mul_one _)
        ⟨j₁, Finset.mem_univ j₁, by
          calc w j₁ * ∑ i : Fin d, v j₀ i * v j₁ i < w j₁ * 1 :=
                mul_lt_mul_of_pos_left (hdot_lt j₁ hj₁_ne) hj₁_pos
            _ = w j₁ := mul_one _⟩
    linarith [hdot_sum, hlt_sum, hw_sum']
  · intro x₁ x₂ hne σ
    obtain ⟨h00, h01⟩ := hmeas x₁ x₂ hne
    let k₀ : Fin (C.o x₁) := ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩
    have hlt2 : (σ k₀).val < 2 := (σ k₀).isLt
    have hcases : (σ k₀).val = 0 ∨ (σ k₀).val = 1 := by omega
    rcases hcases with h0 | h1
    · obtain ⟨j, hj⟩ := h00
      refine ⟨k₀, j, ?_⟩
      have hσ : σ k₀ = ⟨0, by dsimp [C, sphericalCOPE]; norm_num⟩ := Fin.ext h0
      rw [hσ]
      exact hj
    · obtain ⟨j, hj⟩ := h01
      refine ⟨k₀, j, ?_⟩
      have hσ : σ k₀ = ⟨1, by dsimp [C, sphericalCOPE]; norm_num⟩ := Fin.ext h1
      rw [hσ]
      exact hj
  · -- Row/effect extremality: signed measurement vectors `u ⟨x, k⟩ = (-1)^k a x` are distinct
    -- unit vectors on `S^{d-1}`, so none is a convex combination of the others.
    intro (e₀ : C.RowIdx) (w : C.RowIdx → ℝ) hw_nonneg hw0 hw_sum heq
    have hw_sum' : ∑ e : C.RowIdx, w e = 1 := hw_sum
    let u : C.RowIdx → (Fin d → ℝ) := fun e => if e.2.val = 0 then a e.1 else -a e.1
    have hu_unit : ∀ e : C.RowIdx, ∑ i : Fin d, (u e i) ^ 2 = 1 := fun e => by
      dsimp only [u]
      split_ifs
      · exact ha e.1
      · simp [ha e.1]
    have hu_inj : Function.Injective u := by
      intro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ hu_eq
      have hk1 : k₁.val = 0 ∨ k₁.val = 1 := by
        have : k₁.val < 2 := k₁.isLt; omega
      have hk2 : k₂.val = 0 ∨ k₂.val = 1 := by
        have : k₂.val < 2 := k₂.isLt; omega
      by_cases hx : x₁ = x₂
      · subst hx
        have hk_eq : k₁ = k₂ := by
          rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
          · exact Fin.ext (by omega)
          · exfalso
            simp only [u, h1, ↓reduceIte, h2, one_ne_zero] at hu_eq
            have hzero : a x₁ = 0 := by
              ext i
              have hi := congrFun hu_eq i
              simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
              linarith
            have h1' := ha x₁
            simp [hzero] at h1'
          · exfalso
            simp only [u, h1, one_ne_zero, ↓reduceIte, h2] at hu_eq
            have hzero : a x₁ = 0 := by
              ext i
              have hi := congrFun hu_eq i
              simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
              linarith
            have h1' := ha x₁
            simp [hzero] at h1'
          · exact Fin.ext (by omega)
        subst hk_eq; rfl
      · exfalso
        obtain ⟨hne_eq, hne_neg⟩ := ha_dist x₁ x₂ hx
        rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
        · simp only [u, h1, h2, ↓reduceIte] at hu_eq
          exact hne_eq hu_eq
        · simp only [u, h1, h2, ↓reduceIte, one_ne_zero] at hu_eq
          exact hne_neg hu_eq
        · simp only [u, h1, h2, ↓reduceIte, one_ne_zero] at hu_eq
          exact hne_neg (neg_eq_iff_eq_neg.mp hu_eq)
        · simp only [u, h1, h2, ↓reduceIte, one_ne_zero] at hu_eq
          exact hne_eq (neg_inj.mp hu_eq)
    have hC_entry : ∀ (e : C.RowIdx) (j : Fin nP),
        C.entry e j = (1 + s * ∑ i : Fin d, u e i * v j i) / 2 := fun ⟨x, k⟩ j => by
      dsimp only [C, sphericalCOPE, u]
      split_ifs
      · rfl
      · have hneg : ∑ i : Fin d, (-a x) i * v j i = -(∑ i : Fin d, a x i * v j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
        rw [hneg]; ring
    have hu_eq : u e₀ - ∑ e : C.RowIdx, w e • u e = 0 :=
      (span_range_eq_top_iff_orth v).mp hspanV _ fun j => by
        have hj : C.entry e₀ j = ∑ e : C.RowIdx, w e * C.entry e j := heq j
        simp_rw [hC_entry] at hj
        have hrhs : ∑ e : C.RowIdx, w e * ((1 + s * ∑ i : Fin d, u e i * v j i) / 2) =
            (1 + s * ∑ i : Fin d, (∑ e : C.RowIdx, w e * u e i) * v j i) / 2 := by
          have h1 : ∀ e : C.RowIdx,
              w e * ((1 + s * ∑ i : Fin d, u e i * v j i) / 2) =
              w e / 2 + (s / 2) * ∑ i : Fin d, (w e * u e i) * v j i := fun e => by
            have h2 : ∑ i : Fin d, (w e * u e i) * v j i =
                w e * ∑ i : Fin d, u e i * v j i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h2]; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, hw_sum', ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have h3 : ∑ i : Fin d, ∑ e : C.RowIdx, (w e * u e i) * v j i =
              ∑ i : Fin d, (∑ e : C.RowIdx, w e * u e i) * v j i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          rw [h3]; ring
        have hmul : s * ∑ i : Fin d, u e₀ i * v j i =
            s * ∑ i : Fin d, (∑ e : C.RowIdx, w e * u e i) * v j i := by
          linarith [hj, hrhs]
        have hdot := mul_left_cancel₀ (ne_of_gt hs0) hmul
        have hsub : ∑ i : Fin d, v j i * (u e₀ - ∑ e : C.RowIdx, w e • u e) i =
            (∑ i : Fin d, u e₀ i * v j i) -
            (∑ i : Fin d, (∑ e : C.RowIdx, w e * u e i) * v j i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          ring
        linarith
    have hu_coord : ∀ i : Fin d, u e₀ i = ∑ e : C.RowIdx, w e * u e i := fun i => by
      have hi := congrFun (sub_eq_zero.mp hu_eq) i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hdot_sum : ∑ e : C.RowIdx, w e * ∑ i : Fin d, u e₀ i * u e i = 1 := by
      have h1 : ∑ i : Fin d, u e₀ i * (∑ e : C.RowIdx, w e * u e i) = 1 := by
        calc ∑ i : Fin d, u e₀ i * (∑ e : C.RowIdx, w e * u e i)
            = ∑ i : Fin d, (u e₀ i) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [← hu_coord i, sq]
          _ = 1 := hu_unit e₀
      rw [← h1]
      calc ∑ e : C.RowIdx, w e * ∑ i : Fin d, u e₀ i * u e i
          = ∑ e : C.RowIdx, ∑ i : Fin d, w e * (u e₀ i * u e i) :=
            Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin d, ∑ e : C.RowIdx, w e * (u e₀ i * u e i) := Finset.sum_comm
        _ = ∑ i : Fin d, u e₀ i * ∑ e : C.RowIdx, w e * u e i :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by ring
    have hdot_le : ∀ e : C.RowIdx, ∑ i : Fin d, u e₀ i * u e i ≤ 1 := fun e =>
      (abs_le.mp (abs_dot_le_one_of_unit (hu_unit e₀) (hu_unit e))).2
    have hdot_lt : ∀ e : C.RowIdx, e ≠ e₀ → ∑ i : Fin d, u e₀ i * u e i < 1 := fun e hne => by
      have hu_ne : u e₀ ≠ u e := fun h => hne (hu_inj h.symm)
      have hex : ∃ i : Fin d, u e₀ i ≠ u e i := by
        by_contra hall
        push Not at hall
        exact hu_ne (funext hall)
      obtain ⟨i₁, hi₁⟩ := hex
      have hsq_pos : 0 < ∑ i : Fin d, (u e₀ i - u e i) ^ 2 := by
        have h1 : 0 < (u e₀ i₁ - u e i₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₁)
        have h2 : (u e₀ i₁ - u e i₁) ^ 2 ≤ ∑ i : Fin d, (u e₀ i - u e i) ^ 2 :=
          Finset.single_le_sum (f := fun i => (u e₀ i - u e i) ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ i₁)
        linarith
      have hexp : ∑ i : Fin d, (u e₀ i - u e i) ^ 2 =
          (∑ i : Fin d, (u e₀ i) ^ 2) + (∑ i : Fin d, (u e i) ^ 2) -
          2 * ∑ i : Fin d, u e₀ i * u e i := by
        have : ∀ i : Fin d, (u e₀ i - u e i) ^ 2 =
            (u e₀ i) ^ 2 + (u e i) ^ 2 - 2 * (u e₀ i * u e i) := fun i => by ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hu_unit e₀, hu_unit e] at hexp
      linarith
    have hex_pos : ∃ e₁ : C.RowIdx, e₁ ≠ e₀ ∧ 0 < w e₁ := by
      by_contra hall
      push Not at hall
      have hzero : ∀ e : C.RowIdx, w e = 0 := fun e => by
        by_cases he : e = e₀
        · rw [he, hw0]
        · exact le_antisymm (hall e he) (hw_nonneg e)
      have : ∑ e : C.RowIdx, w e = 0 := Finset.sum_eq_zero fun e _ => hzero e
      linarith [hw_sum']
    obtain ⟨e₁, he₁_ne, he₁_pos⟩ := hex_pos
    have hlt_sum : ∑ e : C.RowIdx, w e * ∑ i : Fin d, u e₀ i * u e i < ∑ e : C.RowIdx, w e :=
      Finset.sum_lt_sum
        (fun e _ => by
          calc w e * ∑ i : Fin d, u e₀ i * u e i ≤ w e * 1 :=
                mul_le_mul_of_nonneg_left (hdot_le e) (hw_nonneg e)
            _ = w e := mul_one _)
        ⟨e₁, Finset.mem_univ e₁, by
          calc w e₁ * ∑ i : Fin d, u e₀ i * u e₁ i < w e₁ * 1 :=
                mul_lt_mul_of_pos_left (hdot_lt e₁ he₁_ne) he₁_pos
            _ = w e₁ := mul_one _⟩
    linarith [hdot_sum, hlt_sum, hw_sum']

end Contextuality
