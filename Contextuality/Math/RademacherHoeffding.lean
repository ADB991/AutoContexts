module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# RademacherHoeffding: Rademacher concentration, sphere nets, and matrix bipolar duality

Pure mathematics (zero contextuality or quantum vocabulary) supporting the geometric and
probabilistic core of OpenContexts Problem #43:

1. Core Euclidean & polytope helpers on `Fin d → ℝ`: `vecDot`, `vecNormSq`, `symmPrepBody`,
   `polarSet`, `measPolytope`, `outerProd`, `rademacherSign`.
2. Rademacher Hoeffding concentration & trace identity:
   - `cosh_le_exp_half_sq`: `cosh x ≤ exp (x^2 / 2)`.
   - `rademacher_mgf_le` and `rademacher_tail_bound`: sub-Gaussian MGF and two-sided tail bound
     for uniform Rademacher sums `∑ i, u i * ε i`.
   - `trace_eq_rademacher_avg`: Hutchinson-Rademacher trace identity `Tr(M) = E_ε[εᵀ M ε]`.
   - `rademacher_trace_bound`: upper bound on `Tr(M)` for linear maps sending `measPolytope a`
     into `symmPrepBody s v`.
3. Sphere `(1/4)`-net with standard basis & non-antipodal measurements
   (`exists_sphere_quarter_net_with_basis`).
4. Matrix bipolar / Hahn-Banach separation lemma (`id_mem_convexHull_outer_of_trace_le`).
5. Explicit `d = 2` non-vacuity controls (`control_rademacher_trace_d2`,
   `control_rademacher_tail_d2`).
-/

@[expose] public section

namespace Contextuality

open scoped BigOperators

/-! ## Section 1: Core Euclidean, Polytope, and Rademacher Helpers -/

/-- Standard Euclidean dot product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ i, (u i) ^ 2

/-- Centrally symmetric polytope `conv {± (s • v j) | j : Fin n}` in `Fin d → ℝ`. -/
def symmPrepBody {d n : ℕ} (s : ℝ) (v : Fin n → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range (fun j => s • v j) ∪ Set.range (fun j => -(s • v j)))

/-- Symmetric polar body `{u | ∀ y ∈ P, |u · y| ≤ 1}` of a set `P ⊆ ℝ^d`. -/
def polarSet {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {u | ∀ y ∈ P, |vecDot u y| ≤ 1}

/-- Centrally symmetric measurement polytope `{w | ∀ x, |a x · w| ≤ 1}` in `Fin d → ℝ`. -/
def measPolytope {d m : ℕ} (a : Fin m → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {w | ∀ x, |vecDot (a x) w| ≤ 1}

/-- Rank-one outer product matrix `(w uᵀ)_{i,j} = w_i u_j`. -/
def outerProd {d : ℕ} (w u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => w i * u j)

/-- Rademacher sign `±1` associated with a Boolean value. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

section VecHelpers

lemma vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  simp only [vecDot, mul_comm]

lemma vecDot_self {d : ℕ} (u : Fin d → ℝ) : vecDot u u = vecNormSq u := by
  simp only [vecDot, vecNormSq, sq]

lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_neg {d : ℕ} (u : Fin d → ℝ) : vecNormSq (-u) = vecNormSq u := by
  simp [vecNormSq]

lemma vecNormSq_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma vecNormSq_single {d : ℕ} (i : Fin d) : vecNormSq (Pi.single i (1 : ℝ)) = 1 := by
  classical
  simp only [vecNormSq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma vecDot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot u (c • v) = c * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma vecDot_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℝ) :
    vecDot (u₁ + u₂) v = vecDot u₁ v + vecDot u₂ v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma vecDot_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℝ) :
    vecDot u (v₁ + v₂) = vecDot u v₁ + vecDot u v₂ := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecDot_neg_left {d : ℕ} (u v : Fin d → ℝ) : vecDot (-u) v = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma vecDot_neg_right {d : ℕ} (u v : Fin d → ℝ) : vecDot u (-v) = -vecDot u v := by
  simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma vecDot_zero_left {d : ℕ} (v : Fin d → ℝ) : vecDot 0 v = 0 := by
  simp [vecDot]

lemma vecDot_zero_right {d : ℕ} (u : Fin d → ℝ) : vecDot u 0 = 0 := by
  simp [vecDot]

lemma vecDot_single_left {d : ℕ} (i : Fin d) (v : Fin d → ℝ) :
    vecDot (Pi.single i (1 : ℝ)) v = v i := by
  classical
  simp only [vecDot]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma vecDot_single_right {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    vecDot u (Pi.single i (1 : ℝ)) = u i := by
  rw [vecDot_comm, vecDot_single_left]

lemma vecDot_sq_le {d : ℕ} (u v : Fin d → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma abs_vecDot_le_sqrt_mul_sqrt {d : ℕ} (u v : Fin d → ℝ) :
    |vecDot u v| ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have h1 : |vecDot u v| = Real.sqrt ((vecDot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (vecDot_sq_le u v)

lemma abs_vecDot_le_one_of_normSq_le_one {d : ℕ} {u v : Fin d → ℝ}
    (hu : vecNormSq u ≤ 1) (hv : vecNormSq v ≤ 1) : |vecDot u v| ≤ 1 := by
  calc |vecDot u v|
      ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := abs_vecDot_le_sqrt_mul_sqrt u v
    _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
        mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by norm_num

lemma rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

/-- The Rademacher sign vector `ε ↦ (rademacherSign (ε i))_i` in `Fin d → ℝ`. -/
def rademacherVec {d : ℕ} (ε : Fin d → Bool) : Fin d → ℝ :=
  fun i => rademacherSign (ε i)

lemma vecNormSq_rademacherVec {d : ℕ} (ε : Fin d → Bool) :
    vecNormSq (rademacherVec ε) = (d : ℝ) := by
  simp [vecNormSq, rademacherVec, rademacherSign_sq]

lemma convex_abs_vecDot_le {d : ℕ} (u : Fin d → ℝ) (R : ℝ) :
    Convex ℝ {y : Fin d → ℝ | |vecDot u y| ≤ R} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
  calc |a * vecDot u y₁ + b * vecDot u y₂|
      ≤ |a * vecDot u y₁| + |b * vecDot u y₂| := abs_add_le _ _
    _ = a * |vecDot u y₁| + b * |vecDot u y₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := by nlinarith
    _ = R := by rw [← add_mul, hab, one_mul]

end VecHelpers

/-! ## Section 2: Rademacher Hoeffding Concentration and Trace Bound -/

/-- Elementary hyperbolic cosine bound `cosh x ≤ exp (x^2 / 2)` for all real `x`. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq x

/-- Exact MGF identity: the uniform Rademacher average of `exp (t * ∑ i, u i * ε i)` equals
`∏ i, cosh (t * u i)`. -/
lemma rademacher_mgf_eq_prod_cosh {d : ℕ} (u : Fin d → ℝ) (t : ℝ) :
    ((2 ^ d : ℝ)⁻¹) * ∑ ε : Fin d → Bool, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) =
      ∏ i : Fin d, Real.cosh (t * u i) := by
  have h1 : ∀ ε : Fin d → Bool,
      Real.exp (t * ∑ i, u i * rademacherSign (ε i)) =
        ∏ i : Fin d, Real.exp (t * u i * rademacherSign (ε i)) := by
    intro ε
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring_nf
  simp_rw [h1]
  have hprod : ∏ i : Fin d, ∑ b : Bool, Real.exp (t * u i * rademacherSign b) =
      ∑ ε : Fin d → Bool, ∏ i : Fin d, Real.exp (t * u i * rademacherSign (ε i)) :=
    Fintype.prod_sum (fun i b => Real.exp (t * u i * rademacherSign b))
  rw [← hprod]
  have hterm : ∀ i : Fin d,
      ∑ b : Bool, Real.exp (t * u i * rademacherSign b) = 2 * Real.cosh (t * u i) := by
    intro i
    rw [Fintype.sum_bool]
    simp only [rademacherSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
      Real.cosh_eq]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  field_simp [h2d]

/-- Sub-Gaussian moment generating function bound for a Rademacher linear form. -/
theorem rademacher_mgf_le {d : ℕ} (u : Fin d → ℝ) (t : ℝ) :
    ((2 ^ d : ℝ)⁻¹) * ∑ ε : Fin d → Bool, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) ≤
      Real.exp (t ^ 2 * vecNormSq u / 2) := by
  rw [rademacher_mgf_eq_prod_cosh]
  calc ∏ i : Fin d, Real.cosh (t * u i)
      ≤ ∏ i : Fin d, Real.exp ((t * u i) ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
          (fun i _ => cosh_le_exp_half_sq _)
    _ = Real.exp (∑ i : Fin d, (t * u i) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * vecNormSq u / 2) := by
        congr 1
        simp only [vecNormSq, mul_pow, ← Finset.sum_div, Finset.mul_sum]

/-- One-sided Rademacher Chernoff bound. -/
private lemma rademacher_one_sided_tail {d : ℕ} (u : Fin d → ℝ) (hu : vecNormSq u ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun ε : Fin d → Bool =>
      t ≤ ∑ i, u i * rademacherSign (ε i))).card : ℝ) / (2 ^ d : ℝ) ≤
      Real.exp (-(t ^ 2) / 2) := by
  set S : Finset (Fin d → Bool) :=
    Finset.univ.filter (fun ε : Fin d → Bool => t ≤ ∑ i, u i * rademacherSign (ε i))
  have h2d : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp (t ^ 2) := Real.exp_pos _
  have hmarkov : (S.card : ℝ) * Real.exp (t ^ 2) ≤
      ∑ ε : Fin d → Bool, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) := by
    calc (S.card : ℝ) * Real.exp (t ^ 2)
        = ∑ _ε ∈ S, Real.exp (t ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ε ∈ S, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) := by
          refine Finset.sum_le_sum fun ε hε => Real.exp_le_exp.mpr ?_
          have hε' : t ≤ ∑ i, u i * rademacherSign (ε i) := (Finset.mem_filter.mp hε).2
          rw [sq]
          exact mul_le_mul_of_nonneg_left hε' ht
      _ ≤ ∑ ε : Fin d → Bool, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun ε => (Real.exp_pos _).le
  have hmgf := rademacher_mgf_le u t
  have hle : ((S.card : ℝ) / (2 ^ d : ℝ)) * Real.exp (t ^ 2) ≤ Real.exp (t ^ 2 / 2) := by
    calc ((S.card : ℝ) / (2 ^ d : ℝ)) * Real.exp (t ^ 2)
        = (2 ^ d : ℝ)⁻¹ * ((S.card : ℝ) * Real.exp (t ^ 2)) := by ring
      _ ≤ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Bool, Real.exp (t * ∑ i, u i * rademacherSign (ε i)) :=
          mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr h2d.le)
      _ ≤ Real.exp (t ^ 2 * vecNormSq u / 2) := hmgf
      _ ≤ Real.exp (t ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : 0 ≤ t ^ 2 := sq_nonneg t
          nlinarith
  have hdiv : (S.card : ℝ) / (2 ^ d : ℝ) ≤ Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) :=
    (le_div_iff₀ hexp_pos).mpr hle
  calc (S.card : ℝ) / (2 ^ d : ℝ)
      ≤ Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) := hdiv
    _ = Real.exp (t ^ 2 / 2 - t ^ 2) := (Real.exp_sub _ _).symm
    _ = Real.exp (-(t ^ 2) / 2) := by congr 1; ring

/-- Two-sided Rademacher Hoeffding tail bound: for `∑ i, (u i)^2 ≤ 1` and `t ≥ 0`, the fraction of
sign vectors `ε : Fin d → Bool` with `|∑ i, u i * rademacherSign (ε i)| ≥ t` is at most
`2 * exp (-t^2 / 2)`. -/
theorem rademacher_tail_bound {d : ℕ} (u : Fin d → ℝ) (hu : vecNormSq u ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun ε : Fin d → Bool =>
      t ≤ |∑ i, u i * rademacherSign (ε i)|)).card : ℝ) / (2 ^ d : ℝ) ≤
      2 * Real.exp (-(t ^ 2) / 2) := by
  set S := Finset.univ.filter (fun ε : Fin d → Bool => t ≤ |∑ i, u i * rademacherSign (ε i)|)
  set Sp := Finset.univ.filter (fun ε : Fin d → Bool => t ≤ ∑ i, u i * rademacherSign (ε i))
  set Sm := Finset.univ.filter (fun ε : Fin d → Bool => t ≤ ∑ i, (-u) i * rademacherSign (ε i))
  have hsub : S ⊆ Sp ∪ Sm := by
    intro ε hε
    have hε' : t ≤ |∑ i, u i * rademacherSign (ε i)| := (Finset.mem_filter.mp hε).2
    rw [Finset.mem_union]
    rcases le_abs.mp hε' with hpos | hneg
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hpos⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, ?_⟩)
      simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using hneg
  have hcard : (S.card : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Sp Sm)
  have h2d : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hp := rademacher_one_sided_tail u hu ht
  have hm := rademacher_one_sided_tail (-u) (by rwa [vecNormSq_neg]) ht
  calc (S.card : ℝ) / (2 ^ d : ℝ)
      ≤ ((Sp.card : ℝ) + (Sm.card : ℝ)) / (2 ^ d : ℝ) := div_le_div_of_nonneg_right hcard h2d.le
    _ = (Sp.card : ℝ) / (2 ^ d : ℝ) + (Sm.card : ℝ) / (2 ^ d : ℝ) := add_div _ _ _
    _ ≤ Real.exp (-(t ^ 2) / 2) + Real.exp (-(t ^ 2) / 2) := add_le_add hp hm
    _ = 2 * Real.exp (-(t ^ 2) / 2) := by ring

/-- Orthogonality of Rademacher coordinates: `∑ ε, ε_i ε_j = 2^d` if `i = j` and `0` otherwise. -/
private lemma rademacher_sum_mul {d : ℕ} (i j : Fin d) :
    ∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j) =
      if i = j then (2 ^ d : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, rademacherSign_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun ε => Function.update ε i (!ε i)
        invFun := fun ε => Function.update ε i (!ε i)
        left_inv := fun ε => by
          ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        right_inv := fun ε => by
          ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk] }
    have hneg : ∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j) =
        -(∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j)) := by
      calc ∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j)
          = ∑ ε : Fin d → Bool, rademacherSign (flip ε i) * rademacherSign (flip ε j) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ ε : Fin d → Bool, -(rademacherSign (ε i) * rademacherSign (ε j)) := by
            refine Finset.sum_congr rfl fun ε _ => ?_
            have hji : j ≠ i := Ne.symm hij
            simp only [flip, Equiv.coe_fn_mk, Function.update_self,
              Function.update_of_ne hji, rademacherSign_not, neg_mul]
        _ = -(∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j)) :=
            Finset.sum_neg_distrib _
    linarith

/-- Hutchinson-Rademacher trace identity: the trace of a `d × d` real matrix equals the uniform
average of the quadratic form `εᵀ M ε` over `ε ∈ {-1, +1}^d`. -/
theorem trace_eq_rademacher_avg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M.trace = (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Bool,
      ∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j) := by
  have hswap :
      ∑ ε : Fin d → Bool, ∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j) =
        ∑ i, ∑ j, M i j * ∑ ε : Fin d → Bool, rademacherSign (ε i) * rademacherSign (ε j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring
  rw [hswap]
  simp_rw [rademacher_sum_mul]
  have hdiag :
      ∑ i : Fin d, ∑ j : Fin d, M i j * (if i = j then (2 ^ d : ℝ) else 0) =
        (2 ^ d : ℝ) * M.trace := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.trace,
      Matrix.diag_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiag]
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  field_simp [h2d]

/-- Quadratic form `vecDot ε (M.mulVec ε)` expanded as a double sum. -/
private lemma vecDot_mulVec_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u w : Fin d → ℝ) :
    vecDot u (M.mulVec w) = ∑ i, ∑ j, u i * M i j * w j := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Rademacher Hoeffding trace bound: if `M : ℝ^{d×d}` maps `measPolytope a` into
`symmPrepBody s v` (for unit vectors `v_j`, `a_x` and `d ≥ 2`, `n, m ≥ 1`, `s > 0`), then
`Tr(M) ≤ 2 s √(log(4 d² n) * log(4 d² m)) + s / d`. -/
theorem rademacher_trace_bound {d n m : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (hm : 0 < m)
    {s : ℝ} (hs : 0 < s)
    (v : Fin n → (Fin d → ℝ)) (hv : ∀ j, vecNormSq (v j) = 1)
    (a : Fin m → (Fin d → ℝ)) (ha : ∀ x, vecNormSq (a x) = 1)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ w ∈ measPolytope a, M.mulVec w ∈ symmPrepBody s v) :
    M.trace ≤ 2 * s * Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (n : ℝ)) *
      Real.log (4 * (d : ℝ) ^ 2 * (m : ℝ))) + s / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set Ln : ℝ := Real.log (4 * (d : ℝ) ^ 2 * (n : ℝ))
  set Lm : ℝ := Real.log (4 * (d : ℝ) ^ 2 * (m : ℝ))
  have harg_n : 1 < 4 * (d : ℝ) ^ 2 * (n : ℝ) := by nlinarith
  have harg_m : 1 < 4 * (d : ℝ) ^ 2 * (m : ℝ) := by nlinarith
  have hLn_pos : 0 < Ln := Real.log_pos harg_n
  have hLm_pos : 0 < Lm := Real.log_pos harg_m
  set tn : ℝ := Real.sqrt (2 * Ln)
  set tm : ℝ := Real.sqrt (2 * Lm)
  have htn_pos : 0 < tn := Real.sqrt_pos.mpr (by linarith)
  have htm_pos : 0 < tm := Real.sqrt_pos.mpr (by linarith)
  -- Universal bound on the quadratic form: |εᵀ M ε| ≤ s * d for every ε.
  have hquad_all : ∀ ε : Fin d → Bool,
      |∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j)| ≤ s * (d : ℝ) := by
    intro ε
    let eε := rademacherVec ε
    have he_norm : vecNormSq eε = (d : ℝ) := vecNormSq_rademacherVec ε
    have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    let w : Fin d → ℝ := (Real.sqrt (d : ℝ))⁻¹ • eε
    have hw_norm : vecNormSq w = 1 := by
      rw [vecNormSq_smul, he_norm, inv_pow, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']
    have hw_mem : w ∈ measPolytope a := fun x =>
      abs_vecDot_le_one_of_normSq_le_one (ha x).le hw_norm.le
    have hMw_mem : M.mulVec w ∈ symmPrepBody s v := hM w hw_mem
    -- Show every y ∈ symmPrepBody s v satisfies |vecDot eε y| ≤ s * √d
    have hlin : ∀ y ∈ symmPrepBody s v, |vecDot eε y| ≤ s * Real.sqrt (d : ℝ) := by
      have hsub : symmPrepBody s v ⊆ {y : Fin d → ℝ | |vecDot eε y| ≤ s * Real.sqrt (d : ℝ)} := by
        refine convexHull_min ?_ (convex_abs_vecDot_le eε _)
        rintro y (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · simp only [Set.mem_ofPred_eq, vecDot_smul_right, abs_mul, abs_of_pos hs]
          calc s * |vecDot eε (v j)|
              ≤ s * (Real.sqrt (vecNormSq eε) * Real.sqrt (vecNormSq (v j))) :=
                mul_le_mul_of_nonneg_left (abs_vecDot_le_sqrt_mul_sqrt _ _) hs.le
            _ = s * Real.sqrt (d : ℝ) := by rw [he_norm, hv j, Real.sqrt_one, mul_one]
        · simp only [Set.mem_ofPred_eq, vecDot_neg_right, abs_neg, vecDot_smul_right, abs_mul,
            abs_of_pos hs]
          calc s * |vecDot eε (v j)|
              ≤ s * (Real.sqrt (vecNormSq eε) * Real.sqrt (vecNormSq (v j))) :=
                mul_le_mul_of_nonneg_left (abs_vecDot_le_sqrt_mul_sqrt _ _) hs.le
            _ = s * Real.sqrt (d : ℝ) := by rw [he_norm, hv j, Real.sqrt_one, mul_one]
      exact fun y hy => hsub hy
    have hbound := hlin (M.mulVec w) hMw_mem
    have hmulVec_smul : M.mulVec w = (Real.sqrt (d : ℝ))⁻¹ • M.mulVec eε :=
      Matrix.mulVec_smul M _ eε
    rw [hmulVec_smul, vecDot_smul_right, abs_mul,
      abs_of_pos (inv_pos.mpr hsqrt_d_pos)] at hbound
    rw [← vecDot_mulVec_eq]
    have hscaled := mul_le_mul_of_nonneg_left hbound hsqrt_d_pos.le
    calc |vecDot eε (M.mulVec eε)|
        = Real.sqrt (d : ℝ) * ((Real.sqrt (d : ℝ))⁻¹ * |vecDot eε (M.mulVec eε)|) := by
          field_simp [hsqrt_d_pos.ne']
      _ ≤ Real.sqrt (d : ℝ) * (s * Real.sqrt (d : ℝ)) := hscaled
      _ = s * (Real.sqrt (d : ℝ)) ^ 2 := by ring
      _ = s * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
  -- Define bad events B_P and B_M
  set BP : Finset (Fin d → Bool) := Finset.univ.biUnion fun j : Fin n =>
    Finset.univ.filter (fun ε : Fin d → Bool => tn ≤ |∑ i, v j i * rademacherSign (ε i)|)
  set BM : Finset (Fin d → Bool) := Finset.univ.biUnion fun x : Fin m =>
    Finset.univ.filter (fun ε : Fin d → Bool => tm ≤ |∑ i, a x i * rademacherSign (ε i)|)
  set B : Finset (Fin d → Bool) := BP ∪ BM
  -- Bound on the good event ε ∉ B
  have hquad_good : ∀ ε : Fin d → Bool, ε ∉ B →
      |∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j)| ≤
        2 * s * Real.sqrt (Ln * Lm) := by
    intro ε hε
    have hεP : ∀ j : Fin n, |∑ i, v j i * rademacherSign (ε i)| < tn := by
      intro j
      by_contra hge
      push Not at hge
      apply hε
      exact Finset.mem_union_left BM (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hge⟩⟩)
    have hεM : ∀ x : Fin m, |∑ i, a x i * rademacherSign (ε i)| < tm := by
      intro x
      by_contra hge
      push Not at hge
      apply hε
      exact Finset.mem_union_right BP (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hge⟩⟩)
    let eε := rademacherVec ε
    let w : Fin d → ℝ := tm⁻¹ • eε
    have hw_mem : w ∈ measPolytope a := by
      intro x
      rw [vecDot_smul_right, abs_mul, abs_of_pos (inv_pos.mpr htm_pos)]
      have hx : |vecDot (a x) eε| ≤ tm := (hεM x).le
      calc tm⁻¹ * |vecDot (a x) eε| ≤ tm⁻¹ * tm :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr htm_pos.le)
        _ = 1 := inv_mul_cancel₀ htm_pos.ne'
    have hMw_mem : M.mulVec w ∈ symmPrepBody s v := hM w hw_mem
    have hlin : ∀ y ∈ symmPrepBody s v, |vecDot eε y| ≤ s * tn := by
      have hsub : symmPrepBody s v ⊆ {y : Fin d → ℝ | |vecDot eε y| ≤ s * tn} := by
        refine convexHull_min ?_ (convex_abs_vecDot_le eε _)
        rintro y (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · simp only [Set.mem_ofPred_eq, vecDot_smul_right, abs_mul, abs_of_pos hs]
          rw [vecDot_comm]
          exact mul_le_mul_of_nonneg_left (hεP j).le hs.le
        · simp only [Set.mem_ofPred_eq, vecDot_neg_right, abs_neg, vecDot_smul_right, abs_mul,
            abs_of_pos hs]
          rw [vecDot_comm]
          exact mul_le_mul_of_nonneg_left (hεP j).le hs.le
      exact fun y hy => hsub hy
    have hbound := hlin (M.mulVec w) hMw_mem
    have hmulVec_smul : M.mulVec w = tm⁻¹ • M.mulVec eε := Matrix.mulVec_smul M _ eε
    rw [hmulVec_smul, vecDot_smul_right, abs_mul, abs_of_pos (inv_pos.mpr htm_pos)] at hbound
    rw [← vecDot_mulVec_eq]
    have hscaled := mul_le_mul_of_nonneg_left hbound htm_pos.le
    have hprod_t : tn * tm = 2 * Real.sqrt (Ln * Lm) := by
      rw [← Real.sqrt_mul (by linarith : 0 ≤ 2 * Ln)]
      have h4 : 2 * Ln * (2 * Lm) = 2 ^ 2 * (Ln * Lm) := by ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc |vecDot eε (M.mulVec eε)|
        = tm * (tm⁻¹ * |vecDot eε (M.mulVec eε)|) := by field_simp [htm_pos.ne']
      _ ≤ tm * (s * tn) := hscaled
      _ = s * (tn * tm) := by ring
      _ = 2 * s * Real.sqrt (Ln * Lm) := by rw [hprod_t]; ring
  -- Union bound on |B| / 2^d ≤ 1 / d^2
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hBP_card : (BP.card : ℝ) / (2 ^ d : ℝ) ≤ 1 / (2 * (d : ℝ) ^ 2) := by
    have hbi : (BP.card : ℝ) ≤ ∑ j : Fin n,
        ((Finset.univ.filter (fun ε : Fin d → Bool =>
          tn ≤ |∑ i, v j i * rademacherSign (ε i)|)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (BP.card : ℝ) / (2 ^ d : ℝ)
        ≤ (∑ j : Fin n, ((Finset.univ.filter (fun ε : Fin d → Bool =>
            tn ≤ |∑ i, v j i * rademacherSign (ε i)|)).card : ℝ)) / (2 ^ d : ℝ) :=
          div_le_div_of_nonneg_right hbi h2d_pos.le
      _ = ∑ j : Fin n, ((Finset.univ.filter (fun ε : Fin d → Bool =>
            tn ≤ |∑ i, v j i * rademacherSign (ε i)|)).card : ℝ) / (2 ^ d : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _j : Fin n, 2 * Real.exp (-(tn ^ 2) / 2) :=
          Finset.sum_le_sum fun j _ => rademacher_tail_bound (v j) (hv j).le htn_pos.le
      _ = (n : ℝ) * (2 * Real.exp (-(tn ^ 2) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (2 * (d : ℝ) ^ 2) := by
          have htn_sq : -(tn ^ 2) / 2 = -Ln := by
            rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * Ln)]; ring
          rw [htn_sq, Real.exp_neg, Real.exp_log (by linarith : 0 < 4 * (d : ℝ) ^ 2 * (n : ℝ))]
          field_simp [hd_pos.ne', hn_pos.ne']
          ring
  have hBM_card : (BM.card : ℝ) / (2 ^ d : ℝ) ≤ 1 / (2 * (d : ℝ) ^ 2) := by
    have hbi : (BM.card : ℝ) ≤ ∑ x : Fin m,
        ((Finset.univ.filter (fun ε : Fin d → Bool =>
          tm ≤ |∑ i, a x i * rademacherSign (ε i)|)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (BM.card : ℝ) / (2 ^ d : ℝ)
        ≤ (∑ x : Fin m, ((Finset.univ.filter (fun ε : Fin d → Bool =>
            tm ≤ |∑ i, a x i * rademacherSign (ε i)|)).card : ℝ)) / (2 ^ d : ℝ) :=
          div_le_div_of_nonneg_right hbi h2d_pos.le
      _ = ∑ x : Fin m, ((Finset.univ.filter (fun ε : Fin d → Bool =>
            tm ≤ |∑ i, a x i * rademacherSign (ε i)|)).card : ℝ) / (2 ^ d : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _x : Fin m, 2 * Real.exp (-(tm ^ 2) / 2) :=
          Finset.sum_le_sum fun x _ => rademacher_tail_bound (a x) (ha x).le htm_pos.le
      _ = (m : ℝ) * (2 * Real.exp (-(tm ^ 2) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (2 * (d : ℝ) ^ 2) := by
          have htm_sq : -(tm ^ 2) / 2 = -Lm := by
            rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * Lm)]; ring
          rw [htm_sq, Real.exp_neg, Real.exp_log (by linarith : 0 < 4 * (d : ℝ) ^ 2 * (m : ℝ))]
          field_simp [hd_pos.ne', hm_pos.ne']
          ring
  have hB_card : (B.card : ℝ) / (2 ^ d : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by
    have hu : (B.card : ℝ) ≤ (BP.card : ℝ) + (BM.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BP BM
    calc (B.card : ℝ) / (2 ^ d : ℝ)
        ≤ ((BP.card : ℝ) + (BM.card : ℝ)) / (2 ^ d : ℝ) := div_le_div_of_nonneg_right hu h2d_pos.le
      _ = (BP.card : ℝ) / (2 ^ d : ℝ) + (BM.card : ℝ) / (2 ^ d : ℝ) := add_div _ _ _
      _ ≤ 1 / (2 * (d : ℝ) ^ 2) + 1 / (2 * (d : ℝ) ^ 2) := add_le_add hBP_card hBM_card
      _ = 1 / (d : ℝ) ^ 2 := by field_simp [hd_pos.ne']; ring
  -- Combine good and bad events in the Rademacher trace average
  rw [trace_eq_rademacher_avg]
  let q : (Fin d → Bool) → ℝ :=
    fun ε => ∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j)
  have hsplit : ∑ ε : Fin d → Bool, q ε = (∑ ε ∈ Bᶜ, q ε) + (∑ ε ∈ B, q ε) := by
    rw [add_comm, Finset.sum_add_sum_compl]
  change (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Bool, q ε ≤ _
  rw [hsplit, mul_add]
  have hgood_nonneg : 0 ≤ 2 * s * Real.sqrt (Ln * Lm) := by positivity
  have hgood_sum : (2 ^ d : ℝ)⁻¹ * ∑ ε ∈ Bᶜ, q ε ≤ 2 * s * Real.sqrt (Ln * Lm) := by
    have h1 : ∑ ε ∈ Bᶜ, q ε ≤ (Bᶜ.card : ℝ) * (2 * s * Real.sqrt (Ln * Lm)) := by
      calc ∑ ε ∈ Bᶜ, q ε
          ≤ ∑ _ε ∈ Bᶜ, (2 * s * Real.sqrt (Ln * Lm)) := by
            refine Finset.sum_le_sum fun ε hε =>
              (le_abs_self (q ε)).trans (hquad_good ε (Finset.mem_compl.mp hε))
        _ = (Bᶜ.card : ℝ) * (2 * s * Real.sqrt (Ln * Lm)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (Bᶜ.card : ℝ) ≤ (2 ^ d : ℝ) := by
      have : Bᶜ.card ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
        Finset.card_le_univ _
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr this
    calc (2 ^ d : ℝ)⁻¹ * ∑ ε ∈ Bᶜ, q ε
        ≤ (2 ^ d : ℝ)⁻¹ * ((Bᶜ.card : ℝ) * (2 * s * Real.sqrt (Ln * Lm))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2d_pos.le)
      _ = ((Bᶜ.card : ℝ) / (2 ^ d : ℝ)) * (2 * s * Real.sqrt (Ln * Lm)) := by ring
      _ ≤ 1 * (2 * s * Real.sqrt (Ln * Lm)) := by
          refine mul_le_mul_of_nonneg_right ?_ hgood_nonneg
          exact (div_le_one h2d_pos).mpr hcard_le
      _ = 2 * s * Real.sqrt (Ln * Lm) := one_mul _
  have hbad_sum : (2 ^ d : ℝ)⁻¹ * ∑ ε ∈ B, q ε ≤ s / (d : ℝ) := by
    have h1 : ∑ ε ∈ B, q ε ≤ (B.card : ℝ) * (s * (d : ℝ)) := by
      calc ∑ ε ∈ B, q ε
          ≤ ∑ _ε ∈ B, (s * (d : ℝ)) :=
            Finset.sum_le_sum fun ε _ => (le_abs_self (q ε)).trans (hquad_all ε)
        _ = (B.card : ℝ) * (s * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (2 ^ d : ℝ)⁻¹ * ∑ ε ∈ B, q ε
        ≤ (2 ^ d : ℝ)⁻¹ * ((B.card : ℝ) * (s * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2d_pos.le)
      _ = ((B.card : ℝ) / (2 ^ d : ℝ)) * (s * (d : ℝ)) := by ring
      _ ≤ (1 / (d : ℝ) ^ 2) * (s * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
      _ = s / (d : ℝ) := by field_simp [hd_pos.ne']
  exact add_le_add hgood_sum hbad_sum

/-! ## Section 3: Sphere `(1/4)`-Net with Standard Basis and Non-Antipodal Measurements -/

section SphereNet

/-- Canonical sign choice for a vector in `Fin d → ℝ`: flips the sign so that the first nonzero
coordinate is strictly positive (leaving `0` unchanged). -/
private noncomputable def canonSign {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  if h : (Finset.univ.filter (fun i : Fin d => u i ≠ 0)).Nonempty then
    if 0 < u ((Finset.univ.filter (fun i : Fin d => u i ≠ 0)).min' h) then u else -u
  else u

private lemma canonSign_eq_self_or_neg {d : ℕ} (u : Fin d → ℝ) :
    canonSign u = u ∨ canonSign u = -u := by
  unfold canonSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma vecNormSq_canonSign {d : ℕ} (u : Fin d → ℝ) :
    vecNormSq (canonSign u) = vecNormSq u := by
  rcases canonSign_eq_self_or_neg u with h | h <;> simp [h, vecNormSq_neg]

private lemma canonSign_single {d : ℕ} (i : Fin d) :
    canonSign (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  classical
  unfold canonSign
  have hS : Finset.univ.filter (fun k : Fin d => (Pi.single i (1 : ℝ) : Fin d → ℝ) k ≠ 0) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  have hne : (Finset.univ.filter
      (fun k : Fin d => (Pi.single i (1 : ℝ) : Fin d → ℝ) k ≠ 0)).Nonempty := by
    rw [hS]; exact Finset.singleton_nonempty i
  simp only [hne, ↓reduceDIte]
  have hmin : (Finset.univ.filter
      (fun k : Fin d => (Pi.single i (1 : ℝ) : Fin d → ℝ) k ≠ 0)).min' hne = i := by
    have hm := Finset.min'_mem _ hne
    have hm' : (Finset.univ.filter
        (fun k : Fin d => (Pi.single i (1 : ℝ) : Fin d → ℝ) k ≠ 0)).min' hne ∈ ({i} : Finset (Fin d)) :=
      hS ▸ hm
    exact Finset.mem_singleton.mp hm'
  rw [hmin]
  simp

/-- Every nonzero canonicalized vector has a strictly positive first nonzero coordinate. -/
private lemma canonSign_first_pos {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∃ i : Fin d, 0 < canonSign u i ∧ ∀ k : Fin d, k < i → canonSign u k = 0 := by
  have hne : (Finset.univ.filter (fun i : Fin d => u i ≠ 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hu
    ext i
    have hi : i ∉ Finset.univ.filter (fun k : Fin d => u k ≠ 0) := by simp [hemp]
    simpa using hi
  let S := Finset.univ.filter (fun i : Fin d => u i ≠ 0)
  let i₀ := S.min' hne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hne
  have hui₀_ne : u i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hzero_before : ∀ k : Fin d, k < i₀ → u k = 0 := by
    intro k hk
    by_contra huk
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩
    exact (not_le_of_gt hk) (Finset.min'_le S k hk_mem)
  refine ⟨i₀, ?_, ?_⟩
  · unfold canonSign
    simp only [hne, ↓reduceDIte]
    split_ifs with hpos
    · exact hpos
    · simp only [Pi.neg_apply, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp hpos) hui₀_ne
  · intro k hk
    rcases canonSign_eq_self_or_neg u with h | h
    · rw [h]; exact hzero_before k hk
    · rw [h, Pi.neg_apply, hzero_before k hk, neg_zero]

/-- Two canonicalized nonzero vectors can never be antipodal. -/
private lemma canonSign_ne_neg_canonSign {d : ℕ} {u w : Fin d → ℝ} (hu : u ≠ 0) (hw : w ≠ 0) :
    canonSign u ≠ -canonSign w := by
  intro heq
  obtain ⟨i, hi_pos, hi_zero⟩ := canonSign_first_pos hu
  obtain ⟨j, hj_pos, hj_zero⟩ := canonSign_first_pos hw
  have hneg_j : canonSign u j < 0 := by
    rw [heq, Pi.neg_apply]
    linarith
  rcases lt_trichotomy i j with hij | rfl | hji
  · have : canonSign w i = 0 := hj_zero i hij
    have : canonSign u i = 0 := by rw [heq, Pi.neg_apply, this, neg_zero]
    linarith
  · linarith
  · have : canonSign u j = 0 := hi_zero j hji
    linarith

private lemma vecNormSq_eq_euclid_norm_sq {d : ℕ} (u : Fin d → ℝ) :
    vecNormSq u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vecNormSq, Real.norm_eq_abs, sq_abs]

private lemma vecNormSq_sub_eq_euclid_dist_sq {d : ℕ} (u w : Fin d → ℝ) :
    vecNormSq (u - w) = dist (WithLp.toLp 2 u) (WithLp.toLp 2 w) ^ 2 := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← vecNormSq_eq_euclid_norm_sq]

end SphereNet

/-- Existence of a finite `(1/4)`-net on the Euclidean unit sphere `S^{d-1}` containing the
standard basis (and its negatives for preparations) with non-antipodal measurements. -/
theorem exists_sphere_quarter_net_with_basis (d : ℕ) (hd : 0 < d) :
    ∃ (nP nM : ℕ) (_ : 0 < nP) (_ : 0 < nM)
      (v : Fin nP → (Fin d → ℝ)) (a : Fin nM → (Fin d → ℝ)),
      (∀ j, vecNormSq (v j) = 1) ∧
      (∀ x, vecNormSq (a x) = 1) ∧
      Function.Injective v ∧
      (∀ x x', x ≠ x' → a x ≠ a x' ∧ a x ≠ -a x') ∧
      (∀ i : Fin d, ∃ j, v j = Pi.single i 1) ∧
      (∀ i : Fin d, ∃ j, v j = -Pi.single i 1) ∧
      (∀ i : Fin d, ∃ x, a x = Pi.single i 1) ∧
      (∀ u : Fin d → ℝ, vecNormSq u = 1 → ∃ j, vecNormSq (u - v j) ≤ (1 / 4 : ℝ) ^ 2) ∧
      (∀ u : Fin d → ℝ, vecNormSq u = 1 →
        ∃ x, vecNormSq (u - a x) ≤ (1 / 4 : ℝ) ^ 2 ∨ vecNormSq (u + a x) ≤ (1 / 4 : ℝ) ^ 2) := by
  classical
  -- Step 1: Compactness of the unit sphere in EuclideanSpace ℝ (Fin d) yields a finite (1/4)-net
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hcomp.totallyBounded (1 / 4 : ℝ) (by norm_num)
  let N₀ : Finset (Fin d → ℝ) := hT_fin.toFinset.image WithLp.ofLp
  have hN₀_unit : ∀ w ∈ N₀, vecNormSq w = 1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    have hyS : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      hT_sub (hT_fin.mem_toFinset.mp hy)
    rw [mem_sphere_zero_iff_norm] at hyS
    rw [vecNormSq_eq_euclid_norm_sq, WithLp.toLp_ofLp, hyS, one_pow]
  have hN₀_cov : ∀ u : Fin d → ℝ, vecNormSq u = 1 →
      ∃ w ∈ N₀, vecNormSq (u - w) ≤ (1 / 4 : ℝ) ^ 2 := by
    intro u hu
    have huS : WithLp.toLp 2 u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [← vecNormSq_eq_euclid_norm_sq, hu]
      nlinarith [norm_nonneg (WithLp.toLp 2 u)]
    have hmem := hT_cov huS
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    rcases hmem with ⟨y, hyT, hdist⟩
    refine ⟨WithLp.ofLp y, Finset.mem_image.mpr ⟨y, hT_fin.mem_toFinset.mpr hyT, rfl⟩, ?_⟩
    rw [vecNormSq_sub_eq_euclid_dist_sq, WithLp.toLp_ofLp]
    exact sq_le_sq' (by linarith [dist_nonneg (x := WithLp.toLp 2 u) (y := y)]) hdist.le
  -- Step 2: Build P_set and M_set as Finsets
  let ePos : Finset (Fin d → ℝ) := Finset.univ.image (fun i : Fin d => (Pi.single i (1 : ℝ)))
  let eNeg : Finset (Fin d → ℝ) := Finset.univ.image (fun i : Fin d => -(Pi.single i (1 : ℝ)))
  let P_set : Finset (Fin d → ℝ) := N₀ ∪ ePos ∪ eNeg
  let M_set : Finset (Fin d → ℝ) := (N₀ ∪ ePos).image canonSign
  have hePos_sub_P : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ P_set := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have heNeg_sub_P : ∀ i : Fin d, -(Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ P_set := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hePos_sub_M : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ M_set := fun i =>
    Finset.mem_image.mpr ⟨Pi.single i 1,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
      canonSign_single i⟩
  have hP_pos : 0 < P_set.card :=
    Finset.card_pos.mpr ⟨Pi.single ⟨0, hd⟩ 1, hePos_sub_P ⟨0, hd⟩⟩
  have hM_pos : 0 < M_set.card :=
    Finset.card_pos.mpr ⟨Pi.single ⟨0, hd⟩ 1, hePos_sub_M ⟨0, hd⟩⟩
  let eP : P_set ≃ Fin P_set.card := P_set.equivFin
  let eM : M_set ≃ Fin M_set.card := M_set.equivFin
  let v : Fin P_set.card → (Fin d → ℝ) := fun j => (eP.symm j).1
  let a : Fin M_set.card → (Fin d → ℝ) := fun x => (eM.symm x).1
  refine ⟨P_set.card, M_set.card, hP_pos, hM_pos, v, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ∀ j, vecNormSq (v j) = 1
    intro j
    have hmem : v j ∈ P_set := (eP.symm j).2
    rcases Finset.mem_union.mp hmem with h1 | hneg
    · rcases Finset.mem_union.mp h1 with hN | hpos
      · exact hN₀_unit _ hN
      · rcases Finset.mem_image.mp hpos with ⟨i, _, hi⟩
        rw [← hi]
        exact vecNormSq_single i
    · rcases Finset.mem_image.mp hneg with ⟨i, _, hi⟩
      rw [← hi, vecNormSq_neg, vecNormSq_single]
  · -- ∀ x, vecNormSq (a x) = 1
    intro x
    have hmem : a x ∈ M_set := (eM.symm x).2
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hcw⟩
    rw [← hcw, vecNormSq_canonSign]
    rcases Finset.mem_union.mp hw with hN | hpos
    · exact hN₀_unit _ hN
    · rcases Finset.mem_image.mp hpos with ⟨i, _, rfl⟩
      exact vecNormSq_single i
  · -- Function.Injective v
    intro j₁ j₂ h
    exact eP.symm.injective (Subtype.ext h)
  · -- ∀ x x', x ≠ x' → a x ≠ a x' ∧ a x ≠ -a x'
    intro x x' hne
    refine ⟨fun h => hne (eM.symm.injective (Subtype.ext h)), ?_⟩
    rcases Finset.mem_image.mp (eM.symm x).2 with ⟨w, hw, hcw⟩
    rcases Finset.mem_image.mp (eM.symm x').2 with ⟨w', hw', hcw'⟩
    have hw_unit : vecNormSq w = 1 := by
      rcases Finset.mem_union.mp hw with hN | hpos
      · exact hN₀_unit _ hN
      · rcases Finset.mem_image.mp hpos with ⟨i, _, rfl⟩; exact vecNormSq_single i
    have hw'_unit : vecNormSq w' = 1 := by
      rcases Finset.mem_union.mp hw' with hN | hpos
      · exact hN₀_unit _ hN
      · rcases Finset.mem_image.mp hpos with ⟨i, _, rfl⟩; exact vecNormSq_single i
    have hw0 : w ≠ 0 := by intro h; simp [h, vecNormSq] at hw_unit
    have hw'0 : w' ≠ 0 := by intro h; simp [h, vecNormSq] at hw'_unit
    change (eM.symm x).1 ≠ -(eM.symm x').1
    rw [← hcw, ← hcw']
    exact canonSign_ne_neg_canonSign hw0 hw'0
  · -- ∀ i, ∃ j, v j = Pi.single i 1
    intro i
    refine ⟨eP ⟨Pi.single i 1, hePos_sub_P i⟩, ?_⟩
    simp [v]
  · -- ∀ i, ∃ j, v j = -Pi.single i 1
    intro i
    refine ⟨eP ⟨-Pi.single i 1, heNeg_sub_P i⟩, ?_⟩
    simp [v]
  · -- ∀ i, ∃ x, a x = Pi.single i 1
    intro i
    refine ⟨eM ⟨Pi.single i 1, hePos_sub_M i⟩, ?_⟩
    simp [a]
  · -- covering by v
    intro u hu
    obtain ⟨w, hwN, hdist⟩ := hN₀_cov u hu
    have hwP : w ∈ P_set := Finset.mem_union_left _ (Finset.mem_union_left _ hwN)
    refine ⟨eP ⟨w, hwP⟩, ?_⟩
    simpa [v] using hdist
  · -- covering by ± a
    intro u hu
    obtain ⟨w, hwN, hdist⟩ := hN₀_cov u hu
    have hcwM : canonSign w ∈ M_set :=
      Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hwN, rfl⟩
    refine ⟨eM ⟨canonSign w, hcwM⟩, ?_⟩
    have hax : a (eM ⟨canonSign w, hcwM⟩) = canonSign w := by simp [a]
    rw [hax]
    rcases canonSign_eq_self_or_neg w with h | h
    · left; rwa [h]
    · right; rw [h, ← sub_eq_add_neg]; exact hdist

/-! ## Section 4: Matrix Bipolar / Hahn-Banach Separation Lemma -/

section MatrixBipolar

/-- If `S` is a nonempty compact subset of a finite-dimensional real topological vector space,
then `convexHull ℝ S` is compact (by Carathéodory's theorem). -/
private lemma isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  classical
  let N := Module.finrank ℝ E
  let Δ : Set (Fin (N + 1) → ℝ) :=
    Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∩ {w | ∑ k : Fin (N + 1), w k = 1}
  have hΔ_comp : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  let K : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → E)) :=
    Δ ×ˢ Set.univ.pi (fun _ => S)
  have hK : IsCompact K := hΔ_comp.prod (isCompact_univ_pi fun _ => hS)
  let Φ : (Fin (N + 1) → ℝ) × (Fin (N + 1) → E) → E :=
    fun p => ∑ k : Fin (N + 1), p.1 k • p.2 k
  have hΦ_cont : Continuous Φ := by fun_prop
  have hEq : convexHull ℝ S = Φ '' K := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hzS, hind, hw_pos, hw_sum, hw_comb⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ N + 1 :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      obtain ⟨s₀, hs₀⟩ := hne
      let w' : Fin (N + 1) → ℝ := fun k =>
        if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
      let z' : Fin (N + 1) → E := fun k =>
        if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else s₀
      have hw'_nonneg : ∀ k : Fin (N + 1), 0 ≤ w' k := by
        intro k
        dsimp only [w']
        split_ifs
        · exact (hw_pos _).le
        · exact le_rfl
      have hw'_sum : ∑ k : Fin (N + 1), w' k = 1 := by
        let emb : Fin (Fintype.card ι) ↪ Fin (N + 1) :=
          ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
        have hsub : ∑ k : Fin (N + 1), w' k = ∑ k ∈ Finset.univ.map emb, w' k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          dsimp only [w']
          split_ifs with hlt
          · exfalso
            apply hk
            exact Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · rfl
        rw [hsub, Finset.sum_map]
        have harg : ∀ i : Fin (Fintype.card ι), w' (emb i) = w (e.symm i) := by
          intro i
          have hi : (emb i).1 < Fintype.card ι := i.2
          simp only [w', hi, ↓reduceDIte]
          rfl
        simp_rw [harg]
        rw [Equiv.sum_comp e.symm w, hw_sum]
      have hw'_mem : w' ∈ Δ := by
        refine ⟨fun k _ => ⟨hw'_nonneg k, ?_⟩, hw'_sum⟩
        calc w' k ≤ ∑ j : Fin (N + 1), w' j :=
              Finset.single_le_sum (fun j _ => hw'_nonneg j) (Finset.mem_univ k)
          _ = 1 := hw'_sum
      have hz'_mem : z' ∈ Set.univ.pi (fun _ => S) := by
        intro k _
        dsimp only [z']
        split_ifs
        · exact hzS ⟨_, rfl⟩
        · exact hs₀
      refine ⟨(w', z'), ⟨hw'_mem, hz'_mem⟩, ?_⟩
      dsimp only [Φ]
      let emb : Fin (Fintype.card ι) ↪ Fin (N + 1) :=
        ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
      have hsub : ∑ k : Fin (N + 1), w' k • z' k =
          ∑ k ∈ Finset.univ.map emb, w' k • z' k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        dsimp only [w', z']
        split_ifs with hlt
        · exfalso
          apply hk
          exact Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · simp
      rw [hsub, Finset.sum_map]
      have harg : ∀ i : Fin (Fintype.card ι),
          w' (emb i) • z' (emb i) = w (e.symm i) • z (e.symm i) := by
        intro i
        have hi : (emb i).1 < Fintype.card ι := i.2
        simp only [w', z', hi, ↓reduceDIte]
        rfl
      simp_rw [harg]
      rw [Equiv.sum_comp e.symm (fun j => w j • z j), hw_comb]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      have hmem : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), z k ∈ convexHull ℝ S :=
        fun k _ => subset_convexHull ℝ S (hz k trivial)
      exact (convex_convexHull ℝ S).sum_mem (fun k _ => (hw.1 k trivial).1) hw.2 hmem
  rw [hEq]
  exact hK.image hΦ_cont

private lemma vecDot_sum_right {d ι : ℕ} (u : Fin d → ℝ) (f : Fin ι → (Fin d → ℝ)) :
    vecDot u (∑ j : Fin ι, f j) = ∑ j : Fin ι, vecDot u (f j) := by
  simp only [vecDot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma vecDot_sum_left {d ι : ℕ} (f : Fin ι → (Fin d → ℝ)) (w : Fin d → ℝ) :
    vecDot (∑ j : Fin ι, f j) w = ∑ j : Fin ι, vecDot (f j) w := by
  rw [vecDot_comm, vecDot_sum_right]
  refine Finset.sum_congr rfl fun j _ => vecDot_comm _ _

private lemma continuous_vecDot_left {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun u : Fin d → ℝ => vecDot u y) := by
  unfold vecDot
  fun_prop

private lemma continuous_vecDot_right {d : ℕ} (a : Fin d → ℝ) :
    Continuous (fun w : Fin d → ℝ => vecDot a w) := by
  unfold vecDot
  fun_prop

private lemma symmPrepBody_isCompact {d n : ℕ} (s : ℝ) (v : Fin n → (Fin d → ℝ)) :
    IsCompact (symmPrepBody s v) := by
  have hfin : (Set.range (fun j => s • v j) ∪ Set.range (fun j => -(s • v j))).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  exact hfin.isCompact_convexHull ℝ

private lemma symmPrepBody_isClosed {d n : ℕ} (s : ℝ) (v : Fin n → (Fin d → ℝ)) :
    IsClosed (symmPrepBody s v) :=
  (symmPrepBody_isCompact s v).isClosed

private lemma symmPrepBody_convex {d n : ℕ} (s : ℝ) (v : Fin n → (Fin d → ℝ)) :
    Convex ℝ (symmPrepBody s v) :=
  convex_convexHull ℝ _

private lemma symmPrepBody_neg_mem {d n : ℕ} {s : ℝ} {v : Fin n → (Fin d → ℝ)}
    {y : Fin d → ℝ} (hy : y ∈ symmPrepBody s v) : -y ∈ symmPrepBody s v := by
  have hconv : Convex ℝ {x : Fin d → ℝ | -x ∈ symmPrepBody s v} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    have hneg : -(a • x₁ + b • x₂) = a • (-x₁) + b • (-x₂) := by
      rw [neg_add, smul_neg, smul_neg]
    rw [hneg]
    exact (symmPrepBody_convex s v) hx₁ hx₂ ha hb hab
  have hsub : symmPrepBody s v ⊆ {x : Fin d → ℝ | -x ∈ symmPrepBody s v} := by
    refine convexHull_min ?_ hconv
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩)
    · simp only [Set.mem_ofPred_eq, neg_neg]
      exact subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩)
  exact hsub hy

private lemma zero_mem_symmPrepBody_of_span {d n : ℕ} (hd : 0 < d) (s : ℝ)
    (v : Fin n → (Fin d → ℝ)) (hv_span : Submodule.span ℝ (Set.range v) = ⊤) :
    (0 : Fin d → ℝ) ∈ symmPrepBody s v := by
  have hne : Nonempty (Fin n) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hr : Set.range v = ∅ := Set.range_eq_empty v
    rw [hr, Submodule.span_empty] at hv_span
    have he : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) := by
      rw [hv_span]; trivial
    rw [Submodule.mem_bot] at he
    have h1 : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ⟨0, hd⟩ = 0 := congrFun he ⟨0, hd⟩
    simp at h1
  obtain ⟨j₀⟩ := hne
  have h1 : s • v j₀ ∈ symmPrepBody s v := subset_convexHull ℝ _ (Or.inl ⟨j₀, rfl⟩)
  have h2 : -(s • v j₀) ∈ symmPrepBody s v := subset_convexHull ℝ _ (Or.inr ⟨j₀, rfl⟩)
  have hcomb := (symmPrepBody_convex s v) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • (s • v j₀) + (1 / 2 : ℝ) • (-(s • v j₀)) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rwa [h0] at hcomb

private lemma exists_coeffs_of_span_top {d k : ℕ} {f : Fin k → (Fin d → ℝ)}
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (w : Fin d → ℝ) :
    ∃ c : Fin k → ℝ, ∑ j : Fin k, c j • f j = w := by
  have hw : w ∈ Submodule.span ℝ (Set.range f) := by rw [hf]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  exact hw

private lemma isCompact_polarSet_symmPrepBody {d n : ℕ} {s : ℝ} (hs : 0 < s)
    (v : Fin n → (Fin d → ℝ)) (hv_span : Submodule.span ℝ (Set.range v) = ⊤) :
    IsCompact (polarSet (symmPrepBody s v)) := by
  have hclosed : IsClosed (polarSet (symmPrepBody s v)) := by
    have heq : polarSet (symmPrepBody s v) =
        ⋂ y ∈ symmPrepBody s v, {u : Fin d → ℝ | |vecDot u y| ≤ 1} := by
      ext u; simp [polarSet]
    rw [heq]
    exact isClosed_biInter fun y _ =>
      isClosed_le (continuous_abs.comp (continuous_vecDot_left y)) continuous_const
  choose c hc using fun i : Fin d => exists_coeffs_of_span_top hv_span (Pi.single i (1 : ℝ))
  let R : ℝ := ∑ i : Fin d, ∑ j : Fin n, |c i j| * s⁻¹
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hsub : polarSet (symmPrepBody s v) ⊆ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro i
    rw [Real.norm_eq_abs, ← vecDot_single_right u i, ← hc i, vecDot_sum_right]
    have hdot_le : ∀ j : Fin n, |vecDot u (v j)| ≤ s⁻¹ := by
      intro j
      have hmem : s • v j ∈ symmPrepBody s v := subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩)
      have h1 := hu (s • v j) hmem
      rw [vecDot_smul_right, abs_mul, abs_of_pos hs] at h1
      calc |vecDot u (v j)| = s⁻¹ * (s * |vecDot u (v j)|) := by field_simp [hs.ne']
        _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
        _ = s⁻¹ := mul_one _
    have hi_le : |∑ j : Fin n, vecDot u (c i j • v j)| ≤ ∑ j : Fin n, |c i j| * s⁻¹ := by
      calc |∑ j : Fin n, vecDot u (c i j • v j)|
          ≤ ∑ j : Fin n, |vecDot u (c i j • v j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |c i j| * |vecDot u (v j)| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [vecDot_smul_right, abs_mul]
        _ ≤ ∑ j : Fin n, |c i j| * s⁻¹ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdot_le j) (abs_nonneg _)
    have hterm_le : ∑ j : Fin n, |c i j| * s⁻¹ ≤ R :=
      Finset.single_le_sum (f := fun i' => ∑ j : Fin n, |c i' j| * s⁻¹)
        (fun i' _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
    exact hi_le.trans hterm_le
  exact (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset hclosed hsub

private lemma isCompact_measPolytope {d m : ℕ} (a : Fin m → (Fin d → ℝ))
    (ha_span : Submodule.span ℝ (Set.range a) = ⊤) :
    IsCompact (measPolytope a) := by
  have hclosed : IsClosed (measPolytope a) := by
    have heq : measPolytope a = ⋂ x : Fin m, {w : Fin d → ℝ | |vecDot (a x) w| ≤ 1} := by
      ext w; simp [measPolytope]
    rw [heq]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_abs.comp (continuous_vecDot_right (a x))) continuous_const
  choose c hc using fun i : Fin d => exists_coeffs_of_span_top ha_span (Pi.single i (1 : ℝ))
  let R : ℝ := ∑ i : Fin d, ∑ x : Fin m, |c i x|
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => abs_nonneg _
  have hsub : measPolytope a ⊆ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro i
    rw [Real.norm_eq_abs, ← vecDot_single_left i w, ← hc i, vecDot_sum_left]
    have hi_le : |∑ x : Fin m, vecDot (c i x • a x) w| ≤ ∑ x : Fin m, |c i x| := by
      calc |∑ x : Fin m, vecDot (c i x • a x) w|
          ≤ ∑ x : Fin m, |vecDot (c i x • a x) w| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin m, |c i x| * |vecDot (a x) w| := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [vecDot_smul_left, abs_mul]
        _ ≤ ∑ x : Fin m, |c i x| * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x) (abs_nonneg _)
        _ = ∑ x : Fin m, |c i x| := by simp
    have hterm_le : ∑ x : Fin m, |c i x| ≤ R :=
      Finset.single_le_sum (f := fun i' => ∑ x : Fin m, |c i' x|)
        (fun i' _ => Finset.sum_nonneg fun x _ => abs_nonneg _) (Finset.mem_univ i)
    exact hi_le.trans hterm_le
  exact (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset hclosed hsub

private lemma trace_mul_outerProd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w u : Fin d → ℝ) :
    (M * outerProd w u).trace = vecDot u (M.mulVec w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd, Matrix.of_apply,
    vecDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end MatrixBipolar

/-- Matrix bipolar / Hahn-Banach separation lemma: if `v` and `a` span `ℝ^d` (`d > 0`, `s > 0`)
and every matrix `M` mapping `measPolytope a` into `symmPrepBody s v` satisfies `Tr(M) ≤ 1`,
then the identity matrix `1` lies in the convex hull of rank-one outer products `w uᵀ` with
`w ∈ measPolytope a` and `u ∈ polarSet (symmPrepBody s v)`. -/
theorem id_mem_convexHull_outer_of_trace_le {d n m : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Fin n → (Fin d → ℝ)) (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (a : Fin m → (Fin d → ℝ)) (ha_span : Submodule.span ℝ (Set.range a) = ⊤)
    (hTr : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (∀ w ∈ measPolytope a, M.mulVec w ∈ symmPrepBody s v) → M.trace ≤ 1) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ∈
      convexHull ℝ {A : Matrix (Fin d) (Fin d) ℝ |
        ∃ w ∈ measPolytope a, ∃ u ∈ polarSet (symmPrepBody s v), A = outerProd w u} := by
  classical
  let S : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {A : Matrix (Fin d) (Fin d) ℝ |
      ∃ w ∈ measPolytope a, ∃ u ∈ polarSet (symmPrepBody s v), A = outerProd w u}
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := convexHull ℝ S
  -- Show 0 ∈ S ⊆ K
  have h0_meas : (0 : Fin d → ℝ) ∈ measPolytope a := fun x => by simp [vecDot_zero_right]
  have h0_polar : (0 : Fin d → ℝ) ∈ polarSet (symmPrepBody s v) := fun y _ => by
    simp [vecDot_zero_left]
  have h0_S : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ S := by
    refine ⟨0, h0_meas, 0, h0_polar, ?_⟩
    ext i j; simp [outerProd]
  have h0_K : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ K := subset_convexHull ℝ S h0_S
  -- Show S is compact, hence K is compact and closed
  have hS_eq : S = (fun p : (Fin d → ℝ) × (Fin d → ℝ) => outerProd p.1 p.2) ''
      (measPolytope a ×ˢ polarSet (symmPrepBody s v)) := by
    ext A
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨w, hw, u, hu, rfl⟩; exact ⟨w, u, ⟨hw, hu⟩, rfl⟩
    · rintro ⟨w, u, ⟨hw, hu⟩, rfl⟩; exact ⟨w, hw, u, hu, rfl⟩
  have houter_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => outerProd p.1 p.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact ((isCompact_measPolytope a ha_span).prod
      (isCompact_polarSet_symmPrepBody hs v hv_span)).image houter_cont
  have hK_comp : IsCompact K := isCompact_convexHull_of_isCompact hS_comp ⟨0, h0_S⟩
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  -- Suppose 1 ∉ K and apply geometric Hahn-Banach separation
  by_contra h1_notMem
  let : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    show LocallyConvexSpace ℝ (Fin d → Fin d → ℝ) from inferInstance
  obtain ⟨f, r, hf_lt, hr_lt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed h1_notMem
  have hr_pos : 0 < r := by
    have h0_lt := hf_lt 0 h0_K
    simpa only [map_zero] using h0_lt
  -- Represent r⁻¹ • f as A ↦ (M * A).trace
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun i j => r⁻¹ * f (Matrix.single j i (1 : ℝ)))
  have hM_rep : ∀ A : Matrix (Fin d) (Fin d) ℝ, (M * A).trace = r⁻¹ * f A := by
    intro A
    have hA_decomp : A = ∑ j : Fin d, ∑ i : Fin d, A j i • Matrix.single j i (1 : ℝ) := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro i _ hiq
          simp [Matrix.of_apply, hiq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro j _ hjp
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [Matrix.of_apply, hjp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    conv_rhs => rw [hA_decomp]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Deduce 1 < M.trace
  have hM_trace_gt : 1 < M.trace := by
    have h1 := hM_rep 1
    rw [Matrix.mul_one] at h1
    rw [h1]
    calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm
      _ < r⁻¹ * f 1 := mul_lt_mul_of_pos_left hr_lt (inv_pos.mpr hr_pos)
  -- Deduce ∀ w ∈ measPolytope a, M.mulVec w ∈ symmPrepBody s v via bipolar separation
  have hM_maps : ∀ w ∈ measPolytope a, M.mulVec w ∈ symmPrepBody s v := by
    intro w hw
    by_contra hz_notMem
    obtain ⟨g, c, hg_lt, hc_lt⟩ :=
      geometric_hahn_banach_closed_point (symmPrepBody_convex s v) (symmPrepBody_isClosed s v)
        hz_notMem
    have h0_prep : (0 : Fin d → ℝ) ∈ symmPrepBody s v :=
      zero_mem_symmPrepBody_of_span hd s v hv_span
    have hc_pos : 0 < c := by
      have h0_lt := hg_lt 0 h0_prep
      simpa only [map_zero] using h0_lt
    let u₀ : Fin d → ℝ := fun i => c⁻¹ * g (Pi.single i (1 : ℝ))
    have hu₀_rep : ∀ y : Fin d → ℝ, vecDot u₀ y = c⁻¹ * g y := by
      intro y
      have hy_decomp : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      conv_rhs => rw [hy_decomp]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, vecDot, u₀]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hu₀_polar : u₀ ∈ polarSet (symmPrepBody s v) := by
      intro y hy
      rw [abs_le]
      constructor
      · have hneg : -y ∈ symmPrepBody s v := symmPrepBody_neg_mem hy
        have hlt := hg_lt (-y) hneg
        have hval : vecDot u₀ (-y) < 1 := by
          rw [hu₀_rep (-y)]
          calc c⁻¹ * g (-y) < c⁻¹ * c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc_pos)
            _ = 1 := inv_mul_cancel₀ hc_pos.ne'
        rw [vecDot_neg_right] at hval
        linarith
      · have hlt := hg_lt y hy
        rw [hu₀_rep y]
        have hval : c⁻¹ * g y < 1 := by
          calc c⁻¹ * g y < c⁻¹ * c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc_pos)
            _ = 1 := inv_mul_cancel₀ hc_pos.ne'
        exact hval.le
    have houter_mem : outerProd w u₀ ∈ K :=
      subset_convexHull ℝ S ⟨w, hw, u₀, hu₀_polar, rfl⟩
    have hle_one : vecDot u₀ (M.mulVec w) < 1 := by
      rw [← trace_mul_outerProd, hM_rep (outerProd w u₀)]
      calc r⁻¹ * f (outerProd w u₀) < r⁻¹ * r :=
            mul_lt_mul_of_pos_left (hf_lt _ houter_mem) (inv_pos.mpr hr_pos)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    have hgt_one : 1 < vecDot u₀ (M.mulVec w) := by
      rw [hu₀_rep (M.mulVec w)]
      calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc_pos.ne').symm
        _ < c⁻¹ * g (M.mulVec w) := mul_lt_mul_of_pos_left hc_lt (inv_pos.mpr hc_pos)
    linarith
  -- Contradiction with hTr
  have hM_trace_le : M.trace ≤ 1 := hTr M hM_maps
  linarith

/-! ## Section 5: Non-Vacuity Controls -/

/-- Control: explicit `2 × 2` non-symmetric matrix trace equals its directly expanded Rademacher
average `10`. -/
theorem control_rademacher_trace_d2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3, 5; -2, 7]
    M.trace = 10 ∧
      (2 ^ 2 : ℝ)⁻¹ * ∑ ε : Fin 2 → Bool,
        ∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j) = 10 := by
  intro M
  have htr : M.trace = 10 := by
    simp [M, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have havg : (2 ^ 2 : ℝ)⁻¹ * ∑ ε : Fin 2 → Bool,
      ∑ i, ∑ j, rademacherSign (ε i) * M i j * rademacherSign (ε j) = 10 := by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun ε => (ε 0, ε 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun ε => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, M, Matrix.of_apply, rademacherSign, ite_true,
      Bool.false_eq_true, ite_false]
    norm_num
  exact ⟨htr, havg⟩

/-- Control: explicit `d = 2` Hoeffding tail check on the unit vector `(1/√2, 1/√2)` at `t = √2`,
verifying exact unit norm, exact tail probability `1/2`, and the Hoeffding bound
`1/2 ≤ 2 * exp (-(√2)^2 / 2)`. -/
theorem control_rademacher_tail_d2 :
    let u : Fin 2 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
    vecNormSq u = 1 ∧
      ((Finset.univ.filter (fun ε : Fin 2 → Bool =>
        Real.sqrt 2 ≤ |∑ i, u i * rademacherSign (ε i)|)).card : ℝ) / (2 ^ 2 : ℝ) = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ 2 * Real.exp (-(Real.sqrt 2 ^ 2) / 2) := by
  intro u
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : vecNormSq u = 1 := by
    simp only [vecNormSq, Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_pow, hsq2]
    norm_num
  have hinv_add : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [hsqrt_pos.ne']
    linarith [hsq2]
  have hpred : ∀ ε : Fin 2 → Bool,
      (Real.sqrt 2 ≤ |∑ i, u i * rademacherSign (ε i)|) ↔ ε 0 = ε 1 := by
    intro ε
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases h0 : ε 0 <;> cases h1 : ε 1 <;>
      simp only [rademacherSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
    · -- false, false
      have hsum : -((Real.sqrt 2)⁻¹) + -((Real.sqrt 2)⁻¹) = -Real.sqrt 2 := by linarith [hinv_add]
      rw [hsum, abs_neg, abs_of_pos hsqrt_pos]
      simp
    · -- false, true
      have hsum : -((Real.sqrt 2)⁻¹) + (Real.sqrt 2)⁻¹ = 0 := by ring
      rw [hsum, abs_zero]
      constructor
      · intro h; linarith
      · intro h; cases h
    · -- true, false
      have hsum : (Real.sqrt 2)⁻¹ + -((Real.sqrt 2)⁻¹) = 0 := by ring
      rw [hsum, abs_zero]
      constructor
      · intro h; linarith
      · intro h; cases h
    · -- true, true
      rw [hinv_add, abs_of_pos hsqrt_pos]
      simp
  have hcard : (Finset.univ.filter (fun ε : Fin 2 → Bool =>
      Real.sqrt 2 ≤ |∑ i, u i * rademacherSign (ε i)|)).card = 2 := by
    have hfilt : Finset.univ.filter (fun ε : Fin 2 → Bool =>
        Real.sqrt 2 ≤ |∑ i, u i * rademacherSign (ε i)|) =
        Finset.univ.filter (fun ε : Fin 2 → Bool => ε 0 = ε 1) := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred ε]
    rw [hfilt]
    decide
  have hprob : ((Finset.univ.filter (fun ε : Fin 2 → Bool =>
      Real.sqrt 2 ≤ |∑ i, u i * rademacherSign (ε i)|)).card : ℝ) / (2 ^ 2 : ℝ) = 1 / 2 := by
    rw [hcard]
    norm_num
  have hbound : (1 / 2 : ℝ) ≤ 2 * Real.exp (-(Real.sqrt 2 ^ 2) / 2) := by
    rw [← hprob]
    exact rademacher_tail_bound u hnorm.le hsqrt_pos.le
  exact ⟨hnorm, hprob, hbound⟩

end Contextuality

