module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# PolytopeDefs: Core geometric definitions (polytopes, geometric simplices, unit disk)

Pure convex geometry definitions with no contextuality or quantum vocabulary.
-/

@[expose] public section

namespace Contextuality

/-- A subset `P` of a real vector space `E` is a convex polytope (V-polytope) if it is the convex
hull of a finite set of points. -/
def IsVPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  ∃ V : Finset E, P = convexHull ℝ (V : Set E)

/-- A subset `K` of a real vector space `E` is a geometric simplex if it is the convex hull of a
nonempty finite affinely independent set of points. -/
def IsGeometricSimplex {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → E), AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)

/-- The closed Euclidean unit disk `D₂ = {(u, w) ∈ ℝ² | u² + w² ≤ 1}`, corresponding to the
equatorial real-qubit (rebit) Bloch disk. -/
def unitDisk : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}

lemma zero_mem_unitDisk : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk := by
  simp [unitDisk]

lemma convex_unitDisk : Convex ℝ unitDisk := by
  intro x hx y hy a b ha hb hab
  simp only [unitDisk, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have h1 : 0 ≤ a * b * (x.1 - y.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h2 : 0 ≤ a * b * (x.2 - y.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h3 : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := by nlinarith
  have hid : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 =
      (a + b) * (a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2)) -
      (a * b * (x.1 - y.1) ^ 2 + a * b * (x.2 - y.2) ^ 2) := by ring
  rw [hid, hab, one_mul]
  linarith

end Contextuality
