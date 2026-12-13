module

public import Contextuality.Math.PolytopeDefs
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# PolytopeFaces: Minkowski-Weyl duality, V/H polytopes, faces, facets, and ridges

Pure algebraic convex geometry in arbitrary finite-dimensional real vector spaces (requiring no
topological or inner-product structure):
1. Fourier-Motzkin elimination (`fourier_motzkin_step`, `fourier_motzkin_fin`).
2. Minkowski-Weyl and Farkas duality for cones (`pointedCone_fg_iff_dualFG`,
   `pointedCone_dual_dual_of_fg`) built directly on Mathlib's `PointedCone.DualFG`.
3. Polytope V/H duality (`isVPolytope_iff_isBoundedHPolytope`, `isVPolytope_of_hPolytope_bounded`)
   and irredundant H-representations (`exists_irredundant_hrep`).
4. Polytope face geometry (`IsPolytopeFace`, `minimalFace`, vertices of faces, proper face
   containment in a facet, facet dimension `d - 1`, diamond property / ridge-in-two-facets,
   relative interior barycenters).
5. Low-dimensional simplices (`finrank ≤ 1 → IsGeometricSimplex`) and pyramids over simplices.
-/

@[expose] public section

open Set

namespace Contextuality

/-! ## Section 0: Small Affine & Conic Algebra Helpers -/

section Helpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma affineMap_apply_add (f : E →ᵃ[ℝ] ℝ) (x u : E) : f (x + u) = f x + f.linear u := by
  have h := f.map_vadd x u
  simp only [vadd_eq_add] at h
  rw [add_comm x u, h, add_comm]

lemma affineMap_apply_sub (f : E →ᵃ[ℝ] ℝ) (x y : E) : f x - f y = f.linear (x - y) := by
  have h := affineMap_apply_add f y (x - y)
  rw [add_sub_cancel] at h
  linarith

lemma affineMap_apply_zero_add (f : E →ᵃ[ℝ] ℝ) (x : E) : f x = f.linear x + f 0 := by
  have h := affineMap_apply_add f 0 x
  rw [zero_add] at h
  linarith

lemma affineMap_apply_comb (f : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a + b = 1) (x y : E) :
    f (a • x + b • y) = a * f x + b * f y := by
  rw [affineMap_apply_zero_add f (a • x + b • y), affineMap_apply_zero_add f x,
    affineMap_apply_zero_add f y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  rw [hb]; ring

lemma affineMap_sum_smul {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → E}
    (hsum : ∑ i ∈ s, w i = 1) (f : E →ᵃ[ℝ] ℝ) :
    f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * f (p i) := by
  rw [affineMap_apply_zero_add f (∑ i ∈ s, w i • p i), map_sum]
  simp_rw [map_smul, smul_eq_mul]
  have hf : ∀ i, f (p i) = f.linear (p i) + f 0 := fun i => affineMap_apply_zero_add f (p i)
  simp_rw [hf]
  calc (∑ i ∈ s, w i * f.linear (p i)) + f 0
      = (∑ i ∈ s, w i * f.linear (p i)) + (∑ i ∈ s, w i) * f 0 := by rw [hsum, one_mul]
    _ = (∑ i ∈ s, w i * f.linear (p i)) + ∑ i ∈ s, w i * f 0 := by rw [Finset.sum_mul]
    _ = ∑ i ∈ s, w i * (f.linear (p i) + f 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring

lemma mem_pointedCone_hull_finset {V : Finset E} {x : E} :
    x ∈ PointedCone.hull ℝ (V : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v • v = x := by
  classical
  constructor
  · intro hx
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hsupp, hc_nonneg, rfl⟩
    refine ⟨fun v => c v, fun v _ => hc_nonneg v, ?_⟩
    rw [Finsupp.sum]
    symm
    refine Finset.sum_subset (fun v hv => hsupp hv) fun v _ hv => ?_
    rw [Finsupp.notMem_support_iff.mp hv, zero_smul]
  · rintro ⟨w, hw, rfl⟩
    refine Submodule.sum_mem (PointedCone.hull ℝ (V : Set E)) fun v hv => ?_
    have hvmem : v ∈ PointedCone.hull ℝ (V : Set E) :=
      PointedCone.subset_hull (Finset.mem_coe.mpr hv)
    exact (PointedCone.hull ℝ (V : Set E)).smul_mem (hw v hv) hvmem

lemma exists_dual_ne_zero [FiniteDimensional ℝ E] {u : E} (hu : u ≠ 0) :
    ∃ ℓ : Module.Dual ℝ E, ℓ u ≠ 0 := by
  let b := Module.finBasis ℝ E
  by_contra h
  push Not at h
  apply hu
  apply b.ext_elem
  intro m
  simpa using h (b.coord m)

end Helpers

/-! ## Section 1: Fourier-Motzkin Elimination -/

section FourierMotzkin

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Single-variable Fourier-Motzkin elimination over `ℝ`: projecting a finite system of homogeneous
linear inequalities on `ℝ × W` onto `W` yields a finite system of homogeneous linear inequalities
on `W`. -/
lemma fourier_motzkin_step {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (f : ι → Module.Dual ℝ W) :
    ∃ (S : Finset (Module.Dual ℝ W)),
      ∀ w : W, (∃ t : ℝ, ∀ i : ι, 0 ≤ a i * t + f i w) ↔ ∀ g ∈ S, 0 ≤ g w := by
  classical
  let Izero : Finset ι := Finset.univ.filter (fun i => a i = 0)
  let Ipos : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  let Ineg : Finset ι := Finset.univ.filter (fun i => a i < 0)
  let S₀ : Finset (Module.Dual ℝ W) := Izero.image f
  let S₁ : Finset (Module.Dual ℝ W) :=
    (Finset.product Ipos Ineg).image (fun p => (-a p.2) • f p.1 + a p.1 • f p.2)
  refine ⟨S₀ ∪ S₁, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩ g hg
    rcases Finset.mem_union.mp hg with hg₀ | hg₁
    · rcases Finset.mem_image.mp hg₀ with ⟨i, hi, rfl⟩
      have ha : a i = 0 := (Finset.mem_filter.mp hi).2
      have hti := ht i
      rw [ha, zero_mul, zero_add] at hti
      exact hti
    · rcases Finset.mem_image.mp hg₁ with ⟨⟨i, k⟩, hik, rfl⟩
      have hi : 0 < a i := (Finset.mem_filter.mp (Finset.mem_product.mp hik).1).2
      have hk : a k < 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hik).2).2
      have hti := ht i
      have htk := ht k
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (-a k) * (a i * t + f i w) := mul_nonneg (by linarith) hti
      have h2 : 0 ≤ a i * (a k * t + f k w) := mul_nonneg hi.le htk
      linarith
  · intro hg
    have h₀ : ∀ i ∈ Izero, 0 ≤ f i w := fun i hi =>
      hg (f i) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hi))
    have hpair : ∀ i ∈ Ipos, ∀ k ∈ Ineg, -(f i w) / a i ≤ -(f k w) / a k := by
      intro i hi k hk
      have hai : 0 < a i := (Finset.mem_filter.mp hi).2
      have hak : a k < 0 := (Finset.mem_filter.mp hk).2
      have hmem : (-a k) • f i + a i • f k ∈ S₀ ∪ S₁ :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, k), Finset.mem_product.mpr ⟨hi, hk⟩, rfl⟩)
      have hval := hg _ hmem
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hval
      rw [div_le_iff₀ hai]
      have hneg : 0 < -a k := by linarith
      have hmul : -(f k w) / a k * a i = (f k w * a i) / (-a k) := by
        field_simp
      rw [hmul, le_div_iff₀ hneg]
      linarith
    have hlo : ∀ t : ℝ, (∀ i ∈ Ipos, -(f i w) / a i ≤ t) → ∀ i ∈ Ipos, 0 ≤ a i * t + f i w := by
      intro t ht i hi
      have hai : 0 < a i := (Finset.mem_filter.mp hi).2
      have := (div_le_iff₀ hai).mp (ht i hi)
      linarith
    have hhi : ∀ t : ℝ, (∀ k ∈ Ineg, t ≤ -(f k w) / a k) → ∀ k ∈ Ineg, 0 ≤ a k * t + f k w := by
      intro t ht k hk
      have hak : a k < 0 := (Finset.mem_filter.mp hk).2
      have hneg : 0 < -a k := by linarith
      have h1 : t ≤ f k w / (-a k) := by
        have := ht k hk
        have heq : -(f k w) / a k = f k w / (-a k) := by field_simp
        rwa [heq] at this
      have h2 := (le_div_iff₀ hneg).mp h1
      linarith
    have hall : ∀ t : ℝ, (∀ i ∈ Ipos, -(f i w) / a i ≤ t) → (∀ k ∈ Ineg, t ≤ -(f k w) / a k) →
        ∀ i : ι, 0 ≤ a i * t + f i w := by
      intro t h1 h2 i
      rcases lt_trichotomy (a i) 0 with hlt | heq | hgt
      · exact hhi t h2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · rw [heq, zero_mul, zero_add]
        exact h₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      · exact hlo t h1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    by_cases hIpos : Ipos.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Ipos.exists_max_image (fun i => -(f i w) / a i) hIpos
      refine ⟨-(f i₀ w) / a i₀, hall _ (fun i hi => hmax i hi) (fun k hk => hpair i₀ hi₀ k hk)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hIpos
      by_cases hIneg : Ineg.Nonempty
      · obtain ⟨k₀, hk₀, hmin⟩ := Ineg.exists_min_image (fun k => -(f k w) / a k) hIneg
        refine ⟨-(f k₀ w) / a k₀, hall _ (by simp [hIpos]) (fun k hk => hmin k hk)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hIneg
        refine ⟨0, hall 0 (by simp [hIpos]) (by simp [hIneg])⟩

/-- Multi-variable Fourier-Motzkin elimination over `ℝ`: projecting a finite system of homogeneous
linear inequalities on `(Fin n → ℝ) × W` onto `W` yields a finite system of homogeneous linear
inequalities on `W`. -/
lemma fourier_motzkin_fin : ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : Finset (Module.Dual ℝ ((Fin n → ℝ) × W))),
    ∃ S : Finset (Module.Dual ℝ W),
      ∀ w : W, (∃ t : Fin n → ℝ, ∀ ℓ ∈ L, 0 ≤ ℓ (t, w)) ↔ ∀ g ∈ S, 0 ≤ g w
  | 0, W, _, _, L => by
    classical
    let e : W →ₗ[ℝ] (Fin 0 → ℝ) × W :=
      { toFun := fun w => (Fin.elim0, w)
        map_add' := fun x y => by ext i <;> [exact Fin.elim0 i; rfl]
        map_smul' := fun c x => by ext i <;> [exact Fin.elim0 i; rfl] }
    refine ⟨L.image (fun ℓ => ℓ.comp e), fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨t, ht⟩ g hg
      rcases Finset.mem_image.mp hg with ⟨ℓ, hℓ, rfl⟩
      have hteq : t = Fin.elim0 := funext fun i => Fin.elim0 i
      simpa [e, hteq] using ht ℓ hℓ
    · intro hg
      refine ⟨Fin.elim0, fun ℓ hℓ => ?_⟩
      exact hg (ℓ.comp e) (Finset.mem_image_of_mem _ hℓ)
  | n + 1, W, _, _, L => by
    classical
    let inl : ℝ →ₗ[ℝ] (Fin (n + 1) → ℝ) × W :=
      { toFun := fun r => (Fin.cons r 0, 0)
        map_add' := fun r₁ r₂ => by
          ext i
          · refine Fin.cases ?_ ?_ i <;> simp
          · simp
        map_smul' := fun c r => by
          ext i
          · refine Fin.cases ?_ ?_ i <;> simp
          · simp }
    let inr : (Fin n → ℝ) × W →ₗ[ℝ] (Fin (n + 1) → ℝ) × W :=
      { toFun := fun p => (Fin.cons 0 p.1, p.2)
        map_add' := fun p₁ p₂ => by
          ext i
          · refine Fin.cases ?_ ?_ i <;> simp
          · simp
        map_smul' := fun c p => by
          ext i
          · refine Fin.cases ?_ ?_ i <;> simp
          · simp }
    have hsplit : ∀ (r : ℝ) (t' : Fin n → ℝ) (w : W),
        (Fin.cons r t', w) = inl r + inr (t', w) := by
      intro r t' w
      ext i
      · refine Fin.cases ?_ ?_ i <;> simp [inl, inr]
      · simp [inl, inr]
    obtain ⟨S₁, hS₁⟩ := fourier_motzkin_step (W := (Fin n → ℝ) × W)
      (fun ℓ : L => ℓ.1 (inl 1)) (fun ℓ : L => ℓ.1.comp inr)
    obtain ⟨S, hS⟩ := fourier_motzkin_fin n S₁
    refine ⟨S, fun w => ?_⟩
    rw [← hS w]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.tail t, (hS₁ (Fin.tail t, w)).mp ⟨t 0, fun ℓ => ?_⟩⟩
      have hdecomp : (t, w) = t 0 • inl 1 + inr (Fin.tail t, w) := by
        have h1 : Fin.cons (t 0) (Fin.tail t) = t := Fin.cons_self_tail t
        calc (t, w) = (Fin.cons (t 0) (Fin.tail t), w) := by rw [h1]
          _ = inl (t 0) + inr (Fin.tail t, w) := hsplit (t 0) (Fin.tail t) w
          _ = t 0 • inl 1 + inr (Fin.tail t, w) := by
              rw [← map_smul, smul_eq_mul, mul_one]
      have hval := ht ℓ.1 ℓ.2
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm] at hval
      simpa using hval
    · rintro ⟨t', ht'⟩
      obtain ⟨r, hr⟩ := (hS₁ (t', w)).mpr ht'
      refine ⟨Fin.cons r t', fun ℓ hℓ => ?_⟩
      have hdecomp : (Fin.cons r t', w) = r • inl 1 + inr (t', w) := by
        rw [hsplit r t' w]
        have h2 : inl r = r • inl 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [h2]
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm]
      simpa using hr ⟨ℓ, hℓ⟩

end FourierMotzkin

/-! ## Section 2: Minkowski-Weyl and Farkas Duality for Pointed Cones -/

section MinkowskiWeyl

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski-Weyl (V → H direction):** Every finitely generated pointed cone in a
finite-dimensional real vector space is dually finitely generated (`DualFG`). -/
theorem pointedCone_dualFG_of_fg {C : PointedCone ℝ E} (hC : C.FG) :
    C.DualFG LinearMap.id := by
  classical
  obtain ⟨V, rfl⟩ := hC
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let v : Fin V.card → E := fun k => (eV k : E)
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let L_nonneg : Finset (Module.Dual ℝ ((Fin V.card → ℝ) × E)) :=
    Finset.univ.image (fun k : Fin V.card =>
      { toFun := fun p => p.1 k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  let coordDiff (m : Fin (Module.finrank ℝ E)) : Module.Dual ℝ ((Fin V.card → ℝ) × E) :=
    { toFun := fun p => b.coord m (p.2 - ∑ k : Fin V.card, p.1 k • v k)
      map_add' := fun p q => by
        have hsum : ∑ k : Fin V.card, (p.1 k + q.1 k) • v k =
            (∑ k, p.1 k • v k) + ∑ k, q.1 k • v k := by
          simp_rw [add_smul, Finset.sum_add_distrib]
        have hsub : (p.2 + q.2) - ∑ k, (p.1 k + q.1 k) • v k =
            (p.2 - ∑ k, p.1 k • v k) + (q.2 - ∑ k, q.1 k • v k) := by
          rw [hsum]; abel
        change b.coord m ((p.2 + q.2) - ∑ k, (p.1 k + q.1 k) • v k) = _
        rw [hsub, map_add]
      map_smul' := fun c p => by
        have hsum : ∑ k : Fin V.card, (c * p.1 k) • v k =
            c • ∑ k, p.1 k • v k := by
          rw [Finset.smul_sum]; simp_rw [mul_smul]
        have hsub : c • p.2 - ∑ k, (c * p.1 k) • v k =
            c • (p.2 - ∑ k, p.1 k • v k) := by
          rw [hsum, smul_sub]
        change b.coord m (c • p.2 - ∑ k, (c * p.1 k) • v k) = _
        rw [hsub, map_smul]; rfl }
  let L_pos : Finset (Module.Dual ℝ ((Fin V.card → ℝ) × E)) :=
    Finset.univ.image coordDiff
  let L_neg : Finset (Module.Dual ℝ ((Fin V.card → ℝ) × E)) :=
    Finset.univ.image (fun m => -coordDiff m)
  obtain ⟨S, hS⟩ := fourier_motzkin_fin V.card (L_nonneg ∪ L_pos ∪ L_neg)
  refine ⟨S, ?_⟩
  ext w
  rw [PointedCone.mem_dual]
  change (∀ ⦃f : Module.Dual ℝ E⦄, f ∈ (S : Set (Module.Dual ℝ E)) → 0 ≤ f w) ↔
    w ∈ PointedCone.hull ℝ (V : Set E)
  simp only [Finset.mem_coe]
  rw [← hS w, mem_pointedCone_hull_finset]
  constructor
  · rintro ⟨t, ht⟩
    have ht_nonneg : ∀ k, 0 ≤ t k := fun k => by
      have hmem : { toFun := fun p : (Fin V.card → ℝ) × E => p.1 k
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl } ∈ L_nonneg ∪ L_pos ∪ L_neg :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      exact ht _ hmem
    have hweq : ∑ k : Fin V.card, t k • v k = w := by
      symm
      rw [← sub_eq_zero]
      apply b.ext_elem
      intro m
      have h1 : 0 ≤ coordDiff m (t, w) :=
        ht _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ m))))
      have h2 : 0 ≤ (-coordDiff m) (t, w) :=
        ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
      have hzero : coordDiff m (t, w) = 0 := le_antisymm (by simpa using h2) h1
      simpa [coordDiff] using hzero
    refine ⟨fun x => if hx : x ∈ V then t (eV.symm ⟨x, hx⟩) else 0, fun x hx => by
      simp [hx, ht_nonneg], ?_⟩
    rw [← hweq, ← Finset.sum_attach V]
    symm
    refine Fintype.sum_equiv eV (fun k => t k • v k)
      (fun x : V => (if hx : x.1 ∈ V then t (eV.symm ⟨x.1, hx⟩) else 0) • x.1) fun k => ?_
    simp [v, (eV k).2]
  · rintro ⟨c, hc_nonneg, rfl⟩
    refine ⟨fun k => c (v k), fun ℓ hℓ => ?_⟩
    have hsum_eq : ∑ k : Fin V.card, c (v k) • v k = ∑ x ∈ V, c x • x := by
      rw [← Finset.sum_attach V (fun x => c x • x)]
      exact Fintype.sum_equiv eV (fun k => c (v k) • v k) (fun x => c x.1 • x.1) (fun _ => rfl)
    rcases Finset.mem_union.mp hℓ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
        exact hc_nonneg (v k) (eV k).2
      · rcases Finset.mem_image.mp h2 with ⟨m, _, rfl⟩
        change 0 ≤ b.coord m ((∑ x ∈ V, c x • x) - ∑ k, c (v k) • v k)
        rw [hsum_eq, sub_self, map_zero]
    · rcases Finset.mem_image.mp h3 with ⟨m, _, rfl⟩
      change 0 ≤ -(b.coord m ((∑ x ∈ V, c x • x) - ∑ k, c (v k) • v k))
      rw [hsum_eq, sub_self, map_zero, neg_zero]

/-- **Farkas's Lemma / Bipolar Theorem** for finitely generated pointed cones: the double dual of
a finitely generated pointed cone in a finite-dimensional real vector space is itself. -/
theorem pointedCone_dual_dual_of_fg {C : PointedCone ℝ E} (hC : C.FG) :
    PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip (C : Set E) :
        Set (Module.Dual ℝ E)) = C :=
  (pointedCone_dualFG_of_fg hC).dual_dual_flip

/-- **Minkowski-Weyl (H → V direction):** Every dually finitely generated pointed cone in a
finite-dimensional real vector space is finitely generated (`FG`). -/
theorem pointedCone_fg_of_dualFG {C : PointedCone ℝ E} (hC : C.DualFG LinearMap.id) :
    C.FG := by
  classical
  obtain ⟨S, rfl⟩ := hC
  let D : PointedCone ℝ (Module.Dual ℝ E) := PointedCone.hull ℝ (S : Set (Module.Dual ℝ E))
  have hD_fg : D.FG := Submodule.fg_span S.finite_toSet
  obtain ⟨T', hT'⟩ := pointedCone_dualFG_of_fg hD_fg
  let T : Finset E := T'.image (Module.evalEquiv ℝ E).symm
  have hDT : D = PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip
      (T : Set E) := by
    ext f
    rw [← hT', PointedCone.mem_dual, PointedCone.mem_dual]
    constructor
    · intro hf x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, hg, rfl⟩
      have hgf := hf (Finset.mem_coe.mpr hg)
      simpa [Module.apply_evalEquiv_symm_apply] using hgf
    · intro hf g hg
      have hmem : (Module.evalEquiv ℝ E).symm g ∈ (T : Set E) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hg))
      have hfx := hf hmem
      simpa [Module.apply_evalEquiv_symm_apply] using hfx
  have hCeq : PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
      (S : Set (Module.Dual ℝ E)) = PointedCone.hull ℝ (T : Set E) := by
    calc PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
            (S : Set (Module.Dual ℝ E))
        = PointedCone.dual LinearMap.id (D : Set (Module.Dual ℝ E)) :=
          (PointedCone.dual_hull (p := (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ)) _).symm
      _ = PointedCone.dual LinearMap.id
            (PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip
              (T : Set E) : Set (Module.Dual ℝ E)) := by
          rw [hDT]
      _ = PointedCone.dual LinearMap.id
            (PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip
              (PointedCone.hull ℝ (T : Set E) : Set E) : Set (Module.Dual ℝ E)) := by
          rw [PointedCone.dual_hull
            (p := (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip)]
      _ = PointedCone.hull ℝ (T : Set E) :=
          pointedCone_dual_dual_of_fg (Submodule.fg_span T.finite_toSet)
  rw [hCeq]
  exact Submodule.fg_span T.finite_toSet

/-- **Minkowski-Weyl Theorem:** In a finite-dimensional real vector space, a pointed cone is
finitely generated (V-cone) if and only if it is dually finitely generated (H-cone). -/
theorem pointedCone_fg_iff_dualFG (C : PointedCone ℝ E) :
    C.FG ↔ C.DualFG LinearMap.id :=
  ⟨pointedCone_dualFG_of_fg, pointedCone_fg_of_dualFG⟩

end MinkowskiWeyl

/-! ## Section 3: Polytope V/H Duality and Irredundant H-Representations -/

section PolytopeDuality

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper: every element of `convexHull ℝ (V : Set E)` for a `Finset E` is a `Finset`-indexed
convex combination of elements of `V`. -/
lemma mem_convexHull_finset_iff {V : Finset E} {x : E} :
    x ∈ convexHull ℝ (V : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧ ∑ v ∈ V, w v • v = x := by
  classical
  constructor
  · intro hx
    rw [Finset.convexHull_eq] at hx
    rcases hx with ⟨w, hw, hsum, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hcm
    exact ⟨w, hw, hsum, hcm⟩
  · rintro ⟨w, hw, hsum, rfl⟩
    rw [Finset.convexHull_eq]
    exact ⟨w, hw, hsum, Finset.centerMass_eq_of_sum_1 _ _ hsum⟩

/-- Helper: every linear functional is bounded above on a V-polytope. -/
lemma isVPolytope_bddAbove_linear {P : Set E} (hP : IsVPolytope P) (ℓ : Module.Dual ℝ E) :
    ∃ B : ℝ, ∀ x ∈ P, ℓ x ≤ B := by
  classical
  obtain ⟨V, rfl⟩ := hP
  by_cases hV : V.Nonempty
  · obtain ⟨v₀, _, hv₀⟩ := V.exists_max_image ℓ hV
    refine ⟨ℓ v₀, fun x hx => ?_⟩
    rw [mem_convexHull_finset_iff] at hx
    rcases hx with ⟨w, hw, hsum, rfl⟩
    rw [map_sum]
    calc ∑ v ∈ V, ℓ (w v • v)
        = ∑ v ∈ V, w v * ℓ v := by simp_rw [map_smul, smul_eq_mul]
      _ ≤ ∑ v ∈ V, w v * ℓ v₀ :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hv₀ v hv) (hw v hv)
      _ = (∑ v ∈ V, w v) * ℓ v₀ := (Finset.sum_mul _ _ _).symm
      _ = ℓ v₀ := by rw [hsum, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    subst hV
    exact ⟨0, by simp⟩

/-- Helper: a V-polytope contains no infinite ray `x₀ + t • u` (`u ≠ 0`, `t ≥ 0`). -/
lemma isVPolytope_no_ray [FiniteDimensional ℝ E] {P : Set E} (hP : IsVPolytope P)
    {x₀ u : E} (hu : u ≠ 0) (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • u ∈ P) : False := by
  obtain ⟨ℓ, hℓ⟩ := exists_dual_ne_zero hu
  let φ : Module.Dual ℝ E := if 0 < ℓ u then ℓ else -ℓ
  have hpos : 0 < φ u := by
    dsimp [φ]
    split_ifs with h
    · exact h
    · simp only [LinearMap.neg_apply, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hℓ
  obtain ⟨B, hB⟩ := isVPolytope_bddAbove_linear hP φ
  let t : ℝ := max 0 ((B - φ x₀ + 1) / φ u)
  have ht : 0 ≤ t := le_max_left _ _
  have hle := hB (x₀ + t • u) (hray t ht)
  rw [map_add, map_smul, smul_eq_mul] at hle
  have hmul : B - φ x₀ + 1 ≤ t * φ u := (div_le_iff₀ hpos).mp (le_max_right _ _)
  linarith

/-- Helper: an affine functional `f : E →ᵃ[ℝ] ℝ` attains its maximum on a nonempty V-polytope
at a vertex. -/
lemma isVPolytope_exists_max_affine {V : Finset E} (hV : V.Nonempty) (f : E →ᵃ[ℝ] ℝ) :
    ∃ M : ℝ, (∀ x ∈ convexHull ℝ (V : Set E), f x ≤ M) ∧ ∃ v ∈ V, f v = M := by
  classical
  obtain ⟨v₀, hv₀, hmax⟩ := V.exists_max_image f hV
  refine ⟨f v₀, fun x hx => ?_, v₀, hv₀, rfl⟩
  rw [mem_convexHull_finset_iff] at hx
  rcases hx with ⟨w, hw, hsum, rfl⟩
  rw [affineMap_sum_smul hsum f]
  calc ∑ v ∈ V, w v * f v
      ≤ ∑ v ∈ V, w v * f v₀ :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hmax v hv) (hw v hv)
    _ = (∑ v ∈ V, w v) * f v₀ := (Finset.sum_mul _ _ _).symm
    _ = f v₀ := by rw [hsum, one_mul]

variable [FiniteDimensional ℝ E]

/-- **Polytope V → H Duality:** Every V-polytope in a finite-dimensional real vector space is the
intersection of finitely many closed affine half-spaces. -/
theorem isVPolytope_exists_hrep {P : Set E} (hP : IsVPolytope P) :
    ∃ (F : Finset (E →ᵃ[ℝ] ℝ)), P = {x : E | ∀ f ∈ F, 0 ≤ f x} := by
  classical
  obtain ⟨V, rfl⟩ := hP
  let lifted : Finset (ℝ × E) := V.image (fun v => (1, v))
  let K : PointedCone ℝ (ℝ × E) := PointedCone.hull ℝ (lifted : Set (ℝ × E))
  have hK_fg : K.FG := Submodule.fg_span lifted.finite_toSet
  obtain ⟨S, hS⟩ := pointedCone_dualFG_of_fg hK_fg
  let toAff (φ : Module.Dual ℝ (ℝ × E)) : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x => φ (1, x)
      linear := φ.comp (LinearMap.inr ℝ ℝ E)
      map_vadd' := fun p v => by
        change φ ((1 : ℝ), v + p) = φ ((0 : ℝ), v) + φ ((1 : ℝ), p)
        have hpair : ((1 : ℝ), v + p) = ((0 : ℝ), v) + ((1 : ℝ), p) := by
          ext <;> simp
        rw [hpair, map_add] }
  refine ⟨S.image toAff, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hmemK : (1, x) ∈ K ↔ x ∈ convexHull ℝ (V : Set E) := by
    rw [mem_pointedCone_hull_finset, mem_convexHull_finset_iff]
    constructor
    · rintro ⟨w, hw, hsum⟩
      refine ⟨fun v => w (1, v), fun v hv => hw (1, v) (Finset.mem_image_of_mem _ hv), ?_, ?_⟩
      · have h1 := congrArg Prod.fst hsum
        rw [Prod.fst_sum, Finset.sum_image (fun a _ b _ hab => by simpa using hab)] at h1
        simpa using h1
      · have h2 := congrArg Prod.snd hsum
        rw [Prod.snd_sum, Finset.sum_image (fun a _ b _ hab => by simpa using hab)] at h2
        simpa using h2
    · rintro ⟨w, hw, hsum1, hsumv⟩
      refine ⟨fun p => w p.2, fun p hp => ?_, ?_⟩
      · rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        exact hw v hv
      · rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
        ext
        · simp [Prod.fst_sum, hsum1]
        · simp [Prod.snd_sum, hsumv]
  rw [← hmemK, ← hS, PointedCone.mem_dual]
  simp [toAff]

/-- **Polytope H → V Duality (recession-cone form):** A finite intersection of closed affine
half-spaces with trivial recession cone is a V-polytope. -/
theorem isVPolytope_of_hPolytope_recession_zero (F : Finset (E →ᵃ[ℝ] ℝ))
    (hrec : ∀ v : E, (∀ f ∈ F, 0 ≤ f.linear v) → v = 0) :
    IsVPolytope {x : E | ∀ f ∈ F, 0 ≤ f x} := by
  classical
  let φ_t : Module.Dual ℝ (ℝ × E) := LinearMap.fst ℝ ℝ E
  let toDual (f : E →ᵃ[ℝ] ℝ) : Module.Dual ℝ (ℝ × E) :=
    { toFun := fun p => f.linear p.2 + f 0 * p.1
      map_add' := fun p q => by simp [map_add]; ring
      map_smul' := fun c p => by simp [map_smul]; ring }
  let S : Finset (Module.Dual ℝ (ℝ × E)) := insert φ_t (F.image toDual)
  let K : PointedCone ℝ (ℝ × E) := PointedCone.dual LinearMap.id (S : Set _)
  have hK_fg : K.FG := pointedCone_fg_of_dualFG ⟨S, rfl⟩
  obtain ⟨G, hG⟩ := hK_fg
  have hK_mem : ∀ p : ℝ × E, p ∈ K ↔ 0 ≤ p.1 ∧ ∀ f ∈ F, 0 ≤ f.linear p.2 + f 0 * p.1 := by
    intro p
    simp only [K, PointedCone.mem_dual, S, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, Finset.mem_image, LinearMap.id_apply]
    constructor
    · intro h
      refine ⟨h (Or.inl rfl), fun f hf => h (Or.inr ⟨f, hf, rfl⟩)⟩
    · rintro ⟨ht, hf⟩ _ (rfl | ⟨f, hfm, rfl⟩)
      · exact ht
      · exact hf f hfm
  have hG_sub : ∀ g ∈ G, g ∈ K := fun g hg => hG ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hg)
  have hG_zero : ∀ g ∈ G, g.1 = 0 → g = 0 := by
    intro g hg hg1
    have hgm := (hK_mem g).mp (hG_sub g hg)
    have hv : g.2 = 0 := hrec g.2 fun f hf => by
      have := hgm.2 f hf
      rwa [hg1, mul_zero, add_zero] at this
    ext <;> assumption
  let Gpos : Finset (ℝ × E) := G.filter (fun g => 0 < g.1)
  let V : Finset E := Gpos.image (fun g => g.1⁻¹ • g.2)
  refine ⟨V, ?_⟩
  ext x
  constructor
  · intro hx
    have h1x : (1, x) ∈ K := (hK_mem (1, x)).mpr ⟨zero_le_one, fun f hf => by
      have hfx := hx f hf
      rw [affineMap_apply_zero_add f x] at hfx
      linarith⟩
    rw [← hG, mem_pointedCone_hull_finset] at h1x
    rcases h1x with ⟨c, hc_nonneg, hsum_G⟩
    have hsum_Gpos : ∑ g ∈ Gpos, c g • g = (1, x) := by
      rw [← hsum_G]
      refine Finset.sum_subset (Finset.filter_subset _ G) fun g hg hgnot => ?_
      have hg1_nonneg : 0 ≤ g.1 := ((hK_mem g).mp (hG_sub g hg)).1
      have hg1_le : g.1 ≤ 0 := by
        by_contra hlt
        exact hgnot (Finset.mem_filter.mpr ⟨hg, not_le.mp hlt⟩)
      have hg0 : g = 0 := hG_zero g hg (le_antisymm hg1_le hg1_nonneg)
      rw [hg0, smul_zero]
    let w_g : ℝ × E → ℝ := fun g => c g * g.1
    have hw_nonneg : ∀ g ∈ Gpos, 0 ≤ w_g g := fun g hg =>
      mul_nonneg (hc_nonneg g (Finset.mem_filter.mp hg).1) (Finset.mem_filter.mp hg).2.le
    have hsum_w : ∑ g ∈ Gpos, w_g g = 1 := by
      have := congrArg Prod.fst hsum_Gpos
      simpa [Prod.fst_sum, w_g, smul_eq_mul] using this
    have hsum_v : ∑ g ∈ Gpos, w_g g • (g.1⁻¹ • g.2) = x := by
      have := congrArg Prod.snd hsum_Gpos
      rw [Prod.snd_sum] at this
      dsimp only at this
      rw [← this]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgpos : 0 < g.1 := (Finset.mem_filter.mp hg).2
      simp only [w_g, Prod.smul_snd, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hgpos.ne', mul_one]
    rw [← hsum_v]
    exact (convex_convexHull ℝ (V : Set E)).sum_mem hw_nonneg hsum_w fun g hg =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
  · intro hx
    have hV_sub : (V : Set E) ⊆ {x : E | ∀ f ∈ F, 0 ≤ f x} := by
      intro v hv f hf
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨g, hg, rfl⟩
      have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
      have hgpos : 0 < g.1 := (Finset.mem_filter.mp hg).2
      have hgm := ((hK_mem g).mp (hG_sub g hgG)).2 f hf
      rw [affineMap_apply_zero_add f, map_smul, smul_eq_mul]
      have hmul : 0 ≤ g.1⁻¹ * (f.linear g.2 + f 0 * g.1) :=
        mul_nonneg (inv_nonneg.mpr hgpos.le) hgm
      have heq : g.1⁻¹ * (f.linear g.2 + f 0 * g.1) = g.1⁻¹ * f.linear g.2 + f 0 := by
        field_simp [hgpos.ne']
      linarith
    have hconv : Convex ℝ {x : E | ∀ f ∈ F, 0 ≤ f x} := by
      intro x hx y hy a b ha hb hab f hf
      rw [affineMap_apply_comb f hab x y]
      exact add_nonneg (mul_nonneg ha (hx f hf)) (mul_nonneg hb (hy f hf))
    exact convexHull_min hV_sub hconv hx

/-- **Polytope H → V Duality (boundedness form):** A finite intersection of closed affine
half-spaces on which every linear functional is bounded above is a V-polytope. -/
theorem isVPolytope_of_hPolytope_bounded (F : Finset (E →ᵃ[ℝ] ℝ))
    (hbdd : ∀ ℓ : Module.Dual ℝ E, ∃ B : ℝ, ∀ x ∈ {x : E | ∀ f ∈ F, 0 ≤ f x}, ℓ x ≤ B) :
    IsVPolytope {x : E | ∀ f ∈ F, 0 ≤ f x} := by
  by_cases hne : ({x : E | ∀ f ∈ F, 0 ≤ f x}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    apply isVPolytope_of_hPolytope_recession_zero F
    intro v hv
    by_contra hv0
    obtain ⟨ℓ, hℓ⟩ := exists_dual_ne_zero hv0
    let φ : Module.Dual ℝ E := if 0 < ℓ v then ℓ else -ℓ
    have hpos : 0 < φ v := by
      dsimp [φ]
      split_ifs with h
      · exact h
      · simp only [LinearMap.neg_apply, neg_pos]
        exact lt_of_le_of_ne (not_lt.mp h) hℓ
    obtain ⟨B, hB⟩ := hbdd φ
    let t : ℝ := max 0 ((B - φ x₀ + 1) / φ v)
    have ht : 0 ≤ t := le_max_left _ _
    have hmem : x₀ + t • v ∈ {x : E | ∀ f ∈ F, 0 ≤ f x} := by
      intro f hf
      rw [affineMap_apply_add, map_smul, smul_eq_mul]
      exact add_nonneg (hx₀ f hf) (mul_nonneg ht (hv f hf))
    have hle := hB _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hmul : B - φ x₀ + 1 ≤ t * φ v := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨∅, by simp⟩

/-- **Polytope V/H Duality:** In a finite-dimensional real vector space, a set `P` is a V-polytope
if and only if it is a finite intersection of closed affine half-spaces on which every linear
functional is bounded above. -/
theorem isVPolytope_iff_isBoundedHPolytope (P : Set E) :
    IsVPolytope P ↔
      (∃ F : Finset (E →ᵃ[ℝ] ℝ), P = {x : E | ∀ f ∈ F, 0 ≤ f x}) ∧
      (∀ ℓ : Module.Dual ℝ E, ∃ B : ℝ, ∀ x ∈ P, ℓ x ≤ B) :=
  ⟨fun hP => ⟨isVPolytope_exists_hrep hP, isVPolytope_bddAbove_linear hP⟩,
   fun ⟨⟨F, hF⟩, hbdd⟩ => hF ▸ isVPolytope_of_hPolytope_bounded F (hF ▸ hbdd)⟩

omit [FiniteDimensional ℝ E] in
/-- Helper: an affine functional vanishing on `P` vanishes on `affineSpan ℝ P`. -/
lemma affineMap_eq_zero_on_affineSpan {P : Set E} {f : E →ᵃ[ℝ] ℝ}
    (hf : ∀ x ∈ P, f x = 0) : ∀ x ∈ affineSpan ℝ P, f x = 0 := by
  intro x hx
  have hle : affineSpan ℝ P ≤ AffineSubspace.comap f (affineSpan ℝ ({(0 : ℝ)} : Set ℝ)) := by
    rw [affineSpan_le]
    intro p hp
    simp [hf p hp]
  have hmem := hle hx
  simpa [AffineSubspace.mem_comap] using hmem

omit [FiniteDimensional ℝ E] in
/-- **Irredundant H-Representation within `affineSpan ℝ P`:**
Given a set `P` represented inside `affineSpan ℝ P` by a finite set of affine inequalities `F₀`
that are strictly positive somewhere on `P`, there exists a minimal subset `J ⊆ F₀` defining `P`
inside `affineSpan ℝ P` such that removing any `f ∈ J` strictly enlarges the set. -/
lemma exists_irredundant_hrep_of_hrep {P : Set E} (F₀ : Finset (E →ᵃ[ℝ] ℝ))
    (hrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ F₀, 0 ≤ f x})
    (hpos : ∀ f ∈ F₀, ∃ p ∈ P, 0 < f p) :
    ∃ J : Finset (E →ᵃ[ℝ] ℝ), J ⊆ F₀ ∧
      P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x} ∧
      (∀ f ∈ J, ∃ p ∈ P, 0 < f p) ∧
      (∀ f ∈ J, ∃ q ∈ affineSpan ℝ P, f q < 0 ∧ ∀ g ∈ J, g ≠ f → 0 ≤ g q) := by
  classical
  let valid : Finset (Finset (E →ᵃ[ℝ] ℝ)) :=
    F₀.powerset.filter (fun J => P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x})
  have hvalid_ne : valid.Nonempty :=
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hrep⟩⟩
  obtain ⟨J, hJmem, hJmin⟩ := valid.exists_min_image Finset.card hvalid_ne
  have hJsub : J ⊆ F₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJmem).1
  have hJrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x} :=
    (Finset.mem_filter.mp hJmem).2
  refine ⟨J, hJsub, hJrep, fun f hf => hpos f (hJsub hf), fun f hf => ?_⟩
  by_contra hno
  push Not at hno
  let J' := J.erase f
  have hJ'sub : J' ⊆ F₀ := (Finset.erase_subset f J).trans hJsub
  have hJ'rep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ g ∈ J', 0 ≤ g x} := by
    ext x
    have hxJ : x ∈ P ↔ x ∈ affineSpan ℝ P ∧ ∀ g ∈ J, 0 ≤ g x := Set.ext_iff.mp hJrep x
    rw [hxJ]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxA, h⟩
      exact ⟨hxA, fun g hg => h g (Finset.mem_of_mem_erase hg)⟩
    · rintro ⟨hxA, h⟩
      refine ⟨hxA, fun g hg => ?_⟩
      by_cases hgf : g = f
      · subst hgf
        by_contra hlt
        push Not at hlt
        obtain ⟨k, hk, hkf, hkneg⟩ := hno x hxA hlt
        exact absurd (h k (Finset.mem_erase.mpr ⟨hkf, hk⟩)) (not_le.mpr hkneg)
      · exact h g (Finset.mem_erase.mpr ⟨hgf, hg⟩)
  have hJ'mem : J' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ'sub, hJ'rep⟩
  have hcard := hJmin J' hJ'mem
  have hlt : J'.card < J.card := Finset.card_erase_lt_of_mem hf
  omega

/-- Every V-polytope `P` admits an irredundant H-representation inside `affineSpan ℝ P`. -/
theorem exists_irredundant_hrep {P : Set E} (hP : IsVPolytope P) :
    ∃ J : Finset (E →ᵃ[ℝ] ℝ),
      P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x} ∧
      (∀ f ∈ J, ∃ p ∈ P, 0 < f p) ∧
      (∀ f ∈ J, ∃ q ∈ affineSpan ℝ P, f q < 0 ∧ ∀ g ∈ J, g ≠ f → 0 ≤ g q) := by
  classical
  obtain ⟨F, hF⟩ := isVPolytope_exists_hrep hP
  let F₀ : Finset (E →ᵃ[ℝ] ℝ) := F.filter (fun f => ∃ p ∈ P, 0 < f p)
  have hrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ F₀, 0 ≤ f x} := by
    ext x
    constructor
    · intro hx
      refine ⟨subset_affineSpan ℝ P hx, fun f hf => ?_⟩
      have hfx : x ∈ {x | ∀ g ∈ F, 0 ≤ g x} := hF ▸ hx
      exact hfx f (Finset.mem_filter.mp hf).1
    · rintro ⟨hxA, hxF₀⟩
      rw [hF]
      intro f hf
      by_cases hpos : ∃ p ∈ P, 0 < f p
      · exact hxF₀ f (Finset.mem_filter.mpr ⟨hf, hpos⟩)
      · push Not at hpos
        have hzero : ∀ p ∈ P, f p = 0 := fun p hp =>
          le_antisymm (hpos p hp) ((hF ▸ hp) f hf)
        rw [affineMap_eq_zero_on_affineSpan hzero x hxA]
  obtain ⟨J, _, h1, h2, h3⟩ := exists_irredundant_hrep_of_hrep F₀ hrep
    (fun f hf => (Finset.mem_filter.mp hf).2)
  exact ⟨J, h1, h2, h3⟩

end PolytopeDuality

/-! ## Section 4: Polytope Faces, Facets, Ridges, and Diamond Property -/

section PolytopeFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A face of a polytope `P` is a convex extreme subset of `P`. -/
def IsPolytopeFace (P F : Set E) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ P F

/-- The minimal face of `P` containing a subset `S ⊆ P` is the intersection of all faces of `P`
containing `S`. -/
def minimalFace (P S : Set E) : Set E :=
  ⋂₀ {F : Set E | IsPolytopeFace P F ∧ S ⊆ F}

lemma isPolytopeFace_self {P : Set E} (hP : Convex ℝ P) : IsPolytopeFace P P :=
  ⟨hP, IsExtreme.refl ℝ P⟩

lemma isPolytopeFace_trans {P F G : Set E} (hPF : IsPolytopeFace P F)
    (hFG : IsPolytopeFace F G) : IsPolytopeFace P G :=
  ⟨hFG.1, hPF.2.trans hFG.2⟩

lemma isPolytopeFace_inter {P F₁ F₂ : Set E} (h₁ : IsPolytopeFace P F₁)
    (h₂ : IsPolytopeFace P F₂) : IsPolytopeFace P (F₁ ∩ F₂) :=
  ⟨h₁.1.inter h₂.1, h₁.2.inter h₂.2⟩

lemma isPolytopeFace_minimalFace {P S : Set E} (hP : Convex ℝ P) (hSP : S ⊆ P) :
    IsPolytopeFace P (minimalFace P S) := by
  have hne : ({F : Set E | IsPolytopeFace P F ∧ S ⊆ F}).Nonempty :=
    ⟨P, isPolytopeFace_self hP, hSP⟩
  refine ⟨convex_sInter fun F hF => hF.1.1, isExtreme_sInter hne fun F hF => hF.1.2⟩

lemma subset_minimalFace {P S : Set E} : S ⊆ minimalFace P S :=
  Set.subset_sInter fun _ hF => hF.2

lemma minimalFace_subset {P S F : Set E} (hF : IsPolytopeFace P F) (hSF : S ⊆ F) :
    minimalFace P S ⊆ F :=
  Set.sInter_subset_of_mem ⟨hF, hSF⟩

lemma minimalFace_eq_of_face {P H S : Set E} (hPH : IsPolytopeFace P H) (hSH : S ⊆ H) :
    minimalFace P S = minimalFace H S := by
  apply Set.Subset.antisymm
  · refine Set.subset_sInter fun F ⟨hHF, hSF⟩ => ?_
    exact minimalFace_subset (isPolytopeFace_trans hPH hHF) hSF
  · refine Set.subset_sInter fun F ⟨hPF, hSF⟩ => ?_
    have hFH : IsPolytopeFace H (F ∩ H) :=
      ⟨hPF.1.inter hPH.1, (hPF.2.inter hPH.2).mono hPH.2.subset Set.inter_subset_right⟩
    exact (minimalFace_subset hFH (Set.subset_inter hSF hSH)).trans Set.inter_subset_left

/-- An exposed face `{x ∈ P | f x = 0}` cut out by a nonnegative affine functional `f` on `P`
is a face of `P`. -/
lemma isPolytopeFace_exposed_zero {P : Set E} (hP : Convex ℝ P) (f : E →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ P, 0 ≤ f x) :
    IsPolytopeFace P {x ∈ P | f x = 0} := by
  refine ⟨?_, ⟨fun x hx => hx.1, ?_⟩⟩
  · intro x ⟨hxP, hfx⟩ y ⟨hyP, hfy⟩ a b ha hb hab
    refine ⟨hP hxP hyP ha hb hab, ?_⟩
    rw [affineMap_apply_comb f hab x y, hfx, hfy]; ring
  · intro x hxP y hyP z ⟨_, hfz⟩ hzxy
    rcases hzxy with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hxP, ?_⟩
    rw [affineMap_apply_comb f hab x y] at hfz
    have h1 : 0 ≤ a * f x := mul_nonneg ha.le (hf x hxP)
    have h2 : 0 ≤ b * f y := mul_nonneg hb.le (hf y hyP)
    have hax : a * f x = 0 := by linarith
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'

/-- If a strictly positive convex combination of points of `P` lies in a face `F` of `P`,
then every point in the combination lies in `F`. -/
lemma mem_face_of_pos_convex_comb {P F : Set E} (hP : Convex ℝ P) (hF : IsPolytopeFace P F)
    {s : Finset E} {w : E → ℝ} (hsP : ∀ v ∈ s, v ∈ P) (hw : ∀ v ∈ s, 0 < w v)
    (hsum : ∑ v ∈ s, w v = 1) (hmem : ∑ v ∈ s, w v • v ∈ F) :
    ∀ v ∈ s, v ∈ F := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => intro v hv; exact absurd hv (Finset.notMem_empty v)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have ha_pos : 0 < w a := hw a (Finset.mem_insert_self a t)
      have ht_sum_pos : 0 < ∑ v ∈ t, w v :=
        Finset.sum_pos (fun v hv => hw v (Finset.mem_insert_of_mem hv)) ht
      have hsum' : w a + ∑ v ∈ t, w v = 1 := by
        simpa [Finset.sum_insert hat] using hsum
      let S := ∑ v ∈ t, w v
      let y := ∑ v ∈ t, (w v / S) • v
      have hdiv_sum : ∑ v ∈ t, w v / S = 1 := by
        rw [← Finset.sum_div, div_self ht_sum_pos.ne']
      have hyP : y ∈ P :=
        hP.sum_mem (fun v hv => div_nonneg (hw v (Finset.mem_insert_of_mem hv)).le ht_sum_pos.le)
          hdiv_sum (fun v hv => hsP v (Finset.mem_insert_of_mem hv))
      have hcomb : w a • a + S • y = ∑ v ∈ insert a t, w v • v := by
        rw [Finset.sum_insert hat]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ ht_sum_pos.ne']
      have hseg : w a • a + S • y ∈ openSegment ℝ a y :=
        ⟨w a, S, ha_pos, ht_sum_pos, hsum', rfl⟩
      rw [hcomb] at hseg
      have haF : a ∈ F := hF.2.left_mem_of_mem_openSegment (hsP a (Finset.mem_insert_self a t))
        hyP hmem hseg
      have hyF : y ∈ F := hF.2.right_mem_of_mem_openSegment (hsP a (Finset.mem_insert_self a t))
        hyP hmem hseg
      have htF : ∀ v ∈ t, v ∈ F := ih
        (fun v hv => hsP v (Finset.mem_insert_of_mem hv))
        (fun v hv => div_pos (hw v (Finset.mem_insert_of_mem hv)) ht_sum_pos)
        hdiv_sum hyF
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvt
      · exact haF
      · exact htF v hvt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      rw [Finset.sum_insert hat, Finset.sum_empty, add_zero] at hsum hmem
      rw [hsum, one_smul] at hmem
      intro v hv
      have hva : v = a := by simpa using hv
      rw [hva]
      exact hmem

/-- Every face of a V-polytope `P = convexHull ℝ V` is the convex hull of the subset of `V`
lying in `F`. -/
lemma face_eq_convexHull_subset {V : Finset E} {F : Set E}
    (hF : IsPolytopeFace (convexHull ℝ (V : Set E)) F) :
    ∃ VF : Finset E, VF ⊆ V ∧ (∀ v ∈ VF, v ∈ F) ∧ F = convexHull ℝ (VF : Set E) := by
  classical
  let VF := V.filter (fun v => v ∈ F)
  refine ⟨VF, Finset.filter_subset _ V, fun v hv => (Finset.mem_filter.mp hv).2, ?_⟩
  apply Set.Subset.antisymm
  · intro x hxF
    have hxP : x ∈ convexHull ℝ (V : Set E) := hF.2.subset hxF
    rw [mem_convexHull_finset_iff] at hxP
    rcases hxP with ⟨w, hw, hsum, rfl⟩
    let s := V.filter (fun v => 0 < w v)
    have hs_sub : s ⊆ V := Finset.filter_subset _ V
    have hsum_s : ∑ v ∈ s, w v = 1 := by
      rw [← hsum]
      refine Finset.sum_subset hs_sub fun v hv hvnot => ?_
      have hwv := hw v hv
      have : ¬ 0 < w v := fun h => hvnot (Finset.mem_filter.mpr ⟨hv, h⟩)
      linarith
    have hsum_v : ∑ v ∈ s, w v • v = ∑ v ∈ V, w v • v := by
      refine Finset.sum_subset hs_sub fun v hv hvnot => ?_
      have hwv := hw v hv
      have : ¬ 0 < w v := fun h => hvnot (Finset.mem_filter.mpr ⟨hv, h⟩)
      have h0 : w v = 0 := by linarith
      rw [h0, zero_smul]
    have hsF : ∀ v ∈ s, v ∈ F := mem_face_of_pos_convex_comb (convex_convexHull ℝ _) hF
      (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (hs_sub hv)))
      (fun v hv => (Finset.mem_filter.mp hv).2)
      hsum_s (hsum_v ▸ hxF)
    rw [← hsum_v]
    refine (convex_convexHull ℝ _).sum_mem
      (fun v hv => (Finset.mem_filter.mp hv).2.le) hsum_s fun v hv => ?_
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs_sub hv, hsF v hv⟩))
  · refine convexHull_min (fun v hv => (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2) hF.1

/-- Every face of a V-polytope is a V-polytope. -/
lemma isVPolytope_of_face {P F : Set E} (hP : IsVPolytope P) (hF : IsPolytopeFace P F) :
    IsVPolytope F := by
  obtain ⟨V, rfl⟩ := hP
  obtain ⟨VF, _, _, hFeq⟩ := face_eq_convexHull_subset hF
  exact ⟨VF, hFeq⟩

/-- Barycenter of a nonempty finset `V`: `(1 / |V|) • ∑ v ∈ V, v`. -/
noncomputable def finsetBarycenter (V : Finset E) : E :=
  ∑ v ∈ V, ((V.card : ℝ)⁻¹) • v

lemma finsetBarycenter_mem_convexHull {V : Finset E} (hV : V.Nonempty) :
    finsetBarycenter V ∈ convexHull ℝ (V : Set E) := by
  have hcard : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  rw [mem_convexHull_finset_iff]
  refine ⟨fun _ => (V.card : ℝ)⁻¹, fun _ _ => inv_nonneg.mpr hcard.le, ?_, rfl⟩
  simp [hcard.ne']

/-- Any face of `P` containing the barycenter of a nonempty face `F` of `P` contains all of `F`. -/
lemma exists_face_barycenter {P F : Set E} (hP : IsVPolytope P)
    (hF : IsPolytopeFace P F) (hFne : F.Nonempty) :
    ∃ x ∈ F, ∀ G' : Set E, IsPolytopeFace P G' → x ∈ G' → F ⊆ G' := by
  obtain ⟨V, rfl⟩ := hP
  obtain ⟨VF, hVFsub, _, hFeq⟩ := face_eq_convexHull_subset hF
  have hVFne : VF.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hFeq
    exact hFne.ne_empty hFeq
  have hcard : (0 : ℝ) < VF.card := Nat.cast_pos.mpr hVFne.card_pos
  refine ⟨finsetBarycenter VF, hFeq ▸ finsetBarycenter_mem_convexHull hVFne, fun G' hG' hmem => ?_⟩
  have hVF_sub : ∀ v ∈ VF, v ∈ G' := mem_face_of_pos_convex_comb (convex_convexHull ℝ _) hG'
    (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (hVFsub hv)))
    (fun _ _ => inv_pos.mpr hcard)
    (by simp [hcard.ne'])
    hmem
  rw [hFeq]
  exact convexHull_min (fun v hv => hVF_sub v (Finset.mem_coe.mp hv)) hG'.1

/-- Every nonempty convex set with an H-representation `J` where each `f ∈ J` is strictly positive
somewhere on `P` has a relative interior point `z ∈ P` strictly positive for all `f ∈ J`. -/
lemma exists_strict_interior_point {P : Set E} (hP : Convex ℝ P) (hne : P.Nonempty)
    {J : Finset (E →ᵃ[ℝ] ℝ)}
    (hnonneg : ∀ f ∈ J, ∀ x ∈ P, 0 ≤ f x)
    (hpos : ∀ f ∈ J, ∃ p ∈ P, 0 < f p) :
    ∃ z ∈ P, ∀ f ∈ J, 0 < f z := by
  classical
  by_cases hJ : J.Nonempty
  · choose p hpP hpf using hpos
    have hcard : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJ.card_pos
    let z : E := ∑ f ∈ J.attach, ((J.card : ℝ)⁻¹) • p f.1 f.2
    have hsum1 : ∑ _f ∈ J.attach, (J.card : ℝ)⁻¹ = 1 := by
      simp [hcard.ne']
    have hzP : z ∈ P :=
      hP.sum_mem (fun _ _ => inv_nonneg.mpr hcard.le) hsum1 (fun f _ => hpP f.1 f.2)
    refine ⟨z, hzP, fun f hf => ?_⟩
    rw [affineMap_sum_smul hsum1 f]
    refine Finset.sum_pos' (fun g _ => mul_nonneg (inv_nonneg.mpr hcard.le)
      (hnonneg f hf _ (hpP g.1 g.2))) ⟨⟨f, hf⟩, Finset.mem_attach _ _, ?_⟩
    exact mul_pos (inv_pos.mpr hcard) (hpf f hf)
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, by simp [hJ]⟩

/-- Every nonempty proper face of a V-polytope `P` is contained in `{x ∈ P | f x = 0}` for some
`f ∈ J` in an H-representation of `P`. -/
lemma proper_face_subset_facet {P F : Set E} (hP : IsVPolytope P)
    {J : Finset (E →ᵃ[ℝ] ℝ)}
    (hrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x})
    (hF : IsPolytopeFace P F) (hFne : F.Nonempty) (hFproper : F ≠ P) :
    ∃ f ∈ J, F ⊆ {x ∈ P | f x = 0} := by
  classical
  have hPconv : Convex ℝ P := by
    obtain ⟨V, rfl⟩ := hP; exact convex_convexHull ℝ _
  obtain ⟨xF, hxF, hmin⟩ := exists_face_barycenter hP hF hFne
  have hnot_all_pos : ¬ (∀ f ∈ J, 0 < f xF) := by
    intro hall
    apply hFproper
    apply Set.Subset.antisymm hF.2.subset
    intro y hyP
    have hyA : y ∈ affineSpan ℝ P := subset_affineSpan ℝ _ hyP
    have hxA : xF ∈ affineSpan ℝ P := subset_affineSpan ℝ _ (hF.2.subset hxF)
    let M : ℝ := 1 + ∑ f ∈ J, |f.linear (xF - y)|
    have hMpos : 0 < M := by
      have hnonneg : 0 ≤ ∑ f ∈ J, |f.linear (xF - y)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ J, 0 ≤ f xF + ε * f.linear (xF - y) := by
      by_cases hJ : J.Nonempty
      · obtain ⟨f₀, hf₀, hmin_f⟩ := J.exists_min_image (fun f => f xF) hJ
        refine ⟨f₀ xF / M, div_pos (hall f₀ hf₀) hMpos, fun f hf => ?_⟩
        have hle : |f.linear (xF - y)| ≤ M := by
          have hterm : |f.linear (xF - y)| ≤ ∑ g ∈ J, |g.linear (xF - y)| :=
            Finset.single_le_sum (f := fun g : E →ᵃ[ℝ] ℝ => |g.linear (xF - y)|)
              (fun _ _ => abs_nonneg _) hf
          linarith
        have h1 : f₀ xF / M * |f.linear (xF - y)| ≤ f₀ xF := by
          calc f₀ xF / M * |f.linear (xF - y)|
              ≤ f₀ xF / M * M := mul_le_mul_of_nonneg_left hle (div_pos (hall f₀ hf₀) hMpos).le
            _ = f₀ xF := div_mul_cancel₀ _ hMpos.ne'
        have h2 : -(f₀ xF / M * |f.linear (xF - y)|) ≤ f₀ xF / M * f.linear (xF - y) := by
          have := neg_abs_le (f.linear (xF - y))
          have hposε : 0 ≤ f₀ xF / M := (div_pos (hall f₀ hf₀) hMpos).le
          nlinarith
        have h3 : f₀ xF ≤ f xF := hmin_f f hf
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ
        exact ⟨1, zero_lt_one, by simp [hJ]⟩
    obtain ⟨ε, hεpos, hε⟩ := hε_exists
    let y' : E := xF + ε • (xF - y)
    have hy'A : y' ∈ affineSpan ℝ P := by
      have hdir : xF - y ∈ (affineSpan ℝ P).direction :=
        AffineSubspace.vsub_mem_direction hxA hyA
      have := AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ P).direction.smul_mem ε hdir) hxA
      simpa [y', vadd_eq_add, add_comm] using this
    have hy'P : y' ∈ P := by
      have : y' ∈ {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x} := by
        refine ⟨hy'A, fun f hf => ?_⟩
        rw [affineMap_apply_add, map_smul, smul_eq_mul]
        exact hε f hf
      exact hrep.symm ▸ this
    have hseg : xF ∈ openSegment ℝ y y' := by
      refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hεpos (by linarith),
        div_pos zero_lt_one (by linarith), ?_, ?_⟩
      · field_simp; ring
      · simp only [y', smul_add, smul_sub, smul_smul]
        have h1 : ε / (1 + ε) - 1 / (1 + ε) * ε = 0 := by field_simp; ring
        have h2 : 1 / (1 + ε) + 1 / (1 + ε) * ε = 1 := by field_simp
        calc (ε / (1 + ε)) • y + ((1 / (1 + ε)) • xF +
              ((1 / (1 + ε) * ε) • xF - (1 / (1 + ε) * ε) • y))
            = (ε / (1 + ε) - 1 / (1 + ε) * ε) • y + (1 / (1 + ε) + 1 / (1 + ε) * ε) • xF := by
              rw [sub_smul, add_smul]; abel
          _ = xF := by rw [h1, h2, zero_smul, one_smul, zero_add]
    exact hF.2.left_mem_of_mem_openSegment hyP hy'P hxF hseg
  push Not at hnot_all_pos
  obtain ⟨f, hfJ, hf_le⟩ := hnot_all_pos
  have hf_nonneg : ∀ x ∈ P, 0 ≤ f x := fun x hx => (hrep ▸ hx).2 f hfJ
  have hf_zero : f xF = 0 := le_antisymm hf_le (hf_nonneg xF (hF.2.subset hxF))
  refine ⟨f, hfJ, ?_⟩
  have hface : IsPolytopeFace P {x ∈ P | f x = 0} :=
    isPolytopeFace_exposed_zero hPconv f hf_nonneg
  exact hmin _ hface ⟨hF.2.subset hxF, hf_zero⟩

variable [FiniteDimensional ℝ E]

/-- Helper: if a linear functional `g` on `W` vanishes on the kernel of `f` (where `f` is a linear
functional on `W`), then `g` is a scalar multiple of `f`. -/
lemma linearMap_eq_smul_of_ker_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g : Module.Dual ℝ W) (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ μ : ℝ, g = μ • f := by
  by_cases hf : f = 0
  · refine ⟨0, ?_⟩
    ext x
    have hx : x ∈ LinearMap.ker f := by simp [hf]
    simpa using hker hx
  · have hne : ∃ v : W, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hne
    refine ⟨g v / f v, ?_⟩
    ext x
    have hmem : x - (f x / f v) • v ∈ LinearMap.ker f := by
      simp [LinearMap.mem_ker, div_mul_cancel₀ _ hv]
    have hg0 : g (x - (f x / f v) • v) = 0 := hker hmem
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg0
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hg0]; ring

/-- Helper: if a linear functional `h` on `W` vanishes on `ker f ∩ ker g`, then `h` is a linear
combination `α • f + β • g`. -/
lemma linearMap_eq_comb_of_ker_inf_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g h : Module.Dual ℝ W) (hker : LinearMap.ker f ⊓ LinearMap.ker g ≤ LinearMap.ker h) :
    ∃ α β : ℝ, h = α • f + β • g := by
  let g' : Module.Dual ℝ (LinearMap.ker f) := g.comp (LinearMap.ker f).subtype
  let h' : Module.Dual ℝ (LinearMap.ker f) := h.comp (LinearMap.ker f).subtype
  have hker' : LinearMap.ker g' ≤ LinearMap.ker h' := by
    intro ⟨x, hx⟩ hgx
    exact hker ⟨hx, hgx⟩
  obtain ⟨β, hβ⟩ := linearMap_eq_smul_of_ker_le g' h' hker'
  have hker_f : LinearMap.ker f ≤ LinearMap.ker (h - β • g) := by
    intro x hx
    have := LinearMap.congr_fun hβ ⟨x, hx⟩
    simp only [h', g', LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smul_apply,
      smul_eq_mul] at this
    simp [LinearMap.mem_ker, this]
  obtain ⟨α, hα⟩ := linearMap_eq_smul_of_ker_le f (h - β • g) hker_f
  refine ⟨α, β, ?_⟩
  ext x
  have := LinearMap.congr_fun hα x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

/-- **Facet geometry from an irredundant H-representation:**
For each `f₀ ∈ J` in an irredundant H-representation of a nonempty convex set `P`, the facet
`H = {x ∈ P | f₀ x = 0}` has:
- a point `w ∈ H` strictly positive for all `g ∈ J \ {f₀}`,
- `vectorSpan ℝ H = ker f₀.linear ⊓ vectorSpan ℝ P`,
- `affineSpan ℝ H = {x ∈ affineSpan ℝ P | f₀ x = 0}`,
- `finrank ℝ (vectorSpan ℝ H) + 1 = finrank ℝ (vectorSpan ℝ P)`. -/
lemma facet_geometry_of_irredundant {P : Set E} (hP : Convex ℝ P) (hne : P.Nonempty)
    {J : Finset (E →ᵃ[ℝ] ℝ)}
    (hrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x})
    (hpos : ∀ f ∈ J, ∃ p ∈ P, 0 < f p)
    (hirr : ∀ f ∈ J, ∃ q ∈ affineSpan ℝ P, f q < 0 ∧ ∀ g ∈ J, g ≠ f → 0 ≤ g q)
    {f₀ : E →ᵃ[ℝ] ℝ} (hf₀ : f₀ ∈ J) :
    let H : Set E := {x ∈ P | f₀ x = 0}
    (∃ w ∈ H, ∀ g ∈ J, g ≠ f₀ → 0 < g w) ∧
    (vectorSpan ℝ H = LinearMap.ker f₀.linear ⊓ vectorSpan ℝ P) ∧
    ((affineSpan ℝ H : Set E) = {x ∈ affineSpan ℝ P | f₀ x = 0}) ∧
    (Module.finrank ℝ (vectorSpan ℝ H) + 1 = Module.finrank ℝ (vectorSpan ℝ P)) := by
  classical
  intro H
  have hnonneg : ∀ f ∈ J, ∀ x ∈ P, 0 ≤ f x := fun f hf x hx => (hrep ▸ hx).2 f hf
  obtain ⟨z, hzP, hzpos⟩ := exists_strict_interior_point hP hne hnonneg hpos
  obtain ⟨q, hqA, hqf₀, hqother⟩ := hirr f₀ hf₀
  have hdenom : 0 < f₀ z - f₀ q := by linarith [hzpos f₀ hf₀]
  let t : ℝ := f₀ z / (f₀ z - f₀ q)
  have ht_pos : 0 < t := div_pos (hzpos f₀ hf₀) hdenom
  have ht_lt1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  have h1t_pos : 0 < 1 - t := by linarith
  let w : E := (1 - t) • z + t • q
  have hwA : w ∈ affineSpan ℝ P := by
    have hzA : z ∈ affineSpan ℝ P := subset_affineSpan ℝ P hzP
    have hdir : q - z ∈ (affineSpan ℝ P).direction := AffineSubspace.vsub_mem_direction hqA hzA
    have hmem := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ P).direction.smul_mem t hdir) hzA
    have hweq : w = t • (q - z) + z := by simp only [w, smul_sub, sub_smul, one_smul]; abel
    simpa [hweq, vadd_eq_add] using hmem
  have haff_w : ∀ g : E →ᵃ[ℝ] ℝ, g w = (1 - t) * g z + t * g q := fun g =>
    affineMap_apply_comb g (by ring) z q
  have hwf₀ : f₀ w = 0 := by
    rw [haff_w]
    dsimp [t]
    field_simp [hdenom.ne']
    ring
  have hwother : ∀ g ∈ J, g ≠ f₀ → 0 < g w := by
    intro g hg hgf
    rw [haff_w]
    exact add_pos_of_pos_of_nonneg (mul_pos h1t_pos (hzpos g hg))
      (mul_nonneg ht_pos.le (hqother g hg hgf))
  have hwP : w ∈ P := by
    have : w ∈ {x : E | x ∈ affineSpan ℝ P ∧ ∀ g ∈ J, 0 ≤ g x} := by
      refine ⟨hwA, fun g hg => ?_⟩
      by_cases hgf : g = f₀
      · rw [hgf, hwf₀]
      · exact (hwother g hg hgf).le
    exact hrep.symm ▸ this
  have hwH : w ∈ H := ⟨hwP, hwf₀⟩
  have hHP : H ⊆ P := fun _ h => h.1
  have hvspan : vectorSpan ℝ H = LinearMap.ker f₀.linear ⊓ vectorSpan ℝ P := by
    apply le_antisymm
    · refine le_inf ?_ (vectorSpan_mono ℝ hHP)
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hxH, y, hyH, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub]
      rw [← affineMap_apply_sub f₀ x y, hxH.2, hyH.2, sub_self]
    · intro u hu
      rcases hu with ⟨hu_ker, hu_P⟩
      let J' := J.erase f₀
      let M : ℝ := 1 + ∑ g ∈ J', |g.linear u|
      have hMpos : 0 < M := by
        have : 0 ≤ ∑ g ∈ J', |g.linear u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ J', 0 ≤ g w + ε * g.linear u := by
        by_cases hJ' : J'.Nonempty
        · obtain ⟨g₀, hg₀, hmin_g⟩ := J'.exists_min_image (fun g => g w) hJ'
          have hg₀pos : 0 < g₀ w :=
            hwother g₀ (Finset.mem_of_mem_erase hg₀) (Finset.ne_of_mem_erase hg₀)
          refine ⟨g₀ w / M, div_pos hg₀pos hMpos, fun g hg => ?_⟩
          have hle : |g.linear u| ≤ M := by
            have := Finset.single_le_sum (f := fun k : E →ᵃ[ℝ] ℝ => |k.linear u|)
              (fun _ _ => abs_nonneg _) hg
            linarith
          have h1 : g₀ w / M * |g.linear u| ≤ g₀ w := by
            calc g₀ w / M * |g.linear u|
                ≤ g₀ w / M * M := mul_le_mul_of_nonneg_left hle (div_pos hg₀pos hMpos).le
              _ = g₀ w := div_mul_cancel₀ _ hMpos.ne'
          have h2 : -(g₀ w / M * |g.linear u|) ≤ g₀ w / M * g.linear u := by
            have := neg_abs_le (g.linear u)
            have hposε : 0 ≤ g₀ w / M := (div_pos hg₀pos hMpos).le
            nlinarith
          have h3 : g₀ w ≤ g w := hmin_g g hg
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ'
          exact ⟨1, zero_lt_one, by simp [hJ']⟩
      obtain ⟨ε, hεpos, hε⟩ := hε_ex
      have hwuA : w + ε • u ∈ affineSpan ℝ P := by
        have hdir : ε • u ∈ (affineSpan ℝ P).direction := by
          rw [direction_affineSpan]
          exact (vectorSpan ℝ P).smul_mem ε hu_P
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hwA
      have hwuH : w + ε • u ∈ H := by
        have hwf : f₀ (w + ε • u) = 0 := by
          rw [affineMap_apply_add, map_smul, smul_eq_mul, LinearMap.mem_ker.mp hu_ker,
            mul_zero, hwf₀, add_zero]
        refine ⟨?_, hwf⟩
        have : w + ε • u ∈ {x : E | x ∈ affineSpan ℝ P ∧ ∀ g ∈ J, 0 ≤ g x} := by
          refine ⟨hwuA, fun g hg => ?_⟩
          by_cases hgf : g = f₀
          · rw [hgf, hwf]
          · rw [affineMap_apply_add, map_smul, smul_eq_mul]
            exact hε g (Finset.mem_erase.mpr ⟨hgf, hg⟩)
        exact hrep.symm ▸ this
      have hsub : (w + ε • u) - w ∈ vectorSpan ℝ H := vsub_mem_vectorSpan ℝ hwuH hwH
      have hεu : ε • u ∈ vectorSpan ℝ H := by simpa using hsub
      have := (vectorSpan ℝ H).smul_mem ε⁻¹ hεu
      rwa [inv_smul_smul₀ hεpos.ne'] at this
  have haffH : (affineSpan ℝ H : Set E) = {x ∈ affineSpan ℝ P | f₀ x = 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨affineSpan_mono ℝ hHP hx, ?_⟩
      exact affineMap_eq_zero_on_affineSpan (fun y (hy : y ∈ H) => hy.2) x hx
    · rintro ⟨hxA, hxf₀⟩
      have hdir : x - w ∈ (affineSpan ℝ H).direction := by
        rw [direction_affineSpan, hvspan]
        refine ⟨?_, ?_⟩
        · show f₀.linear (x - w) = 0
          rw [← affineMap_apply_sub f₀ x w, hxf₀, hwf₀, sub_self]
        · rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hxA hwA
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ H hwH)
      rw [vadd_eq_add, sub_add_cancel] at hmem
      exact hmem
  have hdim : Module.finrank ℝ (vectorSpan ℝ H) + 1 = Module.finrank ℝ (vectorSpan ℝ P) := by
    let φ : Module.Dual ℝ (vectorSpan ℝ P) := f₀.linear.comp (vectorSpan ℝ P).subtype
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      have hzw : z - w ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hzP hwP
      have hφzw : φ ⟨z - w, hzw⟩ = f₀ z := by
        simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [← affineMap_apply_sub f₀ z w, hwf₀, sub_zero]
      refine ⟨(r / f₀ z) • ⟨z - w, hzw⟩, ?_⟩
      rw [map_smul, smul_eq_mul, hφzw, div_mul_cancel₀ _ (hzpos f₀ hf₀).ne']
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self] at hrank
    have hker_eq : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (vectorSpan ℝ H) := by
      rw [hvspan]
      refine LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    omega
  exact ⟨⟨w, hwH, hwother⟩, hvspan, haffH, hdim⟩

/-- **Diamond Property (Ridge-in-Two-Facets):**
Let `J` be an irredundant H-representation of a nonempty convex set `P`, let `f₀, g ∈ J` be
distinct facets such that the ridge `F = {x ∈ P | f₀ x = 0 ∧ g x = 0}` is nonempty and satisfies
`vectorSpan ℝ F = ker f₀.linear ⊓ ker g.linear ⊓ vectorSpan ℝ P`. Then NO third facet `m ∈ J`
(`m ≠ f₀`, `m ≠ g`) contains `F`. -/
lemma ridge_not_subset_third_facet {P : Set E} (hP : Convex ℝ P) (hne : P.Nonempty)
    {J : Finset (E →ᵃ[ℝ] ℝ)}
    (hrep : P = {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x})
    (hpos : ∀ f ∈ J, ∃ p ∈ P, 0 < f p)
    (hirr : ∀ f ∈ J, ∃ q ∈ affineSpan ℝ P, f q < 0 ∧ ∀ k ∈ J, k ≠ f → 0 ≤ k q)
    {f₀ g m : E →ᵃ[ℝ] ℝ} (hf₀ : f₀ ∈ J) (hg : g ∈ J) (hm : m ∈ J)
    (hgf₀ : g ≠ f₀) (hmf₀ : m ≠ f₀) (hmg : m ≠ g)
    {F : Set E} (hFne : F.Nonempty) (hFP : F ⊆ P)
    (hFvspan : vectorSpan ℝ F = LinearMap.ker f₀.linear ⊓ LinearMap.ker g.linear ⊓ vectorSpan ℝ P)
    (hFsub_f₀ : ∀ x ∈ F, f₀ x = 0) (hFsub_g : ∀ x ∈ F, g x = 0)
    (hFsub_m : ∀ x ∈ F, m x = 0) : False := by
  let W := vectorSpan ℝ P
  let lf₀ : Module.Dual ℝ W := f₀.linear.comp W.subtype
  let lg : Module.Dual ℝ W := g.linear.comp W.subtype
  let lm : Module.Dual ℝ W := m.linear.comp W.subtype
  have hker : LinearMap.ker lf₀ ⊓ LinearMap.ker lg ≤ LinearMap.ker lm := by
    intro ⟨u, huW⟩ ⟨huf₀, hug⟩
    have huF : u ∈ vectorSpan ℝ F := by
      rw [hFvspan]
      exact ⟨⟨huf₀, hug⟩, huW⟩
    have hFker : vectorSpan ℝ F ≤ LinearMap.ker m.linear := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hxF, y, hyF, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub]
      rw [← affineMap_apply_sub m x y, hFsub_m x hxF, hFsub_m y hyF, sub_self]
    exact hFker huF
  obtain ⟨α, β, hcomb⟩ := linearMap_eq_comb_of_ker_inf_le lf₀ lg lm hker
  obtain ⟨w₀, hw₀F⟩ := hFne
  have hw₀A : w₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P (hFP hw₀F)
  have haff_eq : ∀ x ∈ affineSpan ℝ P, m x = α * f₀ x + β * g x := by
    intro x hxA
    have hdir : x - w₀ ∈ W := by
      dsimp only [W]
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hxA hw₀A
    have hlin := LinearMap.congr_fun hcomb ⟨x - w₀, hdir⟩
    simp only [lm, lf₀, lg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at hlin
    rw [← affineMap_apply_sub m x w₀, ← affineMap_apply_sub f₀ x w₀,
      ← affineMap_apply_sub g x w₀, hFsub_m w₀ hw₀F, hFsub_f₀ w₀ hw₀F, hFsub_g w₀ hw₀F,
      sub_zero, sub_zero, sub_zero] at hlin
    exact hlin
  obtain ⟨⟨w, hwH, hwpos⟩, _, _, _⟩ := facet_geometry_of_irredundant hP hne hrep hpos hirr hf₀
  have hwA : w ∈ affineSpan ℝ P := subset_affineSpan ℝ P hwH.1
  have hmw : m w = α * f₀ w + β * g w := haff_eq w hwA
  rw [hwH.2, mul_zero, zero_add] at hmw
  have hgw_pos : 0 < g w := hwpos g hg hgf₀
  have hmw_pos : 0 < m w := hwpos m hm hmf₀
  have hβ_pos : 0 < β := by
    by_contra hle
    push Not at hle
    have : β * g w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hgw_pos.le
    linarith
  obtain ⟨qm, hqmA, hqm_neg, hqm_other⟩ := hirr m hm
  have hmqm : m qm = α * f₀ qm + β * g qm := haff_eq qm hqmA
  have hf₀qm : 0 ≤ f₀ qm := hqm_other f₀ hf₀ hmf₀.symm
  have hgqm : 0 ≤ g qm := hqm_other g hg hmg.symm
  have hα_neg : α < 0 := by
    by_contra hge
    push Not at hge
    have h1 : 0 ≤ α * f₀ qm := mul_nonneg hge hf₀qm
    have h2 : 0 ≤ β * g qm := mul_nonneg hβ_pos.le hgqm
    linarith
  obtain ⟨qg, hqgA, hqg_neg, hqg_other⟩ := hirr g hg
  have hmqg : m qg = α * f₀ qg + β * g qg := haff_eq qg hqgA
  have hf₀qg : 0 ≤ f₀ qg := hqg_other f₀ hf₀ hgf₀.symm
  have hmqg_nonneg : 0 ≤ m qg := hqg_other m hm hmg
  have h1 : α * f₀ qg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_neg.le hf₀qg
  have h2 : β * g qg < 0 := mul_neg_of_pos_of_neg hβ_pos hqg_neg
  linarith

end PolytopeFaces

/-! ## Section 5: Low-Dimensional Simplices and Pyramids over Simplices -/

section LowDimSimplices

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every nonempty V-polytope of dimension `0` (i.e. `finrank (vectorSpan ℝ P) = 0`) is a
0-simplex (singleton). -/
lemma isGeometricSimplex_of_finrank_eq_zero [FiniteDimensional ℝ E] {P : Set E}
    (hne : P.Nonempty) (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 0) : IsGeometricSimplex P := by
  have hbot : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.mp hdim
  obtain ⟨x₀, hx₀⟩ := hne
  have hPeq : P = {x₀} := by
    ext x
    constructor
    · intro hx
      have hsub : x - x₀ ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx hx₀
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
      exact hsub
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hx₀
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨0, fun _ => x₀, affineIndependent_of_subsingleton ℝ _, ?_⟩
  rw [hPeq]
  have hrange : Set.range (fun _ : Fin 1 => x₀) = {x₀} := by
    ext y; simp [eq_comm]
  rw [hrange, convexHull_singleton]

/-- Every nonempty V-polytope of dimension `1` (i.e. `finrank (vectorSpan ℝ P) = 1`) is a
1-simplex (closed segment). -/
lemma isGeometricSimplex_of_finrank_eq_one [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsVPolytope P) (hne : P.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) = 1) : IsGeometricSimplex P := by
  classical
  obtain ⟨V, rfl⟩ := hP
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hne
    exact hne.ne_empty rfl
  have hne_bot : vectorSpan ℝ (convexHull ℝ (V : Set E)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have ⟨x₀, hx₀V⟩ := hVne
  have hx₀P : x₀ ∈ convexHull ℝ (V : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀V)
  have hspan_u : Submodule.span ℝ {u} = vectorSpan ℝ (convexHull ℝ (V : Set E)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hu_ne, hdim]
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_dual_ne_zero hu_ne
  let ℓ : Module.Dual ℝ E := (ℓ₀ u)⁻¹ • ℓ₀
  have hℓu : ℓ u = 1 := by simp [ℓ, inv_mul_cancel₀ hℓ₀]
  have hcoord : ∀ x ∈ convexHull ℝ (V : Set E), x = x₀ + (ℓ (x - x₀)) • u := by
    intro x hx
    have hsub : x - x₀ ∈ Submodule.span ℝ {u} := by
      rw [hspan_u]
      exact vsub_mem_vectorSpan ℝ hx hx₀P
    rcases Submodule.mem_span_singleton.mp hsub with ⟨c, hc⟩
    have hc_eq : c = ℓ (x - x₀) := by
      rw [← hc, map_smul, smul_eq_mul, hℓu, mul_one]
    rw [← hc_eq, hc]
    abel
  obtain ⟨v_min, hv_min, hmin⟩ := V.exists_min_image ℓ hVne
  obtain ⟨v_max, hv_max, hmax⟩ := V.exists_max_image ℓ hVne
  have hv_min_P : v_min ∈ convexHull ℝ (V : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hv_min)
  have hv_max_P : v_max ∈ convexHull ℝ (V : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hv_max)
  have hlt : ℓ v_min < ℓ v_max := by
    by_contra hge
    push Not at hge
    have hall : ∀ v ∈ V, v = v_min := by
      intro v hv
      have hlv : ℓ v = ℓ v_min := le_antisymm ((hmax v hv).trans hge) (hmin v hv)
      have hvP : v ∈ convexHull ℝ (V : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
      rw [hcoord v hvP, hcoord v_min hv_min_P, map_sub, map_sub, hlv]
    have hPsub : convexHull ℝ (V : Set E) ⊆ {v_min} :=
      convexHull_min (fun v hv => Set.mem_singleton_iff.mpr (hall v (Finset.mem_coe.mp hv)))
        (convex_singleton v_min)
    have hvspan_bot : vectorSpan ℝ (convexHull ℝ (V : Set E)) ≤ ⊥ :=
      (vectorSpan_mono ℝ hPsub).trans (by simp)
    exact hne_bot (le_antisymm hvspan_bot bot_le)
  have hv_ne : v_min ≠ v_max := fun h => hlt.ne (congrArg ℓ h)
  let pts : Fin 2 → E := ![v_min, v_max]
  have hrange : Set.range pts = {v_min, v_max} := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have haff_ind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts (0 : Fin 2)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = ⟨1, by omega⟩ := by
      apply Subtype.ext
      apply Fin.ext
      have hlt2 : i.1.val < 2 := i.1.isLt
      have hne0 : i.1.val ≠ 0 := fun h => i.2 (Fin.ext h)
      show i.1.val = 1
      omega
    subst hi
    have hsum : ∑ j : {x : Fin 2 // x ≠ 0}, g j • (pts j -ᵥ pts 0) =
        g ⟨1, by omega⟩ • (v_max - v_min) := by
      have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by omega⟩} := by
        ext ⟨⟨k, hk⟩, hne0⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        have hne0' : k ≠ 0 := fun h => hne0 (Fin.ext h)
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton]
      rfl
    rw [hsum] at hg
    have hne_diff : v_max - v_min ≠ 0 := sub_ne_zero.mpr hv_ne.symm
    exact (smul_eq_zero.mp hg).resolve_right hne_diff
  refine ⟨1, pts, haff_ind, ?_⟩
  rw [hrange]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro v hv
    have hv' : v ∈ V := Finset.mem_coe.mp hv
    have hvP : v ∈ convexHull ℝ (V : Set E) := subset_convexHull ℝ _ hv
    have hdenom : 0 < ℓ v_max - ℓ v_min := by linarith
    let t : ℝ := (ℓ v - ℓ v_min) / (ℓ v_max - ℓ v_min)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hmin v hv']) hdenom.le
    have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith [hmax v hv'])
    have hcomb : (1 - t) • v_min + t • v_max = v := by
      have h1 := hcoord v hvP
      have h2 := hcoord v_min hv_min_P
      have h3 := hcoord v_max hv_max_P
      rw [h1, h2, h3]
      simp only [smul_add, smul_smul, map_sub]
      have hcoeff : (1 - t) * (ℓ v_min - ℓ x₀) + t * (ℓ v_max - ℓ x₀) = ℓ v - ℓ x₀ := by
        dsimp [t]; field_simp [hdenom.ne']; ring
      calc ((1 - t) • x₀ + ((1 - t) * (ℓ v_min - ℓ x₀)) • u) +
            (t • x₀ + (t * (ℓ v_max - ℓ x₀)) • u)
          = ((1 - t) + t) • x₀ + ((1 - t) * (ℓ v_min - ℓ x₀) + t * (ℓ v_max - ℓ x₀)) • u := by
            rw [add_smul, add_smul]; abel
        _ = x₀ + (ℓ v - ℓ x₀) • u := by rw [hcoeff]; simp
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert v_min _))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton v_max)))
      (by linarith) ht0 (by ring)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x (hx | hx)
    · rw [hx]; exact hv_min_P
    · rw [Set.mem_singleton_iff.mp hx]; exact hv_max_P

/-- Every non-simplex nonempty V-polytope has dimension at least `2`. -/
lemma two_le_finrank_of_not_isGeometricSimplex [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsVPolytope P) (hne : P.Nonempty)
    (hns : ¬ IsGeometricSimplex P) : 2 ≤ Module.finrank ℝ (vectorSpan ℝ P) := by
  by_contra hlt
  push Not at hlt
  interval_cases h : Module.finrank ℝ (vectorSpan ℝ P)
  · exact hns (isGeometricSimplex_of_finrank_eq_zero hne h)
  · exact hns (isGeometricSimplex_of_finrank_eq_one hP hne h)

/-- A pyramid `convexHull ℝ (insert v₀ H)` over a geometric simplex `H` with apex
`v₀ ∉ affineSpan ℝ H` is itself a geometric simplex. -/
lemma isGeometricSimplex_pyramid {H : Set E} {v₀ : E}
    (hH : IsGeometricSimplex H) (hv₀ : v₀ ∉ affineSpan ℝ H) :
    IsGeometricSimplex (convexHull ℝ (insert v₀ H)) := by
  obtain ⟨n, w, haff, rfl⟩ := hH
  let w' : Fin (n + 2) → E := Fin.cons v₀ w
  have hrange : Set.range w' = insert v₀ (Set.range w) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have haff' : AffineIndependent ℝ w' := by
    rw [affineIndependent_iff_of_fintype]
    intro g hsum hcomb
    have hcomb_lin : ∑ i : Fin (n + 2), g i • w' i = 0 := by
      rwa [Finset.weightedVSub_eq_linear_combination Finset.univ hsum] at hcomb
    have hg0 : g 0 = 0 := by
      by_contra hne0
      have hnotmem : v₀ ∉ affineSpan ℝ (Set.range w) := by
        rwa [affineSpan_convexHull] at hv₀
      have hsum_split : g 0 + ∑ j : Fin (n + 1), g j.succ = 0 := by
        simpa [Fin.sum_univ_succ] using hsum
      have hcomb_split : g 0 • v₀ + ∑ j : Fin (n + 1), g j.succ • w j = 0 := by
        simpa [Fin.sum_univ_succ, w'] using hcomb_lin
      let c : Fin (n + 1) → ℝ := fun j => -(g j.succ / g 0)
      have hc_sum : ∑ j : Fin (n + 1), c j = 1 := by
        simp only [c, Finset.sum_neg_distrib, ← Finset.sum_div]
        have : ∑ j : Fin (n + 1), g j.succ = -g 0 := by linarith
        rw [this, neg_div, neg_neg, div_self hne0]
      have hv₀_eq : v₀ = ∑ j : Fin (n + 1), c j • w j := by
        have h1 : g 0 • v₀ = -(∑ j : Fin (n + 1), g j.succ • w j) :=
          eq_neg_of_add_eq_zero_left hcomb_split
        calc v₀ = (g 0)⁻¹ • (g 0 • v₀) := (inv_smul_smul₀ hne0 v₀).symm
          _ = (g 0)⁻¹ • -(∑ j : Fin (n + 1), g j.succ • w j) := by rw [h1]
          _ = ∑ j : Fin (n + 1), c j • w j := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [c, neg_smul, smul_smul, div_eq_inv_mul]
      have hv₀_mem : v₀ ∈ affineSpan ℝ (Set.range w) := by
        rw [hv₀_eq]
        have hcm := affineCombination_mem_affineSpan hc_sum w
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hc_sum] at hcm
        exact hcm
      exact hnotmem hv₀_mem
    have hsum_tail : ∑ j : Fin (n + 1), g j.succ = 0 := by
      have : g 0 + ∑ j : Fin (n + 1), g j.succ = 0 := by simpa [Fin.sum_univ_succ] using hsum
      linarith
    have hcomb_tail_lin : ∑ j : Fin (n + 1), g j.succ • w j = 0 := by
      have : g 0 • v₀ + ∑ j : Fin (n + 1), g j.succ • w j = 0 := by
        simpa [Fin.sum_univ_succ, w'] using hcomb_lin
      rwa [hg0, zero_smul, zero_add] at this
    have hcomb_tail : Finset.univ.weightedVSub w (fun j => g j.succ) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum_tail]
      exact hcomb_tail_lin
    have htail : ∀ j : Fin (n + 1), g j.succ = 0 :=
      (affineIndependent_iff_of_fintype ℝ w).mp haff (fun j => g j.succ) hsum_tail hcomb_tail
    intro i
    refine Fin.cases hg0 htail i
  refine ⟨n + 1, w', haff', ?_⟩
  rw [hrange]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxH
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · exact convexHull_mono (Set.subset_insert _ _) hxH
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxw
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (subset_convexHull ℝ _ hxw))

end LowDimSimplices

end Contextuality
