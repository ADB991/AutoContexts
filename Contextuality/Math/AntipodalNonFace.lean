module

public import Contextuality.Math.PolytopeFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# AntipodalNonFace: The Antipodal Non-Face Lemma (Lemma 1) and T2 Controls

Proves the geometric core of OpenContexts Problem #36:
1. Positive-spanning lemma for facet normals of a bounded facet (`facet_normals_pos_span`).
2. **Claim A** (`claimA_neighbor_facets_subsingleton`): the affine hyperplanes of neighboring
   facets of a facet `H` meet in at most one point.
3. **Claim B** (`claimB_pyramid_of_common_vertex`): if a point `v₀ ∈ P \ H` lies in every
   neighboring facet of `H`, then `P = convexHull ℝ (insert v₀ H)` is a pyramid over `H`.
4. **Lemma 1 (`antipodal_nonface_geometric`):** Every non-simplex nonempty V-polytope `P` in a
   finite-dimensional real vector space admits an affine functional `X : E →ᵃ[ℝ] ℝ` with
   `X '' P ⊆ [-1, 1]`, nonempty antipodal faces `F₋ = {s ∈ P | X s = -1}` and
   `F₊ = {s ∈ P | X s = 1}`, such that `minimalFace P (F₋ ∪ F₊) ⊄ affineSpan ℝ (F₋ ∪ F₊)`.
5. **Packaged Lemma 1 (`AntipodalNonFaceData`, `antipodal_nonface_lemma`):** Extracts all data
   needed by both the domain (`Σ_P`) and target (`Ξ_M`) sides of Theorem 1: `X`, `x₋`, `x₊`,
   `t₁`, `t₂`, `δ ∈ (0, 1)`, separating affine functional `Y`, and facet functionals `h : Fin r → _`
   of the minimal face `G`.
6. **T2 Controls:** `triangle_isGeometricSimplex`, `square_isVPolytope`,
   `square_not_isGeometricSimplex`, `trapezoid_isVPolytope`, `trapezoid_not_isGeometricSimplex`,
   and explicit antipodal witnesses for the square and thin trapezoid.
-/

@[expose] public section

open Set

namespace Contextuality

/-! ## Section 1: Positive Spanning, Claim A, and Claim B -/

section ClaimsAB

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Let `H = {x ∈ P | f₀ x = 0}` be a nonempty V-polytope facet of `P` with `dim H ≥ 1`,
represented inside `affineSpan ℝ H` by a finite set of affine functionals `J_H` with a strict
interior point `z ∈ H` (`∀ g ∈ J_H, 0 < g z`). Then:
1. `J_H` is nonempty;
2. any `v ∈ vectorSpan ℝ P` with `f₀.linear v = 0` and `∀ g ∈ J_H, g.linear v = 0` is `0`;
3. there exist strictly positive scalars `lam g > 0` (`g ∈ J_H`) and `μ : ℝ` such that
   `∑ g ∈ J_H, lam g * g.linear v = μ * f₀.linear v` for all `v ∈ vectorSpan ℝ P`. -/
lemma facet_normals_pos_span {P H : Set E} {f₀ : E →ᵃ[ℝ] ℝ} {J_H : Finset (E →ᵃ[ℝ] ℝ)}
    (hH_poly : IsVPolytope H)
    (hH_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ H))
    (hH_vspan : vectorSpan ℝ H = LinearMap.ker f₀.linear ⊓ vectorSpan ℝ P)
    (hH_rep : H = {x : E | x ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g x})
    {z : E} (hzH : z ∈ H) (hzpos : ∀ g ∈ J_H, 0 < g z) :
    J_H.Nonempty ∧
    (∀ v ∈ vectorSpan ℝ P, f₀.linear v = 0 → (∀ g ∈ J_H, g.linear v = 0) → v = 0) ∧
    ∃ (lam : (E →ᵃ[ℝ] ℝ) → ℝ) (μ : ℝ),
      (∀ g ∈ J_H, 0 < lam g) ∧
      ∀ v ∈ vectorSpan ℝ P, ∑ g ∈ J_H, lam g * g.linear v = μ * f₀.linear v := by
  classical
  -- Key boundedness claim: no nonzero `u ∈ vectorSpan ℝ H` has `∀ g ∈ J_H, 0 ≤ g.linear u`.
  have hno_nonneg_dir : ∀ u ∈ vectorSpan ℝ H, (∀ g ∈ J_H, 0 ≤ g.linear u) → u = 0 := by
    intro u huW hu_nonneg
    by_contra hu0
    apply isVPolytope_no_ray hH_poly hu0
    intro t ht
    have hztA : z + t • u ∈ affineSpan ℝ H := by
      have hdir : t • u ∈ (affineSpan ℝ H).direction := by
        rw [direction_affineSpan]
        exact (vectorSpan ℝ H).smul_mem t huW
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ H hzH)
    have hmem : z + t • u ∈ {x : E | x ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g x} := by
      refine ⟨hztA, fun g hg => ?_⟩
      rw [affineMap_apply_add, map_smul, smul_eq_mul]
      exact add_nonneg (hzpos g hg).le (mul_nonneg ht (hu_nonneg g hg))
    exact hH_rep.symm ▸ hmem
  -- (1) `J_H` is nonempty since `dim H ≥ 1`
  have hJH_ne : J_H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hne_bot : vectorSpan ℝ H ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hH_dim
      omega
    obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact hu0 (hno_nonneg_dir u huW (by simp [hemp]))
  -- (2) Trivial common kernel in `vectorSpan ℝ P`
  have htriv : ∀ v ∈ vectorSpan ℝ P, f₀.linear v = 0 → (∀ g ∈ J_H, g.linear v = 0) → v = 0 := by
    intro v hvP hvf₀ hvg
    have hvH : v ∈ vectorSpan ℝ H := by
      rw [hH_vspan]
      exact ⟨hvf₀, hvP⟩
    exact hno_nonneg_dir v hvH (fun g hg => by rw [hvg g hg])
  -- (3) Positive spanning via Farkas / double dual in `Module.Dual ℝ (vectorSpan ℝ H)`
  let W_H := vectorSpan ℝ H
  let restr (g : E →ᵃ[ℝ] ℝ) : Module.Dual ℝ W_H := g.linear.comp W_H.subtype
  let S_H : Finset (Module.Dual ℝ W_H) := J_H.image restr
  let K : PointedCone ℝ (Module.Dual ℝ W_H) := PointedCone.hull ℝ (S_H : Set (Module.Dual ℝ W_H))
  have hK_fg : K.FG := Submodule.fg_span S_H.finite_toSet
  -- Show `dual K = {0}` (via `evalEquiv`)
  have hK_dual_bot :
      PointedCone.dual
        (LinearMap.id : Module.Dual ℝ (Module.Dual ℝ W_H) →ₗ[ℝ] Module.Dual ℝ W_H →ₗ[ℝ] ℝ).flip
        (K : Set (Module.Dual ℝ W_H)) = ⊥ := by
    apply le_antisymm _ bot_le
    intro ψ hψ
    rw [Submodule.mem_bot]
    let u : W_H := (Module.evalEquiv ℝ W_H).symm ψ
    have hu0 : (u : E) = 0 := hno_nonneg_dir u.1 u.2 fun g hg => by
      have hmem : restr g ∈ K :=
        PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem restr hg))
      have hnonneg : 0 ≤ ψ (restr g) := hψ hmem
      have heq : ψ (restr g) = (restr g) u := (Module.apply_evalEquiv_symm_apply ℝ W_H (restr g) ψ).symm
      rw [heq] at hnonneg
      exact hnonneg
    have hu_zero : u = 0 := Subtype.ext hu0
    have hψ_eq : ψ = Module.evalEquiv ℝ W_H u := ((Module.evalEquiv ℝ W_H).apply_symm_apply ψ).symm
    rw [hψ_eq, hu_zero, map_zero]
  -- By Farkas (`pointedCone_dual_dual_of_fg`), `K = dual (dual K) = dual ⊥ = ⊤`!
  have hK_top : K = ⊤ := by
    have hdd := pointedCone_dual_dual_of_fg hK_fg
    rw [hK_dual_bot] at hdd
    have hdual_bot : PointedCone.dual
        (LinearMap.id : Module.Dual ℝ (Module.Dual ℝ W_H) →ₗ[ℝ] Module.Dual ℝ W_H →ₗ[ℝ] ℝ)
        ((⊥ : PointedCone ℝ (Module.Dual ℝ (Module.Dual ℝ W_H))) :
          Set (Module.Dual ℝ (Module.Dual ℝ W_H))) = ⊤ := by
      ext φ
      simp
    rw [hdual_bot] at hdd
    exact hdd.symm
  -- Therefore `-(∑ g ∈ J_H, restr g) ∈ K`, giving `c : S_H → ℝ≥0`
  have hneg_mem : -(∑ g ∈ J_H, restr g) ∈ K := by rw [hK_top]; trivial
  rw [mem_pointedCone_hull_finset] at hneg_mem
  rcases hneg_mem with ⟨w, hw_nonneg, hsum_w⟩
  -- For each `φ ∈ S_H`, pick a representative `rep φ ∈ J_H` with `restr (rep φ) = φ`
  have hrep_ex : ∀ φ ∈ S_H, ∃ g ∈ J_H, restr g = φ := fun φ hφ => Finset.mem_image.mp hφ
  choose rep hrep_mem hrep_eq using hrep_ex
  -- Define `lam g := 1 + ∑ φ ∈ S_H.attach with rep φ = g, w φ` (always `≥ 1 > 0`!)
  let lam : (E →ᵃ[ℝ] ℝ) → ℝ := fun g =>
    1 + ∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1
  have hlam_pos : ∀ g ∈ J_H, 0 < lam g := by
    intro g _
    have hnonneg : 0 ≤ ∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1 :=
      Finset.sum_nonneg fun φ _ => hw_nonneg φ.1 φ.2
    linarith
  have hsum_lam_zero : ∑ g ∈ J_H, lam g • restr g = 0 := by
    -- Split `∑ g ∈ J_H, (1 + ...) • restr g = (∑ g ∈ J_H, restr g) + ∑ φ ∈ S_H, w φ • φ`
    have hsplit : ∑ g ∈ J_H, lam g • restr g =
        (∑ g ∈ J_H, restr g) +
        ∑ g ∈ J_H, (∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1) • restr g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [lam, add_smul, one_smul]
    rw [hsplit]
    have hdouble :
        ∑ g ∈ J_H, (∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1) • restr g =
        ∑ φ ∈ S_H, w φ • φ := by
      calc ∑ g ∈ J_H, (∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1) • restr g
          = ∑ g ∈ J_H, ∑ φ ∈ S_H.attach.filter (fun φ => rep φ.1 φ.2 = g), w φ.1 • φ.1 := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun φ hφ => ?_
            have hrg : rep φ.1 φ.2 = g := (Finset.mem_filter.mp hφ).2
            rw [← hrg, hrep_eq φ.1 φ.2]
        _ = ∑ φ ∈ S_H.attach, w φ.1 • φ.1 :=
            Finset.sum_fiberwise_of_maps_to (s := S_H.attach) (t := J_H)
              (g := fun φ => rep φ.1 φ.2) (fun φ _ => hrep_mem φ.1 φ.2) (fun φ => w φ.1 • φ.1)
        _ = ∑ φ ∈ S_H, w φ • φ := Finset.sum_attach S_H (fun φ => w φ • φ)
    rw [hdouble, hsum_w, add_neg_cancel]
  -- Now `φ_comb := ∑ g ∈ J_H, lam g • (g.linear|_{vectorSpan ℝ P})` vanishes on `ker (f₀.linear|_{vectorSpan ℝ P})`
  let W_P := vectorSpan ℝ P
  let lf₀ : Module.Dual ℝ W_P := f₀.linear.comp W_P.subtype
  let lcomb : Module.Dual ℝ W_P := ∑ g ∈ J_H, lam g • (g.linear.comp W_P.subtype)
  have hker : LinearMap.ker lf₀ ≤ LinearMap.ker lcomb := by
    intro ⟨v, hvP⟩ hvf₀
    have hvH : v ∈ W_H := by dsimp only [W_H]; rw [hH_vspan]; exact ⟨hvf₀, hvP⟩
    have h0 := LinearMap.congr_fun hsum_lam_zero ⟨v, hvH⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      restr, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply] at h0
    show lcomb ⟨v, hvP⟩ = 0
    simp only [lcomb, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, Submodule.coe_subtype]
    exact h0
  obtain ⟨μ, hμ⟩ := linearMap_eq_smul_of_ker_le lf₀ lcomb hker
  refine ⟨hJH_ne, htriv, lam, μ, hlam_pos, fun v hvP => ?_⟩
  have hval := LinearMap.congr_fun hμ ⟨v, hvP⟩
  simp only [lcomb, lf₀, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.comp_apply, Submodule.coe_subtype] at hval
  exact hval

/-- **Claim A** (Writeup: Lemma 1, Claim A, §3): The intersection of the neighboring facet
hyperplanes `{x ∈ affineSpan ℝ P | ∀ g ∈ J_H, g x = 0}` contains at most one point. -/
lemma claimA_neighbor_facets_subsingleton {P H : Set E} {f₀ : E →ᵃ[ℝ] ℝ}
    {J_H : Finset (E →ᵃ[ℝ] ℝ)}
    (hHP : H ⊆ P)
    (hH_poly : IsVPolytope H)
    (hH_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ H))
    (hH_vspan : vectorSpan ℝ H = LinearMap.ker f₀.linear ⊓ vectorSpan ℝ P)
    (hH_rep : H = {x : E | x ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g x})
    {z : E} (hzH : z ∈ H) (hzf₀ : f₀ z = 0) (hzpos : ∀ g ∈ J_H, 0 < g z) :
    ({x ∈ affineSpan ℝ P | ∀ g ∈ J_H, g x = 0}).Subsingleton := by
  obtain ⟨hJH_ne, htriv, lam, μ, hlam_pos, hcomb⟩ :=
    facet_normals_pos_span hH_poly hH_dim hH_vspan hH_rep hzH hzpos
  intro p hp q hq
  by_contra hpq
  let v : E := p - q
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hpq
  have hvP : v ∈ vectorSpan ℝ P := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hp.1 hq.1
  have hvg : ∀ g ∈ J_H, g.linear v = 0 := fun g hg => by
    rw [← affineMap_apply_sub g p q, hp.2 g hg, hq.2 g hg, sub_self]
  have hvf₀ : f₀.linear v ≠ 0 := fun h0 => hv0 (htriv v hvP h0 hvg)
  -- Intersect the line `p + t • v` with `{f₀ = 0}`
  let t : ℝ := -(f₀ p) / f₀.linear v
  let xstar : E := p + t • v
  have hxstarA : xstar ∈ affineSpan ℝ P := by
    have hdir : t • v ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]; exact (vectorSpan ℝ P).smul_mem t hvP
    simpa [xstar, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hp.1
  have hxstar_f₀ : f₀ xstar = 0 := by
    rw [affineMap_apply_add, map_smul, smul_eq_mul]
    dsimp [t]
    rw [div_mul_cancel₀ _ hvf₀]
    ring
  have hxstar_g : ∀ g ∈ J_H, g xstar = 0 := fun g hg => by
    rw [affineMap_apply_add, map_smul, smul_eq_mul, hvg g hg, mul_zero, add_zero, hp.2 g hg]
  have hxz_P : xstar - z ∈ vectorSpan ℝ P := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hxstarA (subset_affineSpan ℝ P (hHP hzH))
  have hxz_f₀ : f₀.linear (xstar - z) = 0 := by
    rw [← affineMap_apply_sub f₀ xstar z, hxstar_f₀, hzf₀, sub_self]
  have hsum_zero : ∑ g ∈ J_H, lam g * g.linear (xstar - z) = 0 := by
    rw [hcomb (xstar - z) hxz_P, hxz_f₀, mul_zero]
  have hsum_neg : ∑ g ∈ J_H, lam g * g.linear (xstar - z) < 0 := by
    refine Finset.sum_neg ?_ hJH_ne
    intro g hg
    rw [← affineMap_apply_sub g xstar z, hxstar_g g hg, zero_sub]
    exact mul_neg_of_pos_of_neg (hlam_pos g hg) (neg_neg_of_pos (hzpos g hg))
  linarith

/-- **Claim B** (Writeup: Lemma 1, Claim B, §3): If there exists `v₀ ∈ P \ H` lying in every
neighboring facet of `H` (`∀ g ∈ J_H, g v₀ = 0`), then `P = convexHull ℝ (insert v₀ H)`. -/
lemma claimB_pyramid_of_common_vertex {P H : Set E} {f₀ : E →ᵃ[ℝ] ℝ}
    {J_H : Finset (E →ᵃ[ℝ] ℝ)}
    (hPconv : Convex ℝ P)
    (hHP : H ⊆ P)
    (hH_poly : IsVPolytope H)
    (hH_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ H))
    (hH_vspan : vectorSpan ℝ H = LinearMap.ker f₀.linear ⊓ vectorSpan ℝ P)
    (hH_aff : (affineSpan ℝ H : Set E) = {x ∈ affineSpan ℝ P | f₀ x = 0})
    (hH_rep : H = {x : E | x ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g x})
    (hP_nonneg_f₀ : ∀ x ∈ P, 0 ≤ f₀ x)
    (hP_nonneg_g : ∀ g ∈ J_H, ∀ x ∈ P, 0 ≤ g x)
    {z : E} (hzH : z ∈ H) (hzf₀ : f₀ z = 0) (hzpos : ∀ g ∈ J_H, 0 < g z)
    {v₀ : E} (hv₀P : v₀ ∈ P) (hv₀f₀ : 0 < f₀ v₀) (hv₀g : ∀ g ∈ J_H, g v₀ = 0) :
    P = convexHull ℝ (insert v₀ H) := by
  obtain ⟨hJH_ne, _, lam, μ, hlam_pos, hcomb⟩ :=
    facet_normals_pos_span hH_poly hH_dim hH_vspan hH_rep hzH hzpos
  have hsubsing := claimA_neighbor_facets_subsingleton hHP hH_poly hH_dim hH_vspan hH_rep
    hzH hzf₀ hzpos
  -- Determine `μ < 0` using `v₀ - z`
  have hv₀z_P : v₀ - z ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hv₀P (hHP hzH)
  have hμ_neg : μ < 0 := by
    have hval := hcomb (v₀ - z) hv₀z_P
    rw [← affineMap_apply_sub f₀ v₀ z, hzf₀, sub_zero] at hval
    have hsum_neg : ∑ g ∈ J_H, lam g * g.linear (v₀ - z) < 0 := by
      refine Finset.sum_neg ?_ hJH_ne
      intro g hg
      rw [← affineMap_apply_sub g v₀ z, hv₀g g hg, zero_sub]
      exact mul_neg_of_pos_of_neg (hlam_pos g hg) (neg_neg_of_pos (hzpos g hg))
    nlinarith
  apply Set.Subset.antisymm
  · intro x hxP
    have hxv₀_P : x - v₀ ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hxP hv₀P
    have hval := hcomb (x - v₀) hxv₀_P
    rw [← affineMap_apply_sub f₀ x v₀] at hval
    have hsum_nonneg : 0 ≤ ∑ g ∈ J_H, lam g * g.linear (x - v₀) := by
      refine Finset.sum_nonneg fun g hg => ?_
      rw [← affineMap_apply_sub g x v₀, hv₀g g hg, sub_zero]
      exact mul_nonneg (hlam_pos g hg).le (hP_nonneg_g g hg x hxP)
    have hfx_le : f₀ x ≤ f₀ v₀ := by nlinarith
    have hfx_nonneg : 0 ≤ f₀ x := hP_nonneg_f₀ x hxP
    by_cases htop : f₀ x = f₀ v₀
    · -- `f₀ x = f₀ v₀` forces `g x = 0` for all `g ∈ J_H`, hence `x = v₀` by Claim A
      have hsum0 : ∑ g ∈ J_H, lam g * g x = 0 := by
        have h1 : ∑ g ∈ J_H, lam g * g.linear (x - v₀) = 0 := by
          rw [hval, htop, sub_self, mul_zero]
        rw [← h1]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [← affineMap_apply_sub g x v₀, hv₀g g hg, sub_zero]
      have hxg0 : ∀ g ∈ J_H, g x = 0 := by
        intro g hg
        have hterm0 : lam g * g x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
            mul_nonneg (hlam_pos k hk).le (hP_nonneg_g k hk x hxP)).mp hsum0 g hg
        exact (mul_eq_zero.mp hterm0).resolve_left (hlam_pos g hg).ne'
      have hx_eq : x = v₀ :=
        hsubsing ⟨subset_affineSpan ℝ P hxP, hxg0⟩ ⟨subset_affineSpan ℝ P hv₀P, hv₀g⟩
      rw [hx_eq]
      exact subset_convexHull ℝ _ (Set.mem_insert v₀ H)
    · by_cases hbot : f₀ x = 0
      · -- `f₀ x = 0` gives `x ∈ H`
        have hxH : x ∈ H := by
          have hxA_H : x ∈ affineSpan ℝ H :=
            (Set.ext_iff.mp hH_aff x).mpr ⟨subset_affineSpan ℝ P hxP, hbot⟩
          have hmem : x ∈ {y : E | y ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g y} :=
            ⟨hxA_H, fun g hg => hP_nonneg_g g hg x hxP⟩
          exact hH_rep.symm ▸ hmem
        exact subset_convexHull ℝ _ (Set.mem_insert_of_mem v₀ hxH)
      · -- `0 < f₀ x < f₀ v₀`: project from `v₀` through `x` onto `H`
        have hfx_pos : 0 < f₀ x := lt_of_le_of_ne hfx_nonneg (Ne.symm hbot)
        have hfx_lt : f₀ x < f₀ v₀ := lt_of_le_of_ne hfx_le htop
        let t : ℝ := (f₀ v₀ - f₀ x) / f₀ v₀
        have ht_pos : 0 < t := div_pos (by linarith) hv₀f₀
        have ht_lt1 : t < 1 := (div_lt_one hv₀f₀).mpr (by linarith)
        let y : E := v₀ + t⁻¹ • (x - v₀)
        have hyA_P : y ∈ affineSpan ℝ P := by
          have hdir : t⁻¹ • (x - v₀) ∈ (affineSpan ℝ P).direction := by
            rw [direction_affineSpan]; exact (vectorSpan ℝ P).smul_mem t⁻¹ hxv₀_P
          simpa [y, vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ P hv₀P)
        have hyf₀ : f₀ y = 0 := by
          rw [affineMap_apply_add, map_smul, smul_eq_mul, ← affineMap_apply_sub f₀ x v₀]
          dsimp [t]
          field_simp [hv₀f₀.ne', (show f₀ v₀ - f₀ x ≠ 0 by linarith)]
          ring
        have hyH : y ∈ H := by
          have hyA_H : y ∈ affineSpan ℝ H :=
            (Set.ext_iff.mp hH_aff y).mpr ⟨hyA_P, hyf₀⟩
          have hmem : y ∈ {w : E | w ∈ affineSpan ℝ H ∧ ∀ g ∈ J_H, 0 ≤ g w} := by
            refine ⟨hyA_H, fun g hg => ?_⟩
            rw [affineMap_apply_add, map_smul, smul_eq_mul, ← affineMap_apply_sub g x v₀,
              hv₀g g hg, sub_zero, zero_add]
            exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (hP_nonneg_g g hg x hxP)
          exact hH_rep.symm ▸ hmem
        have hx_comb : (1 - t) • v₀ + t • y = x := by
          have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
          simp only [y, smul_add, smul_sub, smul_smul, sub_smul, one_smul, htt]
          abel
        rw [← hx_comb]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (Set.mem_insert v₀ H))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem v₀ hyH))
          (by linarith) ht_pos.le (by ring)
  · refine convexHull_min ?_ hPconv
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxH
    · exact hv₀P
    · exact hHP hxH

end ClaimsAB

/-! ## Section 2: Lemma 1 (Geometric Form) -/

section GeometricLemma1

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Helper: every point in `convexHull ℝ (insert v₀ H)` (for nonempty convex `H`) is of the form
`(1 - t) • v₀ + t • y` for some `t ∈ [0, 1]` and `y ∈ H`. -/
lemma mem_convexHull_insert_iff_comb {H : Set E} (hH : Convex ℝ H) (hHne : H.Nonempty)
    {v₀ x : E} (hx : x ∈ convexHull ℝ (insert v₀ H)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ H, x = (1 - t) • v₀ + t • y := by
  have hsub : convexHull ℝ (insert v₀ H) ⊆
      {z : E | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ H, z = (1 - t) • v₀ + t • y} := by
    refine convexHull_min ?_ ?_
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzH
      · obtain ⟨y₀, hy₀⟩ := hHne
        exact ⟨0, le_rfl, zero_le_one, y₀, hy₀, by simp⟩
      · exact ⟨1, zero_le_one, le_rfl, z, hzH, by simp⟩
    · rintro z₁ ⟨t₁, ht₁0, ht₁1, y₁, hy₁, rfl⟩ z₂ ⟨t₂, ht₂0, ht₂1, y₂, hy₂, rfl⟩ a b ha hb hab
      let t := a * t₁ + b * t₂
      have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁0) (mul_nonneg hb ht₂0)
      have ht1 : t ≤ 1 := by nlinarith
      by_cases ht_eq0 : t = 0
      · have hat1 : a * t₁ = 0 := by nlinarith [mul_nonneg ha ht₁0, mul_nonneg hb ht₂0]
        have hbt2 : b * t₂ = 0 := by nlinarith [mul_nonneg ha ht₁0, mul_nonneg hb ht₂0]
        obtain ⟨y₀, hy₀⟩ := hHne
        refine ⟨0, le_rfl, zero_le_one, y₀, hy₀, ?_⟩
        simp only [sub_zero, one_smul, zero_smul, add_zero, smul_add, smul_smul]
        rw [hat1, hbt2, zero_smul, zero_smul, add_zero, add_zero, ← add_smul]
        have h1 : a * (1 - t₁) + b * (1 - t₂) = 1 := by linarith
        rw [h1, one_smul]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
        let y := (a * t₁ / t) • y₁ + (b * t₂ / t) • y₂
        have hyH : y ∈ H := hH hy₁ hy₂
          (div_nonneg (mul_nonneg ha ht₁0) ht_pos.le)
          (div_nonneg (mul_nonneg hb ht₂0) ht_pos.le)
          (by rw [← add_div, div_self ht_pos.ne'])
        refine ⟨t, ht0, ht1, y, hyH, ?_⟩
        have h1 : t * (a * t₁ / t) = a * t₁ := mul_div_cancel₀ _ ht_pos.ne'
        have h2 : t * (b * t₂ / t) = b * t₂ := mul_div_cancel₀ _ ht_pos.ne'
        have hcoeff : a * (1 - t₁) + b * (1 - t₂) = 1 - t := by dsimp [t]; linarith
        simp only [y, smul_add, smul_smul, h1, h2]
        rw [← hcoeff, add_smul]
        abel
  exact hsub hx

/-- **Lemma 1 (Antipodal Non-Face Lemma, geometric form):**
Writeup: Lemma 1 (§3).
Let `P` be a nonempty V-polytope in a finite-dimensional real vector space `E` that is NOT a
geometric simplex. Then there exists an affine functional `X : E →ᵃ[ℝ] ℝ` with
`∀ s ∈ P, -1 ≤ X s ∧ X s ≤ 1`, nonempty antipodal faces `F₋ = {s ∈ P | X s = -1}` and
`F₊ = {s ∈ P | X s = 1}`, such that the minimal face `G = minimalFace P (F₋ ∪ F₊)` satisfies
`¬ (G ⊆ affineSpan ℝ (F₋ ∪ F₊))`. -/
theorem antipodal_nonface_geometric {P : Set E} (hP : IsVPolytope P) (hne : P.Nonempty)
    (hns : ¬ IsGeometricSimplex P) :
    ∃ X : E →ᵃ[ℝ] ℝ,
      (∀ s ∈ P, -1 ≤ X s ∧ X s ≤ 1) ∧
      ({s ∈ P | X s = -1}).Nonempty ∧
      ({s ∈ P | X s = 1}).Nonempty ∧
      ¬ (minimalFace P ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1}) ⊆
          affineSpan ℝ ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1})) := by
  classical
  -- Strong induction on `d = finrank ℝ (vectorSpan ℝ P)`
  suffices hind : ∀ (d : ℕ) (P : Set E),
      Module.finrank ℝ (vectorSpan ℝ P) = d →
      IsVPolytope P → P.Nonempty → ¬ IsGeometricSimplex P →
      ∃ X : E →ᵃ[ℝ] ℝ,
        (∀ s ∈ P, -1 ≤ X s ∧ X s ≤ 1) ∧
        ({s ∈ P | X s = -1}).Nonempty ∧
        ({s ∈ P | X s = 1}).Nonempty ∧
        ¬ (minimalFace P ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1}) ⊆
            affineSpan ℝ ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1})) by
    exact hind (Module.finrank ℝ (vectorSpan ℝ P)) P rfl hP hne hns
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hdim hP hne hns
    have hd2 : 2 ≤ d := hdim ▸ two_le_finrank_of_not_isGeometricSimplex hP hne hns
    obtain ⟨V, hPV⟩ := hP
    have hPconv : Convex ℝ P := hPV ▸ convex_convexHull ℝ _
    have hVne : V.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hPV, hemp, Finset.coe_empty, convexHull_empty] at hne
      exact hne.ne_empty rfl
    -- Obtain irredundant H-representation `J` of `P`
    obtain ⟨J, hJrep, hJpos, hJirr⟩ := exists_irredundant_hrep ⟨V, hPV⟩
    have hJnonneg : ∀ f ∈ J, ∀ x ∈ P, 0 ≤ f x := fun f hf x hx => (hJrep ▸ hx).2 f hf
    -- `J` is nonempty because `dim P = d ≥ 2` and `P` is a V-polytope
    have hJne : J.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hne_bot : vectorSpan ℝ P ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      obtain ⟨x₀, hx₀P⟩ := hne
      apply isVPolytope_no_ray ⟨V, hPV⟩ hu0
      intro t _
      have hmemA : x₀ + t • u ∈ affineSpan ℝ P := by
        have hdir : t • u ∈ (affineSpan ℝ P).direction := by
          rw [direction_affineSpan]; exact (vectorSpan ℝ P).smul_mem t huW
        simpa [vadd_eq_add, add_comm] using
          AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ P hx₀P)
      have hmem : x₀ + t • u ∈ {x : E | x ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f x} :=
        ⟨hmemA, by simp [hemp]⟩
      exact hJrep.symm ▸ hmem
    -- Pick a facet `H = {x ∈ P | f₀ x = 0}`
    obtain ⟨f₀, hf₀J⟩ := hJne
    let H : Set E := {x ∈ P | f₀ x = 0}
    have hH_face : IsPolytopeFace P H := isPolytopeFace_exposed_zero hPconv f₀ (hJnonneg f₀ hf₀J)
    have hH_poly : IsVPolytope H := isVPolytope_of_face ⟨V, hPV⟩ hH_face
    have hHP : H ⊆ P := hH_face.2.subset
    obtain ⟨⟨z, hzH, hzpos_all⟩, hH_vspan, hH_aff, hH_dim_eq⟩ :=
      facet_geometry_of_irredundant hPconv hne hJrep hJpos hJirr hf₀J
    have hHne : H.Nonempty := ⟨z, hzH⟩
    have hH_dim_eq' : Module.finrank ℝ (vectorSpan ℝ H) + 1 = Module.finrank ℝ (vectorSpan ℝ P) :=
      hH_dim_eq
    have hH_dim : Module.finrank ℝ (vectorSpan ℝ H) = d - 1 := by omega
    have hH_dim_ge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ H) := by omega
    -- Irredundant H-representation `J_H ⊆ J.erase f₀` of `H` inside `affineSpan ℝ H`
    have hH_rep_erase : H = {x : E | x ∈ affineSpan ℝ H ∧ ∀ g ∈ J.erase f₀, 0 ≤ g x} := by
      ext x
      constructor
      · intro hxH
        exact ⟨subset_affineSpan ℝ H hxH,
          fun g hg => hJnonneg g (Finset.mem_of_mem_erase hg) x (hHP hxH)⟩
      · rintro ⟨hxA_H, hxg⟩
        have hx_pair : x ∈ {y ∈ affineSpan ℝ P | f₀ y = 0} := hH_aff ▸ hxA_H
        have hxP : x ∈ P := by
          have : x ∈ {y : E | y ∈ affineSpan ℝ P ∧ ∀ f ∈ J, 0 ≤ f y} := by
            refine ⟨hx_pair.1, fun f hf => ?_⟩
            by_cases hff₀ : f = f₀
            · rw [hff₀, hx_pair.2]
            · exact hxg f (Finset.mem_erase.mpr ⟨hff₀, hf⟩)
          exact hJrep.symm ▸ this
        exact ⟨hxP, hx_pair.2⟩
    have hH_pos_erase : ∀ g ∈ J.erase f₀, ∃ p ∈ H, 0 < g p := fun g hg =>
      ⟨z, hzH, hzpos_all g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)⟩
    obtain ⟨J_H, hJH_sub, hJH_rep, hJH_pos, hJH_irr⟩ :=
      exists_irredundant_hrep_of_hrep (J.erase f₀) hH_rep_erase hH_pos_erase
    have hJH_in_J : ∀ g ∈ J_H, g ∈ J := fun g hg => Finset.mem_of_mem_erase (hJH_sub hg)
    have hJH_ne_f₀ : ∀ g ∈ J_H, g ≠ f₀ := fun g hg => Finset.ne_of_mem_erase (hJH_sub hg)
    have hzpos_JH : ∀ g ∈ J_H, 0 < g z := fun g hg =>
      hzpos_all g (hJH_in_J g hg) (hJH_ne_f₀ g hg)
    -- Opposite face `E_max = argmax_{x ∈ P} f₀ x`
    obtain ⟨M₀, hM₀_le, v_max, hv_max_V, hv_max_eq⟩ := isVPolytope_exists_max_affine hVne f₀
    have hM₀_pos : 0 < M₀ := by
      obtain ⟨p, hpP, hpf₀⟩ := hJpos f₀ hf₀J
      have hpV : p ∈ convexHull ℝ (V : Set E) := hPV ▸ hpP
      linarith [hM₀_le p hpV]
    let E_max : Set E := {x ∈ P | f₀ x = M₀}
    have hEmax_ne : E_max.Nonempty := ⟨v_max, hPV ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv_max_V),
      hv_max_eq⟩
    -- Split into Case 1 (`∃ g ∈ J_H, ∃ x ∈ E_max, 0 < g x`) and Case 2 (`∀ g ∈ J_H, ∀ x ∈ E_max, g x = 0`)
    by_cases hCase1 : ∃ g ∈ J_H, ∃ x ∈ E_max, 0 < g x
    · -- **CASE 1:** Perturb `f₀` by `ε • g` for small `ε > 0`
      obtain ⟨g, hgJH, x_wit, hx_wit_E, hxg_pos⟩ := hCase1
      have hgJ : g ∈ J := hJH_in_J g hgJH
      have hgf₀ : g ≠ f₀ := hJH_ne_f₀ g hgJH
      -- Ridge `F_g = {x ∈ H | g x = 0} = {x ∈ P | f₀ x = 0 ∧ g x = 0}`
      let F_g : Set E := {x ∈ H | g x = 0}
      obtain ⟨⟨w_F, hw_F_mem, _⟩, hFg_vspan, _, hFg_dim_eq⟩ :=
        facet_geometry_of_irredundant hH_face.1 hHne hJH_rep hJH_pos hJH_irr hgJH
      have hFg_ne : F_g.Nonempty := ⟨w_F, hw_F_mem⟩
      have hFg_P : F_g ⊆ P := fun _ hx => hHP hx.1
      have hFg_vspan_P :
          vectorSpan ℝ F_g = LinearMap.ker f₀.linear ⊓ LinearMap.ker g.linear ⊓ vectorSpan ℝ P := by
        rw [hFg_vspan, hH_vspan]
        ext u
        simp only [Submodule.mem_inf]
        tauto
      have hFg_dim_eq' : Module.finrank ℝ (vectorSpan ℝ F_g) + 1 =
          Module.finrank ℝ (vectorSpan ℝ H) := hFg_dim_eq
      have hFg_dim : Module.finrank ℝ (vectorSpan ℝ F_g) = d - 2 := by omega
      -- Maximize `g` on `V_max := V.filter (f₀ · = M₀)`
      let V_max : Finset E := V.filter (fun v => f₀ v = M₀)
      have hVmax_ne : V_max.Nonempty := ⟨v_max, Finset.mem_filter.mpr ⟨hv_max_V, hv_max_eq⟩⟩
      obtain ⟨v_gmax, hv_gmax_mem, hMg_max⟩ := V_max.exists_max_image g hVmax_ne
      let M_g : ℝ := g v_gmax
      -- Show `M_g > 0` using `x_wit ∈ E_max` with `g x_wit > 0`
      have hMg_pos : 0 < M_g := by
        have hxV : x_wit ∈ convexHull ℝ (V : Set E) := hPV ▸ hx_wit_E.1
        rw [mem_convexHull_finset_iff] at hxV
        rcases hxV with ⟨w, hw, hsum1, hx_eq⟩
        have hfx : ∑ v ∈ V, w v * f₀ v = M₀ := by
          rw [← affineMap_sum_smul hsum1 f₀, hx_eq, hx_wit_E.2]
        have hgx : ∑ v ∈ V, w v * g v = g x_wit := by
          rw [← affineMap_sum_smul hsum1 g, hx_eq]
        -- Any `v ∈ V` with `w v > 0` must have `f₀ v = M₀`
        have hw_supp : ∀ v ∈ V, 0 < w v → v ∈ V_max := by
          intro v hv hwpos
          refine Finset.mem_filter.mpr ⟨hv, ?_⟩
          by_contra hne_M
          have hlt_M : f₀ v < M₀ :=
            lt_of_le_of_ne (hM₀_le v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))) hne_M
          have hsum_lt : ∑ u ∈ V, w u * f₀ u < ∑ u ∈ V, w u * M₀ := by
            refine Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left
              (hM₀_le u (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))) (hw u hu))
              ⟨v, hv, mul_lt_mul_of_pos_left hlt_M hwpos⟩
          rw [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
          linarith
        have hle_Mg : g x_wit ≤ M_g := by
          rw [← hgx]
          calc ∑ v ∈ V, w v * g v
              ≤ ∑ v ∈ V, w v * M_g := by
                refine Finset.sum_le_sum fun v hv => ?_
                by_cases hwp : 0 < w v
                · exact mul_le_mul_of_nonneg_left (hMg_max v (hw_supp v hv hwp)) (hw v hv)
                · have hw0 : w v = 0 := le_antisymm (not_lt.mp hwp) (hw v hv)
                  rw [hw0, zero_mul, zero_mul]
            _ = (∑ v ∈ V, w v) * M_g := (Finset.sum_mul _ _ _).symm
            _ = M_g := by rw [hsum1, one_mul]
        linarith
      -- Choose `ε > 0` small enough so `f₀ + ε • g` achieves its max on `P` strictly on `E_max`
      let V_rest : Finset E := V.filter (fun v => f₀ v < M₀)
      obtain ⟨M_gall, hMgall_le, _, _, _⟩ := isVPolytope_exists_max_affine hVne g
      have hMgall_pos : 0 < M_gall + 1 := by
        have hv_gmax_V : v_gmax ∈ V := (Finset.mem_filter.mp hv_gmax_mem).1
        have := hMgall_le v_gmax (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv_gmax_V))
        linarith
      have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ V_rest, f₀ v + ε * g v < M₀ := by
        by_cases hVr : V_rest.Nonempty
        · obtain ⟨v_r, hv_r, hmin_gap⟩ := V_rest.exists_min_image (fun v => M₀ - f₀ v) hVr
          have hgap_pos : 0 < M₀ - f₀ v_r := by linarith [(Finset.mem_filter.mp hv_r).2]
          refine ⟨(M₀ - f₀ v_r) / (2 * (M_gall + 1)), div_pos hgap_pos (by linarith), fun v hv => ?_⟩
          have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
          have hgap_v : M₀ - f₀ v_r ≤ M₀ - f₀ v := hmin_gap v hv
          have hgv_le : g v ≤ M_gall := hMgall_le v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvV))
          have hgv_nonneg : 0 ≤ g v :=
            hJnonneg g hgJ v (hPV ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hvV))
          have hprod : (M₀ - f₀ v_r) / (2 * (M_gall + 1)) * g v ≤ (M₀ - f₀ v_r) / 2 := by
            calc (M₀ - f₀ v_r) / (2 * (M_gall + 1)) * g v
                ≤ (M₀ - f₀ v_r) / (2 * (M_gall + 1)) * (M_gall + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (div_pos hgap_pos (by linarith)).le
              _ = (M₀ - f₀ v_r) / 2 := by field_simp [hMgall_pos.ne']
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hVr
          exact ⟨1, zero_lt_one, by simp [hVr]⟩
      obtain ⟨ε, hεpos, hε_rest⟩ := hε_ex
      -- Define `c := f₀ + ε • g` as an affine functional, and rescale onto `[-1, 1]`
      let M_c : ℝ := M₀ + ε * M_g
      have hMc_pos : 0 < M_c := by positivity
      let X : E →ᵃ[ℝ] ℝ :=
        { toFun := fun x => (2 / M_c) * (f₀ x + ε * g x) - 1
          linear := (2 / M_c) • (f₀.linear + ε • g.linear)
          map_vadd' := fun p v => by
            simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
            rw [add_comm v p, affineMap_apply_add f₀ p v, affineMap_apply_add g p v]
            ring }
      -- Check bounds and exact extremal sets of `X` on `P`
      have hX_bounds : ∀ x ∈ P, -1 ≤ X x ∧ X x ≤ 1 := by
        intro x hxP
        have hfx0 : 0 ≤ f₀ x := hJnonneg f₀ hf₀J x hxP
        have hgx0 : 0 ≤ g x := hJnonneg g hgJ x hxP
        have hlo : -1 ≤ X x := by
          change -1 ≤ (2 / M_c) * (f₀ x + ε * g x) - 1
          have : 0 ≤ (2 / M_c) * (f₀ x + ε * g x) := by positivity
          linarith
        have hhi : X x ≤ 1 := by
          change (2 / M_c) * (f₀ x + ε * g x) - 1 ≤ 1
          have hcx : f₀ x + ε * g x ≤ M_c := by
            have hxV : x ∈ convexHull ℝ (V : Set E) := hPV ▸ hxP
            rw [mem_convexHull_finset_iff] at hxV
            rcases hxV with ⟨w, hw, hsum1, rfl⟩
            rw [affineMap_sum_smul hsum1 f₀, affineMap_sum_smul hsum1 g, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            have hterm : ∀ v ∈ V, w v * f₀ v + ε * (w v * g v) ≤ w v * M_c := by
              intro v hv
              have hv_bound : f₀ v + ε * g v ≤ M_c := by
                have hfv_le : f₀ v ≤ M₀ :=
                  hM₀_le v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
                by_cases hfeq : f₀ v = M₀
                · have hgv : g v ≤ M_g := hMg_max v (Finset.mem_filter.mpr ⟨hv, hfeq⟩)
                  dsimp [M_c]; nlinarith
                · have hlt : f₀ v < M₀ := lt_of_le_of_ne hfv_le hfeq
                  have := hε_rest v (Finset.mem_filter.mpr ⟨hv, hlt⟩)
                  dsimp [M_c]; nlinarith
              have := mul_le_mul_of_nonneg_left hv_bound (hw v hv)
              linarith
            calc ∑ v ∈ V, (w v * f₀ v + ε * (w v * g v))
                ≤ ∑ v ∈ V, w v * M_c := Finset.sum_le_sum hterm
              _ = (∑ v ∈ V, w v) * M_c := (Finset.sum_mul _ _ _).symm
              _ = M_c := by rw [hsum1, one_mul]
          have h1 : (2 / M_c) * (f₀ x + ε * g x) ≤ (2 / M_c) * M_c :=
            mul_le_mul_of_nonneg_left hcx (by positivity)
          have h2 : (2 / M_c) * M_c = 2 := by field_simp [hMc_pos.ne']
          linarith
        exact ⟨hlo, hhi⟩
      -- Identify `F₋ = {x ∈ P | X x = -1} = F_g`
      have hFminus_eq : {s ∈ P | X s = -1} = F_g := by
        ext x
        constructor
        · rintro ⟨hxP, hXeq⟩
          change (2 / M_c) * (f₀ x + ε * g x) - 1 = -1 at hXeq
          have hsum0 : f₀ x + ε * g x = 0 := by
            have h1 : (2 / M_c) * (f₀ x + ε * g x) = 0 := by linarith
            exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero two_ne_zero hMc_pos.ne')
          have hfx0 : 0 ≤ f₀ x := hJnonneg f₀ hf₀J x hxP
          have hgx0 : 0 ≤ g x := hJnonneg g hgJ x hxP
          have hf0x : f₀ x = 0 := by nlinarith
          have hgx : g x = 0 := by nlinarith
          exact ⟨⟨hxP, hf0x⟩, hgx⟩
        · rintro ⟨⟨hxP, hf0x⟩, hgx⟩
          refine ⟨hxP, ?_⟩
          change (2 / M_c) * (f₀ x + ε * g x) - 1 = -1
          rw [hf0x, hgx]; ring
      -- Identify `F₊ = {x ∈ P | X x = 1} = {x ∈ P | f₀ x = M₀ ∧ g x = M_g}`
      have hFplus_eq : {s ∈ P | X s = 1} = {s ∈ P | f₀ s = M₀ ∧ g s = M_g} := by
        ext x
        constructor
        · rintro ⟨hxP, hXeq⟩
          change (2 / M_c) * (f₀ x + ε * g x) - 1 = 1 at hXeq
          have hcx : f₀ x + ε * g x = M_c := by
            have h1 : (2 / M_c) * (f₀ x + ε * g x) = 2 := by linarith
            have h2 := congrArg (fun r => (M_c / 2) * r) h1
            have h3 : (M_c / 2) * (2 / M_c) = 1 := by field_simp [hMc_pos.ne']
            linarith [show (M_c / 2) * ((2 / M_c) * (f₀ x + ε * g x)) = f₀ x + ε * g x by
              rw [← mul_assoc, h3, one_mul]]
          -- Express `x` as convex combination of `V` to force `f₀ x = M₀` and `g x = M_g`
          have hxV : x ∈ convexHull ℝ (V : Set E) := hPV ▸ hxP
          rw [mem_convexHull_finset_iff] at hxV
          rcases hxV with ⟨w, hw, hsum1, rfl⟩
          have hcx_sum : ∑ v ∈ V, w v * (f₀ v + ε * g v) = M_c := by
            have h1 := affineMap_sum_smul (p := id) hsum1 f₀
            have h2 := affineMap_sum_smul (p := id) hsum1 g
            simp only [id_eq] at h1 h2
            rw [h1, h2] at hcx
            rw [← hcx, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
          have hv_supp : ∀ v ∈ V, 0 < w v → f₀ v = M₀ ∧ g v = M_g := by
            intro v hv hwpos
            have hle_all : ∀ u ∈ V, f₀ u + ε * g u ≤ M_c := fun u hu => by
              have hfu : f₀ u ≤ M₀ := hM₀_le u (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
              by_cases hfeq : f₀ u = M₀
              · have hgu : g u ≤ M_g := hMg_max u (Finset.mem_filter.mpr ⟨hu, hfeq⟩)
                dsimp [M_c]; nlinarith
              · have := hε_rest u (Finset.mem_filter.mpr ⟨hu, lt_of_le_of_ne hfu hfeq⟩)
                dsimp [M_c]; nlinarith
            have heq_v : f₀ v + ε * g v = M_c := by
              by_contra hne_v
              have hlt_v : f₀ v + ε * g v < M_c := lt_of_le_of_ne (hle_all v hv) hne_v
              have hsum_lt : ∑ u ∈ V, w u * (f₀ u + ε * g u) < ∑ u ∈ V, w u * M_c :=
                Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hle_all u hu) (hw u hu))
                  ⟨v, hv, mul_lt_mul_of_pos_left hlt_v hwpos⟩
              rw [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
              linarith
            have hfv_eq : f₀ v = M₀ := by
              by_contra hne_M
              have hfv_lt : f₀ v < M₀ :=
                lt_of_le_of_ne (hM₀_le v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))) hne_M
              have := hε_rest v (Finset.mem_filter.mpr ⟨hv, hfv_lt⟩)
              dsimp [M_c] at heq_v; nlinarith
            have hgv_eq : g v = M_g := by dsimp [M_c] at heq_v; nlinarith
            exact ⟨hfv_eq, hgv_eq⟩
          refine ⟨hxP, ?_, ?_⟩
          · rw [affineMap_sum_smul hsum1 f₀]
            calc ∑ v ∈ V, w v * f₀ v
                = ∑ v ∈ V, w v * M₀ := by
                  refine Finset.sum_congr rfl fun v hv => ?_
                  by_cases hwp : 0 < w v
                  · rw [(hv_supp v hv hwp).1]
                  · have hw0 : w v = 0 := le_antisymm (not_lt.mp hwp) (hw v hv)
                    rw [hw0, zero_mul, zero_mul]
              _ = M₀ := by rw [← Finset.sum_mul, hsum1, one_mul]
          · rw [affineMap_sum_smul hsum1 g]
            calc ∑ v ∈ V, w v * g v
                = ∑ v ∈ V, w v * M_g := by
                  refine Finset.sum_congr rfl fun v hv => ?_
                  by_cases hwp : 0 < w v
                  · rw [(hv_supp v hv hwp).2]
                  · have hw0 : w v = 0 := le_antisymm (not_lt.mp hwp) (hw v hv)
                    rw [hw0, zero_mul, zero_mul]
              _ = M_g := by rw [← Finset.sum_mul, hsum1, one_mul]
        · rintro ⟨hxP, hf0x, hgx⟩
          refine ⟨hxP, ?_⟩
          change (2 / M_c) * (f₀ x + ε * g x) - 1 = 1
          rw [hf0x, hgx]
          dsimp [M_c]
          field_simp [hMc_pos.ne']
          ring
      have hFplus_ne : ({s ∈ P | X s = 1}).Nonempty := by
        rw [hFplus_eq]
        exact ⟨v_gmax, hPV ▸ subset_convexHull ℝ _
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hv_gmax_mem).1),
          (Finset.mem_filter.mp hv_gmax_mem).2, rfl⟩
      have hFminus_ne : ({s ∈ P | X s = -1}).Nonempty := hFminus_eq.symm ▸ hFg_ne
      refine ⟨X, hX_bounds, hFminus_ne, hFplus_ne, ?_⟩
      -- Show `minimalFace P (F₋ ∪ F₊) ⊄ affineSpan ℝ (F₋ ∪ F₊)` by dimension + Diamond Property
      intro hG_sub_aff
      let S_pm : Set E := {s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1}
      let G : Set E := minimalFace P S_pm
      have hS_pm_sub : S_pm ⊆ P := Set.union_subset (fun _ h => h.1) (fun _ h => h.1)
      have hG_face : IsPolytopeFace P G := isPolytopeFace_minimalFace hPconv hS_pm_sub
      have hG_ne : G.Nonempty := hFminus_ne.mono (Set.subset_union_left.trans subset_minimalFace)
      -- Bound `finrank ℝ (vectorSpan ℝ S_pm) ≤ d - 1`
      obtain ⟨x₀, hx₀_plus⟩ := hFplus_ne
      have hx₀_fg : f₀ x₀ = M₀ ∧ g x₀ = M_g := (hFplus_eq ▸ hx₀_plus).2
      have hS_vspan_le : vectorSpan ℝ S_pm ≤ vectorSpan ℝ F_g ⊔ Submodule.span ℝ {x₀ - w_F} := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro u ⟨a, ha, b, hb, rfl⟩
        have hdiff_in : ∀ y ∈ S_pm, y - w_F ∈ vectorSpan ℝ F_g ⊔ Submodule.span ℝ {x₀ - w_F} := by
          intro y hy
          rcases hy with hy_m | hy_p
          · have hyFg : y ∈ F_g := hFminus_eq ▸ hy_m
            exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hyFg hw_F_mem)
          · have hy_fg : f₀ y = M₀ ∧ g y = M_g := (hFplus_eq ▸ hy_p).2
            have hyx₀_P : y - x₀ ∈ vectorSpan ℝ P :=
              vsub_mem_vectorSpan ℝ hy_p.1 hx₀_plus.1
            have hyx₀_f₀ : f₀.linear (y - x₀) = 0 := by
              rw [← affineMap_apply_sub f₀ y x₀, hy_fg.1, hx₀_fg.1, sub_self]
            have hyx₀_g : g.linear (y - x₀) = 0 := by
              rw [← affineMap_apply_sub g y x₀, hy_fg.2, hx₀_fg.2, sub_self]
            have hyx₀_Fg : y - x₀ ∈ vectorSpan ℝ F_g := by
              rw [hFg_vspan_P]; exact ⟨⟨hyx₀_f₀, hyx₀_g⟩, hyx₀_P⟩
            have hdecomp : y - w_F = (y - x₀) + (x₀ - w_F) := by abel
            rw [hdecomp]
            exact Submodule.add_mem_sup hyx₀_Fg (Submodule.subset_span (Set.mem_singleton _))
        change a -ᵥ b ∈ vectorSpan ℝ F_g ⊔ Submodule.span ℝ {x₀ - w_F}
        have hdecomp : a -ᵥ b = (a - w_F) - (b - w_F) := by simp [vsub_eq_sub]
        rw [hdecomp]
        exact Submodule.sub_mem _ (hdiff_in a ha) (hdiff_in b hb)
      have hS_finrank_le : Module.finrank ℝ (vectorSpan ℝ S_pm) ≤ d - 1 := by
        have h1 := Submodule.finrank_mono hS_vspan_le
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F_g)
          (Submodule.span ℝ {x₀ - w_F})
        have h3 : Module.finrank ℝ (Submodule.span ℝ {x₀ - w_F}) ≤ 1 := by
          by_cases h0 : x₀ - w_F = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]
            exact Nat.zero_le 1
          · rw [finrank_span_singleton h0]
        omega
      have hG_finrank_le : Module.finrank ℝ (vectorSpan ℝ G) ≤ d - 1 := by
        have hG_vle : vectorSpan ℝ G ≤ vectorSpan ℝ S_pm := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro u ⟨a, haG, b, hbG, rfl⟩
          change a -ᵥ b ∈ vectorSpan ℝ S_pm
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (hG_sub_aff haG) (hG_sub_aff hbG)
        exact (Submodule.finrank_mono hG_vle).trans hS_finrank_le
      have hG_proper : G ≠ P := by
        intro hGP
        rw [hGP, hdim] at hG_finrank_le
        omega
      -- By `proper_face_subset_facet`, `G ⊆ {x ∈ P | m x = 0}` for some `m ∈ J`
      obtain ⟨m, hmJ, hGm⟩ := proper_face_subset_facet ⟨V, hPV⟩ hJrep hG_face hG_ne hG_proper
      -- Since `F_g ⊆ G ⊆ H_m`, Diamond Property forces `m = f₀ ∨ m = g`
      have hFg_sub_G : F_g ⊆ G := by
        rw [← hFminus_eq]
        exact Set.subset_union_left.trans subset_minimalFace
      have hm_eq : m = f₀ ∨ m = g := by
        by_contra hneither
        push Not at hneither
        exact ridge_not_subset_third_facet hPconv hne hJrep hJpos hJirr
          hf₀J hgJ hmJ hgf₀ hneither.1 hneither.2 hFg_ne hFg_P hFg_vspan_P
          (fun _ hx => hx.1.2) (fun _ hx => hx.2) (fun x hx => (hGm (hFg_sub_G hx)).2)
      -- Both `m = f₀` and `m = g` contradict `x₀ ∈ F₊ ⊆ G ⊆ H_m`!
      have hx₀_G : x₀ ∈ G := subset_minimalFace (Set.mem_union_right _ hx₀_plus)
      have hx₀_m0 : m x₀ = 0 := (hGm hx₀_G).2
      rcases hm_eq with rfl | rfl
      · linarith [hx₀_fg.1]
      · linarith [hx₀_fg.2]
    · -- **CASE 2:** `∀ g ∈ J_H, ∀ x ∈ E_max, g x = 0`, so `P` is a pyramid over `H`!
      push Not at hCase1
      have hEmax_g0 : ∀ x ∈ E_max, ∀ g ∈ J_H, g x = 0 := fun x hxE g hg =>
        le_antisymm (hCase1 g hg x hxE) (hJnonneg g (hJH_in_J g hg) x hxE.1)
      obtain ⟨v₀, hv₀E⟩ := hEmax_ne
      have hP_pyr : P = convexHull ℝ (insert v₀ H) :=
        claimB_pyramid_of_common_vertex hPconv hHP hH_poly hH_dim_ge1 hH_vspan hH_aff hJH_rep
          (hJnonneg f₀ hf₀J) (fun g hg => hJnonneg g (hJH_in_J g hg))
          hzH hzH.2 hzpos_JH hv₀E.1 (hv₀E.2.symm ▸ hM₀_pos) (hEmax_g0 v₀ hv₀E)
      have hv₀_notMem_H : v₀ ∉ affineSpan ℝ H := by
        intro hmem
        have h0 : f₀ v₀ = 0 := ((Set.ext_iff.mp hH_aff v₀).mp hmem).2
        linarith [hv₀E.2]
      have hH_not_simp : ¬ IsGeometricSimplex H := fun hHsimp =>
        hns (hP_pyr ▸ isGeometricSimplex_pyramid hHsimp hv₀_notMem_H)
      -- By induction hypothesis on `H` (`dim H = d - 1 < d`), get `X_H` on `H`
      obtain ⟨X_H, hXH_bounds, hXH_m_ne, hXH_p_ne, hXH_notSub⟩ :=
        ih (d - 1) (by omega) H hH_dim hH_poly hHne hH_not_simp
      -- Extend `X_H` uniquely on `P` with `X v₀ = 0`: `X x := X_H x - (X_H v₀ / M₀) * f₀ x`
      let c : ℝ := X_H v₀ / M₀
      let X : E →ᵃ[ℝ] ℝ :=
        { toFun := fun x => X_H x - c * f₀ x
          linear := X_H.linear - c • f₀.linear
          map_vadd' := fun p v => by
            simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [add_comm v p, affineMap_apply_add X_H p v, affineMap_apply_add f₀ p v]
            ring }
      have hX_on_H : ∀ x ∈ H, X x = X_H x := fun x hxH => by
        change X_H x - c * f₀ x = X_H x
        rw [hxH.2, mul_zero, sub_zero]
      have hX_v₀ : X v₀ = 0 := by
        change X_H v₀ - (X_H v₀ / M₀) * f₀ v₀ = 0
        rw [hv₀E.2, div_mul_cancel₀ _ hM₀_pos.ne', sub_self]
      have hX_bounds : ∀ x ∈ P, -1 ≤ X x ∧ X x ≤ 1 := by
        intro x hxP
        obtain ⟨t, ht0, ht1, y, hyH, rfl⟩ :=
          mem_convexHull_insert_iff_comb hH_face.1 hHne (hP_pyr ▸ hxP)
        rw [affineMap_apply_comb X (by ring) v₀ y, hX_v₀, mul_zero, zero_add, hX_on_H y hyH]
        obtain ⟨hlo, hhi⟩ := hXH_bounds y hyH
        constructor <;> nlinarith
      have hFminus_eq : {s ∈ P | X s = -1} = {s ∈ H | X_H s = -1} := by
        ext x
        constructor
        · rintro ⟨hxP, hXeq⟩
          obtain ⟨t, ht0, ht1, y, hyH, rfl⟩ :=
            mem_convexHull_insert_iff_comb hH_face.1 hHne (hP_pyr ▸ hxP)
          rw [affineMap_apply_comb X (by ring) v₀ y, hX_v₀, mul_zero, zero_add,
            hX_on_H y hyH] at hXeq
          obtain ⟨hlo, _⟩ := hXH_bounds y hyH
          have ht_eq1 : t = 1 := by nlinarith
          subst ht_eq1
          simp only [sub_self, zero_smul, one_smul, zero_add, one_mul] at hXeq ⊢
          exact ⟨hyH, hXeq⟩
        · rintro ⟨hxH, hXeq⟩
          exact ⟨hHP hxH, by rw [hX_on_H x hxH, hXeq]⟩
      have hFplus_eq : {s ∈ P | X s = 1} = {s ∈ H | X_H s = 1} := by
        ext x
        constructor
        · rintro ⟨hxP, hXeq⟩
          obtain ⟨t, ht0, ht1, y, hyH, rfl⟩ :=
            mem_convexHull_insert_iff_comb hH_face.1 hHne (hP_pyr ▸ hxP)
          rw [affineMap_apply_comb X (by ring) v₀ y, hX_v₀, mul_zero, zero_add,
            hX_on_H y hyH] at hXeq
          obtain ⟨_, hhi⟩ := hXH_bounds y hyH
          have ht_eq1 : t = 1 := by nlinarith
          subst ht_eq1
          simp only [sub_self, zero_smul, one_smul, zero_add, one_mul] at hXeq ⊢
          exact ⟨hyH, hXeq⟩
        · rintro ⟨hxH, hXeq⟩
          exact ⟨hHP hxH, by rw [hX_on_H x hxH, hXeq]⟩
      refine ⟨X, hX_bounds, hFminus_eq.symm ▸ hXH_m_ne, hFplus_eq.symm ▸ hXH_p_ne, ?_⟩
      rw [hFminus_eq, hFplus_eq]
      have hSH : {s ∈ H | X_H s = -1} ∪ {s ∈ H | X_H s = 1} ⊆ H :=
        Set.union_subset (fun _ h => h.1) (fun _ h => h.1)
      rw [minimalFace_eq_of_face hH_face hSH]
      exact hXH_notSub

end GeometricLemma1

/-! ## Section 3: Packaged Antipodal Non-Face Lemma (Theorem Interface for T3) -/

section PackagedLemma1

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Complete geometric witness produced by the Antipodal Non-Face Lemma (`antipodal_nonface_lemma`)
for a non-simplex polytope `P`, packaged for direct consumption by both the domain (`Σ_P`) and
target (`Ξ_M`) constructions of Theorem 1. -/
structure AntipodalNonFaceData (P : Set E) where
  /-- Affine functional mapping `P` into `[-1, 1]` with nonempty antipodal faces `F₋`, `F₊`. -/
  X : E →ᵃ[ℝ] ℝ
  X_mem_Icc : ∀ s ∈ P, -1 ≤ X s ∧ X s ≤ 1
  /-- Point in `P` attaining `X xNeg = -1` (i.e. `xNeg ∈ F₋ = {s ∈ P | X s = -1}`). -/
  xNeg : E
  xNeg_mem : xNeg ∈ P
  X_xNeg : X xNeg = -1
  /-- Point in `P` attaining `X xPos = 1` (i.e. `xPos ∈ F₊ = {s ∈ P | X s = 1}`). -/
  xPos : E
  xPos_mem : xPos ∈ P
  X_xPos : X xPos = 1
  /-- Transverse point `t₁ ∈ P \ aff(F₋ ∪ F₊)` and balancing point `t₂ ∈ P`. -/
  t₁ : E
  t₁_mem : t₁ ∈ P
  t₂ : E
  t₂_mem : t₂ ∈ P
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  conv_eq : δ • t₁ + (1 - δ) • t₂ = (1 / 2 : ℝ) • xNeg + (1 / 2 : ℝ) • xPos
  t₁_notMem_aff : t₁ ∉ affineSpan ℝ ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1})
  /-- Affine functional vanishing on `aff(F₋ ∪ F₊)` with `Y t₁ = 1`. -/
  Y : E →ᵃ[ℝ] ℝ
  Y_eq_zero_aff : ∀ s ∈ affineSpan ℝ ({s ∈ P | X s = -1} ∪ {s ∈ P | X s = 1}), Y s = 0
  Y_t₁ : Y t₁ = 1
  /-- Finite family of facet-defining affine functionals of the minimal face `G`. -/
  r : ℕ
  h : Fin r → (E →ᵃ[ℝ] ℝ)
  h_mid_pos : ∀ j, 0 < h j ((1 / 2 : ℝ) • xNeg + (1 / 2 : ℝ) • xPos)
  h_xNeg_nonneg : ∀ j, 0 ≤ h j xNeg
  h_xPos_nonneg : ∀ j, 0 ≤ h j xPos
  exists_h_ne : ∃ j, h j t₁ ≠ h j ((1 / 2 : ℝ) • xNeg + (1 / 2 : ℝ) • xPos)
  mem_of_h_nonneg : ∀ q ∈ affineSpan ℝ ({xNeg, xPos, t₁} : Set E), (∀ j, 0 ≤ h j q) → q ∈ P

namespace AntipodalNonFaceData

variable {P : Set E} (d : AntipodalNonFaceData P)

lemma Y_eq_zero : ∀ s ∈ ({s ∈ P | d.X s = -1} ∪ {s ∈ P | d.X s = 1}), d.Y s = 0 :=
  fun s hs => d.Y_eq_zero_aff s (subset_affineSpan ℝ _ hs)

lemma FNeg_nonempty : ({s ∈ P | d.X s = -1}).Nonempty := ⟨d.xNeg, d.xNeg_mem, d.X_xNeg⟩

lemma FPos_nonempty : ({s ∈ P | d.X s = 1}).Nonempty := ⟨d.xPos, d.xPos_mem, d.X_xPos⟩

lemma exists_h_add_v_ne :
    let m := (1 / 2 : ℝ) • d.xNeg + (1 / 2 : ℝ) • d.xPos
    let v := d.t₁ - m
    ∃ j, d.h j (m + v) ≠ d.h j m := by
  simpa [add_sub_cancel] using d.exists_h_ne

lemma exists_h_linear_v_ne :
    let m := (1 / 2 : ℝ) • d.xNeg + (1 / 2 : ℝ) • d.xPos
    let v := d.t₁ - m
    ∃ j, (d.h j).linear v ≠ 0 := by
  obtain ⟨j, hj⟩ := d.exists_h_ne
  refine ⟨j, ?_⟩
  rw [← affineMap_apply_sub (d.h j) d.t₁ ((1 / 2 : ℝ) • d.xNeg + (1 / 2 : ℝ) • d.xPos)]
  exact sub_ne_zero.mpr hj

end AntipodalNonFaceData

variable [FiniteDimensional ℝ E]

/-- Helper: given `x₀ ∈ S` and `t₁ ∉ affineSpan ℝ S`, there exists an affine functional
`Y : E →ᵃ[ℝ] ℝ` vanishing on `affineSpan ℝ S` with `Y t₁ = 1`. -/
lemma exists_affine_zero_on_affineSpan_eq_one {S : Set E} {x₀ t₁ : E}
    (hx₀ : x₀ ∈ S) (ht₁ : t₁ ∉ affineSpan ℝ S) :
    ∃ Y : E →ᵃ[ℝ] ℝ, (∀ s ∈ affineSpan ℝ S, Y s = 0) ∧ Y t₁ = 1 := by
  let W : Submodule ℝ E := vectorSpan ℝ S
  have hnotW : t₁ - x₀ ∉ W := by
    intro hmem
    have hdir : t₁ - x₀ ∈ (affineSpan ℝ S).direction := by rwa [direction_affineSpan]
    have h1 := AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ S hx₀)
    rw [vadd_eq_add, sub_add_cancel] at h1
    exact ht₁ h1
  have hqne : W.mkQ (t₁ - x₀) ≠ 0 := by
    intro h0
    exact hnotW ((Submodule.ker_mkQ W) ▸ LinearMap.mem_ker.mpr h0)
  obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero hqne
  let φ : Module.Dual ℝ E := (ψ (W.mkQ (t₁ - x₀)))⁻¹ • (ψ.comp W.mkQ)
  have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by
    simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [(Submodule.mkQ_apply W w), (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero, mul_zero]
  have hφt : φ (t₁ - x₀) = 1 := by
    simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hψ
  let Y : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x => φ x - φ x₀
      linear := φ
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add]; ring }
  refine ⟨Y, fun s hs => ?_, ?_⟩
  · change φ s - φ x₀ = 0
    rw [← map_sub]
    have hdir : s - x₀ ∈ W := by
      dsimp only [W]
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hs (subset_affineSpan ℝ S hx₀)
    exact hφW (s - x₀) hdir
  · change φ t₁ - φ x₀ = 1
    rw [← map_sub]
    exact hφt

/-- **Antipodal Non-Face Lemma (Lemma 1, full packaged form):**
For every finite-dimensional real vector space `E` and nonempty V-polytope `P : Set E` that is
NOT a geometric simplex, there exists an `AntipodalNonFaceData P` supplying `X`, `xNeg`, `xPos`,
`t₁`, `t₂`, `δ ∈ (0, 1)`, separating affine functional `Y`, and facet functionals `h : Fin r → _`
of the minimal face `G`.

Writeup: Lemma 1 (§3) packaged with the data of §4 Steps 1–2. -/
theorem antipodal_nonface_lemma {P : Set E} (hP : IsVPolytope P) (hne : P.Nonempty)
    (hns : ¬ IsGeometricSimplex P) : Nonempty (AntipodalNonFaceData P) := by
  classical
  have hPconv : Convex ℝ P := by
    obtain ⟨V, rfl⟩ := hP; exact convex_convexHull ℝ _
  obtain ⟨X, hX_bounds, hFm_ne, hFp_ne, hG_notSub⟩ :=
    antipodal_nonface_geometric hP hne hns
  let FNeg : Set E := {s ∈ P | X s = -1}
  let FPos : Set E := {s ∈ P | X s = 1}
  let G : Set E := minimalFace P (FNeg ∪ FPos)
  -- `FNeg` and `FPos` are faces of `P`
  have hFm_face : IsPolytopeFace P FNeg := by
    let fNeg : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x => X x + 1
        linear := X.linear
        map_vadd' := fun p v => by
          simp only [vadd_eq_add]; rw [add_comm v p, affineMap_apply_add]; ring }
    have heq : FNeg = {x ∈ P | fNeg x = 0} := by
      ext x; simp only [FNeg, fNeg, AffineMap.coe_mk, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
    rw [heq]
    exact isPolytopeFace_exposed_zero hPconv fNeg (fun x hx => by
      change 0 ≤ X x + 1; linarith [(hX_bounds x hx).1])
  have hFp_face : IsPolytopeFace P FPos := by
    let fPos : E →ᵃ[ℝ] ℝ :=
      { toFun := fun x => 1 - X x
        linear := -X.linear
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, LinearMap.neg_apply]; rw [add_comm v p, affineMap_apply_add]; ring }
    have heq : FPos = {x ∈ P | fPos x = 0} := by
      ext x; simp only [FPos, fPos, AffineMap.coe_mk, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
    rw [heq]
    exact isPolytopeFace_exposed_zero hPconv fPos (fun x hx => by
      change 0 ≤ 1 - X x; linarith [(hX_bounds x hx).2])
  -- Pick barycenters `xNeg ∈ FNeg` and `xPos ∈ FPos`
  obtain ⟨xNeg, hxNeg_Fm, hxNeg_min⟩ := exists_face_barycenter hP hFm_face hFm_ne
  obtain ⟨xPos, hxPos_Fp, hxPos_min⟩ := exists_face_barycenter hP hFp_face hFp_ne
  have hG_face : IsPolytopeFace P G :=
    isPolytopeFace_minimalFace hPconv (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
  have hG_poly : IsVPolytope G := isVPolytope_of_face hP hG_face
  have hxNeg_G : xNeg ∈ G := subset_minimalFace (Set.mem_union_left _ hxNeg_Fm)
  have hxPos_G : xPos ∈ G := subset_minimalFace (Set.mem_union_right _ hxPos_Fp)
  let m : E := (1 / 2 : ℝ) • xNeg + (1 / 2 : ℝ) • xPos
  have hm_G : m ∈ G := hG_face.1 hxNeg_G hxPos_G (by norm_num) (by norm_num) (by norm_num)
  -- Key property of `m`: any face `F` of `P` containing `m` contains all of `G`
  have hm_min : ∀ F : Set E, IsPolytopeFace P F → m ∈ F → G ⊆ F := by
    intro F hF hmF
    have hseg : m ∈ openSegment ℝ xNeg xPos :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hxNeg_F : xNeg ∈ F := hF.2.left_mem_of_mem_openSegment hxNeg_Fm.1 hxPos_Fp.1 hmF hseg
    have hxPos_F : xPos ∈ F := hF.2.right_mem_of_mem_openSegment hxNeg_Fm.1 hxPos_Fp.1 hmF hseg
    exact minimalFace_subset hF
      (Set.union_subset (hxNeg_min F hF hxNeg_F) (hxPos_min F hF hxPos_F))
  -- Pick `t₁ ∈ G \ affineSpan ℝ (FNeg ∪ FPos)`
  have ht₁_ex : ∃ t₁ ∈ G, t₁ ∉ affineSpan ℝ (FNeg ∪ FPos) := by
    by_contra h
    push Not at h
    exact hG_notSub h
  obtain ⟨t₁, ht₁_G, ht₁_notAff⟩ := ht₁_ex
  have ht₁_P : t₁ ∈ P := hG_face.2.subset ht₁_G
  -- Separate `t₁` from `affineSpan ℝ (FNeg ∪ FPos)` with `Y`
  obtain ⟨Y, hY_zero, hY_t₁⟩ :=
    exists_affine_zero_on_affineSpan_eq_one (Set.mem_union_left FPos hxNeg_Fm) ht₁_notAff
  -- Irredundant H-representation of `G` inside `affineSpan ℝ G`
  obtain ⟨J_G, hJG_rep, hJG_pos, _⟩ := exists_irredundant_hrep hG_poly
  have hJG_nonneg : ∀ f ∈ J_G, ∀ q ∈ G, 0 ≤ f q := fun f hf q hq => (hJG_rep ▸ hq).2 f hf
  -- Every `f ∈ J_G` satisfies `0 < f m`
  have hJG_m_pos : ∀ f ∈ J_G, 0 < f m := by
    intro f hf
    have hnonneg : 0 ≤ f m := hJG_nonneg f hf m hm_G
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have hGf : IsPolytopeFace G {q ∈ G | f q = 0} :=
      isPolytopeFace_exposed_zero hG_face.1 f (hJG_nonneg f hf)
    have hPf : IsPolytopeFace P {q ∈ G | f q = 0} := isPolytopeFace_trans hG_face hGf
    have hsub : G ⊆ {q ∈ G | f q = 0} := hm_min _ hPf ⟨hm_G, heq.symm⟩
    obtain ⟨q₀, hq₀G, hq₀pos⟩ := hJG_pos f hf
    linarith [(hsub hq₀G).2]
  -- Index `J_G` by `Fin J_G.card`
  let r : ℕ := J_G.card
  let eJ : Fin r ≃ J_G := J_G.equivFin.symm
  let h : Fin r → (E →ᵃ[ℝ] ℝ) := fun j => (eJ j).1
  have hh_mem : ∀ j, h j ∈ J_G := fun j => (eJ j).2
  -- Show `∃ j, h j t₁ ≠ h j m` using `t₁ - m ≠ 0` and boundedness of `G`
  let v : E := t₁ - m
  have hv_ne : v ≠ 0 := by
    intro hv0
    have ht₁m : t₁ = m := sub_eq_zero.mp hv0
    have hm_aff : m ∈ affineSpan ℝ (FNeg ∪ FPos) := by
      have h1 : xNeg ∈ affineSpan ℝ (FNeg ∪ FPos) :=
        subset_affineSpan ℝ _ (Set.mem_union_left _ hxNeg_Fm)
      have h2 : xPos ∈ affineSpan ℝ (FNeg ∪ FPos) :=
        subset_affineSpan ℝ _ (Set.mem_union_right _ hxPos_Fp)
      exact (affineSpan ℝ (FNeg ∪ FPos)).convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
    exact ht₁_notAff (ht₁m ▸ hm_aff)
  have hex_h_ne : ∃ j : Fin r, h j t₁ ≠ h j m := by
    by_contra hall
    push Not at hall
    apply isVPolytope_no_ray hG_poly hv_ne
    intro t _
    have hvG : v ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ ht₁_G hm_G
    have hmtA : m + t • v ∈ affineSpan ℝ G := by
      have hdir : t • v ∈ (affineSpan ℝ G).direction := by
        rw [direction_affineSpan]; exact (vectorSpan ℝ G).smul_mem t hvG
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ G hm_G)
    have hmem : m + t • v ∈ {q : E | q ∈ affineSpan ℝ G ∧ ∀ f ∈ J_G, 0 ≤ f q} := by
      refine ⟨hmtA, fun f hf => ?_⟩
      let j : Fin r := eJ.symm ⟨f, hf⟩
      have hfj : h j = f := by simp [h, j]
      have hlin0 : f.linear v = 0 := by
        rw [← affineMap_apply_sub f t₁ m, ← hfj, hall j, sub_self]
      rw [affineMap_apply_add, map_smul, smul_eq_mul, hlin0, mul_zero, add_zero]
      exact (hJG_m_pos f hf).le
    exact hJG_rep.symm ▸ hmem
  -- Extend past `m` in direction `-v` to find `t₂ = m - ε • v ∈ G` and `δ = ε / (1 + ε) ∈ (0, 1)`
  have hJG_ne : J_G.Nonempty := by
    obtain ⟨j, _⟩ := hex_h_ne
    exact ⟨h j, hh_mem j⟩
  obtain ⟨f_min, hf_min, hmin_m⟩ := J_G.exists_min_image (fun f => f m) hJG_ne
  let M : ℝ := 1 + ∑ f ∈ J_G, |f.linear v|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ f ∈ J_G, |f.linear v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let ε : ℝ := f_min m / M
  have hεpos : 0 < ε := div_pos (hJG_m_pos f_min hf_min) hMpos
  let t₂ : E := m - ε • v
  have ht₂_G : t₂ ∈ G := by
    have hvG : v ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ ht₁_G hm_G
    have ht₂A : t₂ ∈ affineSpan ℝ G := by
      have hdir : (-ε) • v ∈ (affineSpan ℝ G).direction := by
        rw [direction_affineSpan]; exact (vectorSpan ℝ G).smul_mem (-ε) hvG
      have h1 := AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ G hm_G)
      have heq : (-ε) • v +ᵥ m = t₂ := by simp [t₂, vadd_eq_add, sub_eq_add_neg, add_comm]
      rwa [heq] at h1
    have hmem : t₂ ∈ {q : E | q ∈ affineSpan ℝ G ∧ ∀ f ∈ J_G, 0 ≤ f q} := by
      refine ⟨ht₂A, fun f hf => ?_⟩
      have ht₂_eq : t₂ = m + (-ε) • v := by simp [t₂, sub_eq_add_neg]
      rw [ht₂_eq, affineMap_apply_add, map_smul, smul_eq_mul]
      have hle : |f.linear v| ≤ M := by
        have := Finset.single_le_sum (f := fun k : E →ᵃ[ℝ] ℝ => |k.linear v|)
          (fun _ _ => abs_nonneg _) hf
        linarith
      have h1 : ε * |f.linear v| ≤ f_min m := by
        calc ε * |f.linear v|
            ≤ ε * M := mul_le_mul_of_nonneg_left hle hεpos.le
          _ = f_min m := div_mul_cancel₀ _ hMpos.ne'
      have h2 : -(ε * |f.linear v|) ≤ -ε * f.linear v := by
        have := le_abs_self (f.linear v)
        nlinarith
      have h3 : f_min m ≤ f m := hmin_m f hf
      linarith
    exact hJG_rep.symm ▸ hmem
  let δ : ℝ := ε / (1 + ε)
  have hδ_pos : 0 < δ := div_pos hεpos (by linarith)
  have hδ_lt1 : δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hconv : δ • t₁ + (1 - δ) • t₂ = m := by
    have ht₁_eq : t₁ = m + v := by simp [v]
    rw [ht₁_eq]
    simp only [t₂, smul_add, smul_sub, smul_smul]
    have h1 : δ + (1 - δ) = 1 := by ring
    have h2 : δ - (1 - δ) * ε = 0 := by
      dsimp [δ]; field_simp [(show (1 : ℝ) + ε ≠ 0 by linarith)]; ring
    have h3 : (δ • m + δ • v) + ((1 - δ) • m - ((1 - δ) * ε) • v) =
        (δ • m + (1 - δ) • m) + (δ • v - ((1 - δ) * ε) • v) := by abel
    rw [h3, ← add_smul, ← sub_smul, h1, h2, one_smul, zero_smul, add_zero]
  -- Membership criterion for `q ∈ affineSpan ℝ {xNeg, xPos, t₁}`
  have hmem_of_h : ∀ q ∈ affineSpan ℝ ({xNeg, xPos, t₁} : Set E), (∀ j, 0 ≤ h j q) → q ∈ P := by
    intro q hq_aff hq_nonneg
    have hsub_G : ({xNeg, xPos, t₁} : Set E) ⊆ G := by
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp'
      · exact hxNeg_G
      · rcases Set.mem_insert_iff.mp hp' with rfl | hp''
        · exact hxPos_G
        · rw [Set.mem_singleton_iff.mp hp'']; exact ht₁_G
    have hq_affG : q ∈ affineSpan ℝ G := affineSpan_mono ℝ hsub_G hq_aff
    have hq_G : q ∈ G := by
      have hmem : q ∈ {x : E | x ∈ affineSpan ℝ G ∧ ∀ f ∈ J_G, 0 ≤ f x} := by
        refine ⟨hq_affG, fun f hf => ?_⟩
        let j : Fin r := eJ.symm ⟨f, hf⟩
        have hfj : h j = f := by simp [h, j]
        simpa [hfj] using hq_nonneg j
      exact hJG_rep.symm ▸ hmem
    exact hG_face.2.subset hq_G
  exact ⟨{
    X := X
    X_mem_Icc := hX_bounds
    xNeg := xNeg
    xNeg_mem := hxNeg_Fm.1
    X_xNeg := hxNeg_Fm.2
    xPos := xPos
    xPos_mem := hxPos_Fp.1
    X_xPos := hxPos_Fp.2
    t₁ := t₁
    t₁_mem := ht₁_P
    t₂ := t₂
    t₂_mem := hG_face.2.subset ht₂_G
    δ := δ
    δ_pos := hδ_pos
    δ_lt_one := hδ_lt1
    conv_eq := hconv
    t₁_notMem_aff := ht₁_notAff
    Y := Y
    Y_eq_zero_aff := hY_zero
    Y_t₁ := hY_t₁
    r := r
    h := h
    h_mid_pos := fun j => hJG_m_pos (h j) (hh_mem j)
    h_xNeg_nonneg := fun j => hJG_nonneg (h j) (hh_mem j) xNeg hxNeg_G
    h_xPos_nonneg := fun j => hJG_nonneg (h j) (hh_mem j) xPos hxPos_G
    exists_h_ne := hex_h_ne
    mem_of_h_nonneg := hmem_of_h
  }⟩

end PackagedLemma1

/-! ## Section 4: T2 Controls (Triangle, Square, Asymmetric Thin Trapezoid) -/

section Controls

/-- Helper: every extreme point of `convexHull ℝ (Set.range v)` for a finite family `v` belongs to
`Set.range v`. -/
lemma extremePoints_subset_range_of_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ Set.range v := by
  classical
  intro x hx
  have hx_face : IsPolytopeFace (convexHull ℝ (Set.range v)) {x} :=
    ⟨convex_singleton x, isExtreme_singleton.mpr hx⟩
  let V : Finset E := Finset.univ.image v
  have hV_eq : (V : Set E) = Set.range v := by simp [V]
  rw [← hV_eq] at hx_face
  obtain ⟨VF, hVFsub, hVFmem, hFeq⟩ := face_eq_convexHull_subset hx_face
  have hVFne : VF.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hFeq
    exact Set.singleton_ne_empty x hFeq
  obtain ⟨y, hyVF⟩ := hVFne
  have hyx : y = x := Set.mem_singleton_iff.mp (hVFmem y hyVF)
  rw [← hyx]
  exact hV_eq ▸ Finset.mem_coe.mpr (hVFsub hyVF)

/-- Helper: any point `x₀ ∈ P` that uniquely maximizes a linear functional `ℓ` on `P` is an
extreme point of `P`. -/
lemma mem_extremePoints_of_unique_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {x₀ : E} (hx₀ : x₀ ∈ P) (ℓ : Module.Dual ℝ E)
    (hmax : ∀ x ∈ P, x ≠ x₀ → ℓ x < ℓ x₀) :
    x₀ ∈ P.extremePoints ℝ := by
  refine ⟨hx₀, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  by_contra hne
  have hlt : ℓ x₁ < ℓ x₀ := hmax x₁ hx₁ hne
  have hle : ℓ x₂ ≤ ℓ x₀ := by
    by_cases h2 : x₂ = x₀
    · rw [h2]
    · exact (hmax x₂ hx₂ h2).le
  have heval : a * ℓ x₁ + b * ℓ x₂ = ℓ x₀ := by
    have := congrArg ℓ hcomb
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h1 : a * ℓ x₁ < a * ℓ x₀ := mul_lt_mul_of_pos_left hlt ha
  have h2 : b * ℓ x₂ ≤ b * ℓ x₀ := mul_le_mul_of_nonneg_left hle hb.le
  have h3 : a * ℓ x₀ + b * ℓ x₀ = ℓ x₀ := by rw [← add_mul, hab, one_mul]
  linarith

/-- Helper: a subset `K ⊆ ℝ × ℝ` with 4 distinct extreme points is NOT a geometric simplex. -/
lemma not_isGeometricSimplex_of_four_extremePoints {K : Set (ℝ × ℝ)}
    {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp₁ : p₁ ∈ K.extremePoints ℝ) (hp₂ : p₂ ∈ K.extremePoints ℝ)
    (hp₃ : p₃ ∈ K.extremePoints ℝ) (hp₄ : p₄ ∈ K.extremePoints ℝ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    ¬ IsGeometricSimplex K := by
  classical
  rintro ⟨n, v, haff, rfl⟩
  -- Since `K ⊆ ℝ × ℝ` has `finrank ≤ 2`, we have `n ≤ 2`
  have hn_eq : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) = n :=
    haff.finrank_vectorSpan (Fintype.card_fin (n + 1))
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2 := by
    have h1 := Submodule.finrank_le (vectorSpan ℝ (Set.range v))
    have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    omega
  have hn_le : n ≤ 2 := by omega
  -- Yet `{p₁, p₂, p₃, p₄} ⊆ Set.range v` has cardinality `4 ≤ n + 1 ≤ 3`, contradiction!
  let S : Finset (ℝ × ℝ) := {p₁, p₂, p₃, p₄}
  have hS_card : S.card = 4 := by
    simp [S, h12, h13, h14, h23, h24, h34]
  have hS_sub : S ⊆ Finset.univ.image v := by
    intro p hp
    have hp_ext : p ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hp_ran : p ∈ Set.range v := extremePoints_subset_range_of_convexHull v hp_ext
    rcases hp_ran with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hle_card : S.card ≤ (Finset.univ.image v).card := Finset.card_le_card hS_sub
  have him_le : (Finset.univ.image v).card ≤ n + 1 :=
    (Finset.card_image_le).trans (by simp)
  omega

/-- Standard 2-simplex (triangle) `conv{(0,0), (1,0), (0,1)}` in `ℝ × ℝ`. -/
def stdTriangle : Set (ℝ × ℝ) :=
  convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set (ℝ × ℝ))

/-- **T2 Control 1 (Triangle):** The standard 2-simplex in `ℝ × ℝ` satisfies `IsGeometricSimplex`,
confirming that the non-simpliciality hypothesis of Lemma 1 is necessary. -/
theorem triangle_isGeometricSimplex : IsGeometricSimplex stdTriangle := by
  let v : Fin 3 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)]
  have hrange : Set.range v = {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
      Set.mem_insert_iff, Set.mem_singleton_iff, v]
    constructor
    · rintro (rfl | rfl | rfl | ⟨i, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Fin.elim0 i
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have haff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro g hsum hcomb
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum] at hcomb
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hsum hcomb
    have h1 : g 1 = 0 := by
      have := congrArg Prod.fst hcomb
      simp at this; linarith
    have h2 : g 2 = 0 := by
      have := congrArg Prod.snd hcomb
      simp at this; linarith
    have h0 : g 0 = 0 := by linarith
    intro i
    fin_cases i <;> assumption
  exact ⟨2, v, haff, by rw [stdTriangle, hrange]⟩

/-- The unit square `[-1, 1]²` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1}

lemma unitSquare_eq_convexHull :
    unitSquare =
      convexHull ℝ (({((-1 : ℝ), (-1 : ℝ)), (1, -1), (1, 1), (-1, 1)} : Finset (ℝ × ℝ)) :
        Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2⟩
    let a : ℝ := (1 - x) / 2
    let b : ℝ := (1 - y) / 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    -- Express `(x, y)` as convex combination of `(-1,-1), (1,-1), (1,1), (-1,1)`
    have hbot : (x, (-1 : ℝ)) ∈ convexHull ℝ
        (({((-1 : ℝ), (-1 : ℝ)), (1, -1), (1, 1), (-1, 1)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      have heq : a • ((-1 : ℝ), (-1 : ℝ)) + (1 - a) • ((1 : ℝ), (-1 : ℝ)) = (x, -1) := by
        ext <;> dsimp [a] <;> ring
      rw [← heq]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        ha0 (by linarith) (by ring)
    have htop : (x, (1 : ℝ)) ∈ convexHull ℝ
        (({((-1 : ℝ), (-1 : ℝ)), (1, -1), (1, 1), (-1, 1)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      have heq : a • ((-1 : ℝ), (1 : ℝ)) + (1 - a) • ((1 : ℝ), (1 : ℝ)) = (x, 1) := by
        ext <;> dsimp [a] <;> ring
      rw [← heq]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        ha0 (by linarith) (by ring)
    have heq : b • (x, (-1 : ℝ)) + (1 - b) • (x, (1 : ℝ)) = (x, y) := by
      ext <;> dsimp [b] <;> ring
    rw [← heq]
    exact convex_convexHull ℝ _ hbot htop hb0 (by linarith) (by ring)
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num [unitSquare]
    · rintro ⟨x₁, y₁⟩ ⟨h1, h2, h3, h4⟩ ⟨x₂, y₂⟩ ⟨k1, k2, k3, k4⟩ a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> nlinarith

/-- **T2 Control 2a (Square is a V-polytope):** `[-1, 1]²` in `ℝ × ℝ` is a V-polytope. -/
theorem square_isVPolytope : IsVPolytope unitSquare :=
  ⟨{((-1 : ℝ), (-1 : ℝ)), (1, -1), (1, 1), (-1, 1)}, unitSquare_eq_convexHull⟩

/-- **T2 Control 2b (Square is not a simplex):** `[-1, 1]²` in `ℝ × ℝ` is NOT a geometric simplex. -/
theorem square_not_isGeometricSimplex : ¬ IsGeometricSimplex unitSquare := by
  let ℓ1 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => -p.1 - p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ2 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => p.1 - p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ3 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => p.1 + p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ4 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => -p.1 + p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  have hp1 : ((-1 : ℝ), (-1 : ℝ)) ∈ unitSquare.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (by norm_num [unitSquare]) ℓ1 fun ⟨x, y⟩ ⟨h1, h2, h3, h4⟩ hne => by
      change -x - y < -(-1) - (-1)
      by_contra hge
      push Not at hge
      apply hne; ext <;> linarith
  have hp2 : ((1 : ℝ), (-1 : ℝ)) ∈ unitSquare.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (by norm_num [unitSquare]) ℓ2 fun ⟨x, y⟩ ⟨h1, h2, h3, h4⟩ hne => by
      change x - y < 1 - (-1)
      by_contra hge
      push Not at hge
      apply hne; ext <;> linarith
  have hp3 : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (by norm_num [unitSquare]) ℓ3 fun ⟨x, y⟩ ⟨h1, h2, h3, h4⟩ hne => by
      change x + y < 1 + 1
      by_contra hge
      push Not at hge
      apply hne; ext <;> linarith
  have hp4 : ((-1 : ℝ), (1 : ℝ)) ∈ unitSquare.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (by norm_num [unitSquare]) ℓ4 fun ⟨x, y⟩ ⟨h1, h2, h3, h4⟩ hne => by
      change -x + y < -(-1) + 1
      by_contra hge
      push Not at hge
      apply hne; ext <;> linarith
  exact not_isGeometricSimplex_of_four_extremePoints hp1 hp2 hp3 hp4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Deliberately asymmetric thin trapezoid `conv{(-1, 0), (1, 0), (1/100, 1), (-1/100, 1)}`
in `ℝ × ℝ`. -/
noncomputable def thinTrapezoid : Set (ℝ × ℝ) :=
  convexHull ℝ
    (({((-1 : ℝ), (0 : ℝ)), (1, 0), (1 / 100, 1), (-1 / 100, 1)} : Finset (ℝ × ℝ)) :
      Set (ℝ × ℝ))

/-- **T2 Control 3a (Thin trapezoid is a V-polytope):** `thinTrapezoid` is a V-polytope. -/
theorem trapezoid_isVPolytope : IsVPolytope thinTrapezoid :=
  ⟨{((-1 : ℝ), (0 : ℝ)), (1, 0), (1 / 100, 1), (-1 / 100, 1)}, rfl⟩

/-- Helper: if a linear functional `ℓ` strictly maximizes at `v₀ ∈ V` over all other elements of
a `Finset` `V`, then `v₀` uniquely maximizes `ℓ` on `convexHull ℝ (V : Set E)`. -/
lemma unique_max_on_convexHull_of_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Finset E} {v₀ : E} (hv₀ : v₀ ∈ V) (ℓ : Module.Dual ℝ E)
    (hstrict : ∀ v ∈ V, v ≠ v₀ → ℓ v < ℓ v₀) :
    ∀ x ∈ convexHull ℝ (V : Set E), x ≠ v₀ → ℓ x < ℓ v₀ := by
  classical
  intro x hx hne
  rw [mem_convexHull_finset_iff] at hx
  rcases hx with ⟨w, hw, hsum1, rfl⟩
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  -- There must be some `v ∈ V` with `v ≠ v₀` and `0 < w v`
  have hex : ∃ v ∈ V, v ≠ v₀ ∧ 0 < w v := by
    by_contra hall
    push Not at hall
    have hrest : ∀ v ∈ V, v ≠ v₀ → w v = 0 := fun v hv hvne =>
      le_antisymm (hall v hv hvne) (hw v hv)
    have hwv₀ : w v₀ = 1 := by
      have h1 : ∑ v ∈ V, w v = w v₀ := by
        rw [Finset.sum_eq_single v₀ (fun v hv hvne => hrest v hv hvne) (fun h => absurd hv₀ h)]
      linarith
    have hx_eq : ∑ v ∈ V, w v • v = v₀ := by
      rw [Finset.sum_eq_single v₀ (fun v hv hvne => by rw [hrest v hv hvne, zero_smul])
        (fun h => absurd hv₀ h), hwv₀, one_smul]
    exact hne hx_eq
  obtain ⟨v₁, hv₁V, hv₁ne, hw₁pos⟩ := hex
  have hle_all : ∀ v ∈ V, w v * ℓ v ≤ w v * ℓ v₀ := fun v hv => by
    by_cases hvv : v = v₀
    · rw [hvv]
    · exact mul_le_mul_of_nonneg_left (hstrict v hv hvv).le (hw v hv)
  have hlt : ∑ v ∈ V, w v * ℓ v < ∑ v ∈ V, w v * ℓ v₀ :=
    Finset.sum_lt_sum hle_all ⟨v₁, hv₁V, mul_lt_mul_of_pos_left (hstrict v₁ hv₁V hv₁ne) hw₁pos⟩
  rw [← Finset.sum_mul, hsum1, one_mul] at hlt
  exact hlt

/-- **T2 Control 3b (Thin trapezoid is not a simplex):** The asymmetric thin trapezoid
`conv{(-1,0), (1,0), (1/100, 1), (-1/100, 1)}` in `ℝ × ℝ` is NOT a geometric simplex. -/
theorem trapezoid_not_isGeometricSimplex : ¬ IsGeometricSimplex thinTrapezoid := by
  let V : Finset (ℝ × ℝ) := {((-1 : ℝ), (0 : ℝ)), (1, 0), (1 / 100, 1), (-1 / 100, 1)}
  let ℓ1 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => -p.1 - p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ2 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => p.1 - p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ3 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => p.1 + 2 * p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  let ℓ4 : Module.Dual ℝ (ℝ × ℝ) :=
    { toFun := fun p => -p.1 + 2 * p.2, map_add' := fun _ _ => by simp; ring,
      map_smul' := fun _ _ => by simp; ring }
  have hp1 : ((-1 : ℝ), (0 : ℝ)) ∈ thinTrapezoid.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (subset_convexHull ℝ _ (by simp)) ℓ1
      (unique_max_on_convexHull_of_finset (V := V) (by simp [V]) ℓ1 fun v hv hne => by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · norm_num [ℓ1]
        · norm_num [ℓ1]
        · norm_num [ℓ1])
  have hp2 : ((1 : ℝ), (0 : ℝ)) ∈ thinTrapezoid.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (subset_convexHull ℝ _ (by simp)) ℓ2
      (unique_max_on_convexHull_of_finset (V := V) (by simp [V]) ℓ2 fun v hv hne => by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · norm_num [ℓ2]
        · exact absurd rfl hne
        · norm_num [ℓ2]
        · norm_num [ℓ2])
  have hp3 : ((1 / 100 : ℝ), (1 : ℝ)) ∈ thinTrapezoid.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (subset_convexHull ℝ _ (by simp)) ℓ3
      (unique_max_on_convexHull_of_finset (V := V) (by simp [V]) ℓ3 fun v hv hne => by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · norm_num [ℓ3]
        · norm_num [ℓ3]
        · exact absurd rfl hne
        · norm_num [ℓ3])
  have hp4 : ((-1 / 100 : ℝ), (1 : ℝ)) ∈ thinTrapezoid.extremePoints ℝ :=
    mem_extremePoints_of_unique_max (subset_convexHull ℝ _ (by simp)) ℓ4
      (unique_max_on_convexHull_of_finset (V := V) (by simp [V]) ℓ4 fun v hv hne => by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · norm_num [ℓ4]
        · norm_num [ℓ4]
        · norm_num [ℓ4]
        · exact absurd rfl hne)
  exact not_isGeometricSimplex_of_four_extremePoints hp1 hp2 hp3 hp4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **T2 Control 2c (Explicit Square Antipodal Witness):** Confirms `antipodal_nonface_lemma`
applies directly to `unitSquare`. -/
theorem square_antipodal_nonface : Nonempty (AntipodalNonFaceData unitSquare) :=
  antipodal_nonface_lemma square_isVPolytope ⟨(0, 0), by norm_num [unitSquare]⟩
    square_not_isGeometricSimplex

/-- **T2 Control 2d (Explicit Square Witness from `DESIGN.md`):** On `unitSquare = [-1, 1]²`,
the affine functional `X(x, y) = (x + y) / 2` attains `-1` uniquely at `(-1, -1)` and `+1`
uniquely at `(1, 1)`, while `t₁ = (1, -1)` and `t₂ = (-1, 1)` satisfy
`(1/2) t₁ + (1/2) t₂ = (1/2)(-1,-1) + (1/2)(1,1)` with `t₁ ∉ aff({(-1,-1), (1,1)})`. -/
theorem square_explicit_witness :
    let X : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun p => (p.1 + p.2) / 2
        linear :=
          { toFun := fun p => (p.1 + p.2) / 2
            map_add' := fun _ _ => by simp; ring
            map_smul' := fun _ _ => by simp; ring }
        map_vadd' := fun _ _ => by simp [vadd_eq_add]; ring }
    (∀ s ∈ unitSquare, -1 ≤ X s ∧ X s ≤ 1) ∧
    ({s ∈ unitSquare | X s = -1} = {((-1 : ℝ), (-1 : ℝ))}) ∧
    ({s ∈ unitSquare | X s = 1} = {((1 : ℝ), (1 : ℝ))}) ∧
    ((1 / 2 : ℝ) • ((1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (1 : ℝ)) =
      (1 / 2 : ℝ) • ((-1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ))) ∧
    (((1 : ℝ), (-1 : ℝ)) ∉
      affineSpan ℝ ({((-1 : ℝ), (-1 : ℝ))} ∪ {((1 : ℝ), (1 : ℝ))})) := by
  intro X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    change -1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ 1
    constructor <;> linarith
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hX⟩
      change (x + y) / 2 = -1 at hX
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num [unitSquare], by norm_num [X]⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hX⟩
      change (x + y) / 2 = 1 at hX
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num [unitSquare], by norm_num [X]⟩
  · ext <;> norm_num
  · intro hmem
    let Y : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun p => p.1 - p.2
        linear :=
          { toFun := fun p => p.1 - p.2
            map_add' := fun _ _ => by simp; ring
            map_smul' := fun _ _ => by simp; ring }
        map_vadd' := fun _ _ => by simp [vadd_eq_add]; ring }
    have hzero : ∀ s ∈ ({((-1 : ℝ), (-1 : ℝ))} ∪ {((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), Y s = 0 := by
      rintro p (hp | hp)
      · rw [Set.mem_singleton_iff.mp hp]; norm_num [Y]
      · rw [Set.mem_singleton_iff.mp hp]; norm_num [Y]
    have hY := affineMap_eq_zero_on_affineSpan hzero ((1 : ℝ), (-1 : ℝ)) hmem
    norm_num [Y] at hY

/-- **T2 Control 3c (Explicit Thin Trapezoid Antipodal Witness):** Confirms
`antipodal_nonface_lemma` applies directly to `thinTrapezoid`. -/
theorem trapezoid_antipodal_nonface : Nonempty (AntipodalNonFaceData thinTrapezoid) :=
  antipodal_nonface_lemma trapezoid_isVPolytope
    ⟨(-1, 0), subset_convexHull ℝ _ (by simp)⟩ trapezoid_not_isGeometricSimplex

/-- **T2 Control 3d (Explicit Thin Trapezoid Diagonal Witness from `DESIGN.md`):** On
`thinTrapezoid = conv{(-1,0), (1,0), (1/100,1), (-1/100,1)}`, the diagonal
`(-1, 0)–(1/100, 1)` has minimal containing face equal to all of `thinTrapezoid`, which is not
contained in `aff({(-1, 0), (1/100, 1)})`. -/
theorem trapezoid_explicit_diagonal_witness :
    minimalFace thinTrapezoid {((-1 : ℝ), (0 : ℝ)), ((1 / 100 : ℝ), (1 : ℝ))} = thinTrapezoid ∧
    ¬ (thinTrapezoid ⊆ affineSpan ℝ ({((-1 : ℝ), (0 : ℝ)), ((1 / 100 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))) := by
  have hv1 : ((-1 : ℝ), (0 : ℝ)) ∈ thinTrapezoid := subset_convexHull ℝ _ (by simp)
  have hv2 : ((1 : ℝ), (0 : ℝ)) ∈ thinTrapezoid := subset_convexHull ℝ _ (by simp)
  have hv3 : ((1 / 100 : ℝ), (1 : ℝ)) ∈ thinTrapezoid := subset_convexHull ℝ _ (by simp)
  have hv4 : ((-1 / 100 : ℝ), (1 : ℝ)) ∈ thinTrapezoid := subset_convexHull ℝ _ (by simp)
  constructor
  · apply Set.Subset.antisymm
    · exact minimalFace_subset (isPolytopeFace_self (convex_convexHull ℝ _))
        (by rintro p (rfl | rfl) <;> assumption)
    · refine Set.subset_sInter fun F ⟨hF, hsub⟩ => ?_
      have h1F : ((-1 : ℝ), (0 : ℝ)) ∈ F := hsub (Set.mem_insert _ _)
      have h3F : ((1 / 100 : ℝ), (1 : ℝ)) ∈ F := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      -- Diagonal intersection `(0, 100/101)` lies in `F` and in `openSegment (1, 0) (-1/100, 1)`
      let mid : ℝ × ℝ := ((0 : ℝ), (100 / 101 : ℝ))
      have hmid_diag1 : (1 / 101 : ℝ) • ((-1 : ℝ), (0 : ℝ)) +
          (100 / 101 : ℝ) • ((1 / 100 : ℝ), (1 : ℝ)) = mid := by
        ext <;> norm_num [mid]
      have hmid_F : mid ∈ F := by
        rw [← hmid_diag1]
        exact hF.1 h1F h3F (by norm_num) (by norm_num) (by norm_num)
      have hmid_seg2 : mid ∈ openSegment ℝ ((1 : ℝ), (0 : ℝ)) ((-1 / 100 : ℝ), (1 : ℝ)) := by
        refine ⟨1 / 101, 100 / 101, by norm_num, by norm_num, by norm_num, ?_⟩
        ext <;> norm_num [mid]
      have h2F : ((1 : ℝ), (0 : ℝ)) ∈ F := hF.2.left_mem_of_mem_openSegment hv2 hv4 hmid_F hmid_seg2
      have h4F : ((-1 / 100 : ℝ), (1 : ℝ)) ∈ F :=
        hF.2.right_mem_of_mem_openSegment hv2 hv4 hmid_F hmid_seg2
      refine convexHull_min ?_ hF.1
      intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · intro hsub
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈
        affineSpan ℝ ({((-1 : ℝ), (0 : ℝ)), ((1 / 100 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) := hsub hv2
    let Y : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun p => p.1 - (101 / 100 : ℝ) * p.2 + 1
        linear :=
          { toFun := fun p => p.1 - (101 / 100 : ℝ) * p.2
            map_add' := fun _ _ => by simp; ring
            map_smul' := fun _ _ => by simp; ring }
        map_vadd' := fun _ _ => by simp [vadd_eq_add]; ring }
    have hzero : ∀ s ∈ ({((-1 : ℝ), (0 : ℝ)), ((1 / 100 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), Y s = 0 := by
      rintro p (rfl | hp)
      · norm_num [Y]
      · rw [Set.mem_singleton_iff.mp hp]; norm_num [Y]
    have hY := affineMap_eq_zero_on_affineSpan hzero ((1 : ℝ), (0 : ℝ)) hmem
    norm_num [Y] at hY

end Controls

end Contextuality
