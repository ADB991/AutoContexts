module

public import Contextuality.Math.RademacherHoeffding
public import Contextuality.Problem43.T2_SphereCOPE
public import Contextuality.Problem43.T4_QuantumAndControls
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# T3_FragmentNoncontextual: Small-Fragment Noncontextuality and Main Refutation Theorem

Formalises Target P43-T3 of OpenContexts Problem #43 (*Can robust contextuality always be certified
from a small fragment of a COPE matrix?*), assembling the geometric/probabilistic core (P43-T1),
the spherical COPE construction and global lower bound (P43-T2), and Clifford spinor quantum
realisability (P43-T4) into the complete negative resolution:

1. `sphericalCOPE_isQuantumRealisable`: full-rank spherical COPE matrices are quantum-realisable.
2. `fragment_mem_noncontextualClass_of_id_mem_convexHull`: any rank-`(d + 1)` fragment whose
   identity matrix lies in the convex hull of outer products `w uᵀ` (`w ∈ measPolytope`,
   `u ∈ polarSet (symmPrepBody s v)`) admits an exact noncontextual factorisation and has `dNC = 0`.
3. `sphericalCOPE_small_fragment_noncontextual`: every rank-`(d + 1)` fragment obeying
   `2 s √(log(4 d² kP) log(4 d² kM)) + s / d < 1` has `C_F ∈ NoncontextualClass` and `dNC = 0`.
4. `problem43_parametric_gap`: parametric family (`d ≥ 8`, `4 / d ≤ s ≤ 1 / 2`) of
   extremal-distinct, quantum-realisable COPE matrices of rank `d + 1` with entries in
   `[1 / 4, 3 / 4]` and `dNC ≥ s / 2 - 512 / (961 d) > s / 3` whose small full-rank fragments
   are strictly noncontextual.
5. `problem43_exponential_lower_bound`: specialising to `s = 4 / d` (`r = d + 1`, `δ = 1 / d`,
   so `r = δ⁻¹ + 1`) gives `dNC ≥ 1 / d` while every contextual rank-`(d + 1)` fragment has
   `max(kP, kM) ≥ (1 / (4 d²)) exp((d - 4 / d) / 8)` (`exp(Ω(δ⁻¹))` along `r = δ⁻¹ + 1`; this
   bound exceeds `d + 1` and becomes quantitatively non-vacuous for rank-`(d + 1)` fragments at
   `d ≥ 128`).
6. `main_theorem_problem43_poly_bound` and `main_theorem_problem43`: complete negative resolution
   of OpenContexts Problem #43 for every polynomial bound `B (r + δ⁻¹)^K` and every bivariate
   polynomial `q : MvPolynomial (Fin 2) ℝ`.
7. `control_rational_d4_via_small_fragment_theorem`: end-to-end strict-fragment control embedding
   the `d = 4, s = 1 / 20` rational 6-preparation, 6-measurement (`12 × 6`) COPE matrix inside a
   7-preparation, 7-measurement (`14 × 7`) spherical COPE matrix and deriving `dNC = 0` directly
   via `sphericalCOPE_small_fragment_noncontextual`.
-/

@[expose] public section

namespace Contextuality

open scoped BigOperators Matrix

/-! ## Section 1: Quantum Realisability of Spherical COPE Matrices -/

/-- Every full-rank spherical COPE matrix (`d ≥ 1`, `0 < s ≤ 1`, unit vectors `v`, `a` with `a`
linearly spanning `ℝ^d` and `v` affinely spanning `ℝ^d`) is finite-dimensionally quantum-realisable
via Jordan–Wigner Clifford spinors. -/
theorem sphericalCOPE_isQuantumRealisable {d nP nM : ℕ} (hd : 1 ≤ d) (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hspanA : Submodule.span ℝ (Set.range a) = ⊤)
    (haffV : ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0) :
    (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).IsQuantumRealisable :=
  clifford_quantum_realisable hd (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1)
    (fun _ => rfl) v hv a ha s hs0 hs1 (fun _ _ _ => rfl) haffV hspanA

/-! ## Section 2: From Matrix Convex-Hull Decomposition to Noncontextual Factorisation -/

/-- Step 3 of `problems/problem43/proof.md`: if `F` is a rank-`(d + 1)` fragment of a spherical COPE matrix
`C` (`0 < s ≤ 1`) and the `d × d` identity matrix lies in the convex hull of outer products `w uᵀ`
with `w ∈ measPolytope (a ∘ F.selM)` and `u ∈ polarSet (symmPrepBody s (v ∘ F.selP))`, then
`C_F ∈ NoncontextualClass` and `d_NC(C_F) = 0`. -/
theorem fragment_mem_noncontextualClass_of_id_mem_convexHull {d nP nM : ℕ}
    (hd : 0 < d) (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (F : (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).Fragment)
    (hrank : ((sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).fragment F).rank = d + 1)
    (hid : (1 : Matrix (Fin d) (Fin d) ℝ) ∈
      convexHull ℝ {A : Matrix (Fin d) (Fin d) ℝ |
        ∃ w ∈ measPolytope (fun x => a (F.selM x)),
        ∃ u ∈ polarSet (symmPrepBody s (fun j => v (F.selP j))),
          A = outerProd w u}) :
    let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
    (C.fragment F).entry ∈ (C.fragment F).NoncontextualClass ∧ (C.fragment F).dNC = 0 := by
  have _ := hd
  intro C
  let vF : Fin F.kP → (Fin d → ℝ) := fun j => v (F.selP j)
  let aF : Fin F.kM → (Fin d → ℝ) := fun x => a (F.selM x)
  obtain ⟨haffV, hspanA⟩ :=
    (sphericalCOPE_fragment_rank_iff hnP hnM v hv a ha s hs0 hs1 F).mp hrank
  -- Unpack `1 ∈ convexHull ℝ S` into a finite `Fin K` convex combination of outer products.
  obtain ⟨ι, hfin, p0, z0, hp0_nonneg, hp0_sum, hz0_mem, hz0_comb⟩ :=
    mem_convexHull_iff_exists_fintype.mp hid
  let : Fintype ι := hfin
  let K : ℕ := Fintype.card ι
  let eK : ι ≃ Fin K := Fintype.equivFin ι
  let p : Fin K → ℝ := fun l => p0 (eK.symm l)
  have hp_nonneg : ∀ l : Fin K, 0 ≤ p l := fun l => hp0_nonneg (eK.symm l)
  have hp_sum : ∑ l : Fin K, p l = 1 := by
    rw [Equiv.sum_comp eK.symm p0, hp0_sum]
  have hz_mem : ∀ l : Fin K,
      ∃ w ∈ measPolytope aF, ∃ u ∈ polarSet (symmPrepBody s vF),
        z0 (eK.symm l) = outerProd w u := fun l => hz0_mem (eK.symm l)
  choose w hw u hu hzu using hz_mem
  have hcomb : ∑ l : Fin K, p l • outerProd (w l) (u l) = 1 := by
    have h1 : ∑ l : Fin K, p l • outerProd (w l) (u l) =
        ∑ l : Fin K, p0 (eK.symm l) • z0 (eK.symm l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hzu l]
    rw [h1, Equiv.sum_comp eK.symm (fun i => p0 i • z0 i), hz0_comb]
  -- Symmetrise into `2 * K` ontic states indexed by `Fin K × Bool ≃ Fin (2 * K)`.
  let eΛ : Fin K × Bool ≃ Fin (2 * K) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, mul_comm])
  let sgnK : ∀ {x : Fin F.kM}, Fin ((C.fragment F).o x) → ℝ :=
    fun k => if k.val = 0 then 1 else -1
  let P' : Fin (2 * K) → Fin F.kP → ℝ := fun idx j =>
    let lb := eΛ.symm idx
    (p lb.1 / 2) * (1 + rademacherSign lb.2 * vecDot (u lb.1) (s • vF j))
  let R' : (C.fragment F).RowIdx → Fin (2 * K) → ℝ := fun ⟨x, k⟩ idx =>
    let lb := eΛ.symm idx
    (1 + sgnK k * vecDot (aF x) (rademacherSign lb.2 • w lb.1)) / 2
  have hmem : (C.fragment F).entry ∈ (C.fragment F).NoncontextualClass := by
    refine ⟨2 * K, R', P', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) Nonnegativity of `R'`
      rintro ⟨x, k⟩ idx
      dsimp only [R']
      have hw_le : |vecDot (aF x) (w (eΛ.symm idx).1)| ≤ 1 := hw (eΛ.symm idx).1 x
      have hprod_le : |sgnK k * vecDot (aF x) (rademacherSign (eΛ.symm idx).2 • w (eΛ.symm idx).1)| ≤ 1 := by
        rw [vecDot_smul_right, abs_mul, abs_mul]
        have hsgn : |sgnK k| = 1 := by dsimp only [sgnK]; split_ifs <;> norm_num
        have hrad : |rademacherSign (eΛ.symm idx).2| = 1 := by
          cases (eΛ.symm idx).2 <;> norm_num [rademacherSign]
        rw [hsgn, hrad, one_mul, one_mul]
        exact hw_le
      have hlo := (abs_le.mp hprod_le).1
      linarith
    · -- (2) Outcome normalisation of `R'`
      intro x idx
      change ∑ k : Fin 2, R' ⟨x, k⟩ idx = 1
      rw [Fin.sum_univ_two]
      simp only [R', sgnK, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      ring
    · -- (3) Nonnegativity of `P'`
      intro idx j
      dsimp only [P']
      have hsv_mem : s • vF j ∈ symmPrepBody s vF :=
        subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩)
      have hu_le : |vecDot (u (eΛ.symm idx).1) (s • vF j)| ≤ 1 := hu (eΛ.symm idx).1 _ hsv_mem
      have hrad : |rademacherSign (eΛ.symm idx).2| = 1 := by
        cases (eΛ.symm idx).2 <;> norm_num [rademacherSign]
      have hprod_le : |rademacherSign (eΛ.symm idx).2 * vecDot (u (eΛ.symm idx).1) (s • vF j)| ≤ 1 := by
        rw [abs_mul, hrad, one_mul]; exact hu_le
      have hlo := (abs_le.mp hprod_le).1
      exact mul_nonneg (div_nonneg (hp_nonneg _) (by norm_num)) (by linarith)
    · -- (4) Column normalisation of `P'`
      intro j
      rw [← Equiv.sum_comp eΛ]
      simp only [P', Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ l : Fin K,
          ∑ b : Bool, (p l / 2) * (1 + rademacherSign b * vecDot (u l) (s • vF j)) = p l := by
        intro l
        rw [Fintype.sum_bool]
        simp only [rademacherSign, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hinner]
      exact hp_sum
    · -- (5) Preparation operational equivalences: `ker C_F ⊆ ker P'`
      intro z hz idx
      let zF : Fin F.kP → ℝ := z
      have hz_sum : ∑ j : Fin F.kP, zF j = 0 := (C.fragment F).sum_eq_zero_of_ker z hz
      have hdot_zero : ∀ x : Fin F.kM, ∑ i : Fin d, aF x i * (∑ j : Fin F.kP, vF j i * zF j) = 0 := by
        intro x
        have h0 : ∑ j : Fin F.kP, (C.fragment F).entry ⟨x, (0 : Fin 2)⟩ j * zF j = 0 := hz ⟨x, (0 : Fin 2)⟩
        have hexp : ∑ j : Fin F.kP, (C.fragment F).entry ⟨x, (0 : Fin 2)⟩ j * zF j =
            (1 / 2) * (∑ j : Fin F.kP, zF j) +
            (s / 2) * ∑ i : Fin d, aF x i * (∑ j : Fin F.kP, vF j i * zF j) := by
          have hstep : ∀ j : Fin F.kP,
              (C.fragment F).entry ⟨x, (0 : Fin 2)⟩ j * zF j =
                (1 / 2) * zF j + (s / 2) * ∑ i : Fin d, aF x i * (vF j i * zF j) := by
            intro j
            change (if (0 : Fin 2).val = 0 then (1 + s * ∑ i, aF x i * vF j i) / 2
                    else (1 - s * ∑ i, aF x i * vF j i) / 2) * zF j = _
            simp only [Fin.val_zero, ↓reduceIte]
            have h1 : ∑ i : Fin d, aF x i * (vF j i * zF j) =
                (∑ i : Fin d, aF x i * vF j i) * zF j := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [h1]; ring
          simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hexp, hz_sum, mul_zero, zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by positivity)
      let y : Fin d → ℝ := fun i => ∑ j : Fin F.kP, vF j i * zF j
      let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun q => ∑ i : Fin d, q i * y i
          map_add' := fun q₁ q₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c q => by simp [mul_assoc, Finset.mul_sum] }
      have hker : Submodule.span ℝ (Set.range aF) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact hdot_zero x
      rw [hspanA, top_le_iff] at hker
      have hy_zero : ∀ i : Fin d, ∑ j : Fin F.kP, vF j i * zF j = 0 := by
        intro i
        have hfi : φ (Pi.single i (1 : ℝ)) = 0 := by
          have : Pi.single i (1 : ℝ) ∈ LinearMap.ker φ := by rw [hker]; trivial
          exact this
        simpa [φ, y, Pi.single_apply] using hfi
      change ∑ j : Fin F.kP, P' idx j * zF j = 0
      dsimp only [P']
      set lb := eΛ.symm idx
      have hexpP : ∑ j : Fin F.kP,
          ((p lb.1 / 2) * (1 + rademacherSign lb.2 * vecDot (u lb.1) (s • vF j))) * zF j =
          (p lb.1 / 2) * (∑ j : Fin F.kP, zF j) +
          ((p lb.1 / 2) * rademacherSign lb.2 * s) *
            ∑ i : Fin d, u lb.1 i * (∑ j : Fin F.kP, vF j i * zF j) := by
        have hstep : ∀ j : Fin F.kP,
            ((p lb.1 / 2) * (1 + rademacherSign lb.2 * vecDot (u lb.1) (s • vF j))) * zF j =
              (p lb.1 / 2) * zF j +
              ((p lb.1 / 2) * rademacherSign lb.2 * s) *
                ∑ i : Fin d, u lb.1 i * (vF j i * zF j) := by
          intro j
          rw [vecDot_smul_right]
          have h1 : ∑ i : Fin d, u lb.1 i * (vF j i * zF j) =
              vecDot (u lb.1) (vF j) * zF j := by
            rw [vecDot, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hexpP, hz_sum]
      simp [hy_zero]
    · -- (6) Measurement operational equivalences: `ker C_Fᵀ ⊆ ker (R')ᵀ`
      intro η hη idx
      let c₀ : ℝ := (1 / 2) * ∑ e : (C.fragment F).RowIdx, η e
      let b : Fin d → ℝ := fun i =>
        (s / 2) * ∑ e : (C.fragment F).RowIdx, η e * sgnK e.2 * aF e.1 i
      have haff : ∀ j : Fin F.kP, c₀ + ∑ i : Fin d, b i * vF j i = 0 := by
        intro j
        have h0 := hη j
        have hrew : ∑ e : (C.fragment F).RowIdx, η e * (C.fragment F).entry e j =
            c₀ + ∑ i : Fin d, b i * vF j i := by
          have hterm : ∀ e : (C.fragment F).RowIdx,
              η e * (C.fragment F).entry e j =
                (1 / 2) * η e +
                (s / 2) * ∑ i : Fin d, (η e * sgnK e.2 * aF e.1 i) * vF j i := by
            rintro ⟨x, k⟩
            have h1 : ∑ i : Fin d, (η ⟨x, k⟩ * sgnK k * aF x i) * vF j i =
                (η ⟨x, k⟩ * sgnK k) * ∑ i : Fin d, aF x i * vF j i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [h1]
            change η ⟨x, k⟩ * (if k.val = 0 then (1 + s * ∑ i, aF x i * vF j i) / 2
                               else (1 - s * ∑ i, aF x i * vF j i) / 2) = _
            dsimp only [sgnK]
            split_ifs <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [b]
          rw [← Finset.sum_mul, mul_assoc]
        rw [← hrew]
        exact h0
      obtain ⟨hc₀, hb⟩ := haffV c₀ b haff
      have hη_sum : ∑ e : (C.fragment F).RowIdx, η e = 0 := by
        dsimp only [c₀] at hc₀; linarith
      have hη_vec : ∀ i : Fin d,
          ∑ e : (C.fragment F).RowIdx, η e * sgnK e.2 * aF e.1 i = 0 := by
        intro i
        have hbi : b i = 0 := congr_fun hb i
        dsimp only [b] at hbi
        exact (mul_eq_zero.mp hbi).resolve_left (by positivity)
      set lb := eΛ.symm idx
      have hexpR : ∑ e : (C.fragment F).RowIdx, η e * R' e idx =
          (1 / 2) * (∑ e : (C.fragment F).RowIdx, η e) +
          (rademacherSign lb.2 / 2) *
            ∑ i : Fin d, (∑ e : (C.fragment F).RowIdx, η e * sgnK e.2 * aF e.1 i) * w lb.1 i := by
        have hstep : ∀ e : (C.fragment F).RowIdx,
            η e * R' e idx =
              (1 / 2) * η e +
              (rademacherSign lb.2 / 2) *
                ∑ i : Fin d, (η e * sgnK e.2 * aF e.1 i) * w lb.1 i := by
          rintro ⟨x, k⟩
          dsimp only [R']
          rw [vecDot_smul_right, vecDot]
          have h1 : ∑ i : Fin d, (η ⟨x, k⟩ * sgnK k * aF x i) * w lb.1 i =
              (η ⟨x, k⟩ * sgnK k) * ∑ i : Fin d, aF x i * w lb.1 i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      rw [hexpR, hη_sum]
      simp [hη_vec]
    · -- (7) Exact factorisation: `C_F = R' * P'`
      rintro ⟨x, k⟩ j
      symm
      rw [← Equiv.sum_comp eΛ]
      simp only [R', P', Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ l : Fin K,
          ∑ b : Bool,
            ((1 + sgnK k * vecDot (aF x) (rademacherSign b • w l)) / 2) *
            ((p l / 2) * (1 + rademacherSign b * vecDot (u l) (s • vF j))) =
            p l / 2 + (sgnK k * s / 2) * (p l * vecDot (aF x) (w l) * vecDot (u l) (vF j)) := by
        intro l
        rw [Fintype.sum_bool]
        simp only [vecDot_smul_right, rademacherSign, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_div, hp_sum, ← Finset.mul_sum]
      have hcross :
          ∑ l : Fin K, p l * vecDot (aF x) (w l) * vecDot (u l) (vF j) =
            ∑ i : Fin d, aF x i * vF j i := by
        have h1 : ∑ l : Fin K, p l * vecDot (aF x) (w l) * vecDot (u l) (vF j) =
            ∑ i : Fin d, ∑ r : Fin d,
              aF x i * (∑ l : Fin K, p l * (w l i * u l r)) * vF j r := by
          have hterm : ∀ l : Fin K,
              p l * vecDot (aF x) (w l) * vecDot (u l) (vF j) =
                ∑ i : Fin d, ∑ r : Fin d, aF x i * (p l * (w l i * u l r)) * vF j r := by
            intro l
            simp only [vecDot, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1]
        have hentry : ∀ i r : Fin d,
            ∑ l : Fin K, p l * (w l i * u l r) = (1 : Matrix (Fin d) (Fin d) ℝ) i r := by
          intro i r
          have hmat := congr_fun (congr_fun hcomb i) r
          simpa [Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul]
            using hmat
        simp_rw [hentry, Matrix.one_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          have hir : i ≠ r := Ne.symm hri
          simp [hir]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hcross]
      change 1 / 2 + sgnK k * s / 2 * ∑ i : Fin d, aF x i * vF j i =
        if k.val = 0 then (1 + s * ∑ i, aF x i * vF j i) / 2
        else (1 - s * ∑ i, aF x i * vF j i) / 2
      dsimp only [sgnK]
      split_ifs <;> ring
  exact ⟨hmem, (C.fragment F).dNC_eq_zero_of_mem hmem⟩

/-! ## Section 3: Small-Fragment Noncontextuality Theorem -/

/-- Small-fragment noncontextuality theorem (combining Lemmas 1, 3, and 4 of `problems/problem43/proof.md`):
for any spherical COPE matrix in dimension `d ≥ 2` with `0 < s ≤ 1`, every rank-`(d + 1)` fragment
`F` obeying `2 s √(log(4 d² kP) * log(4 d² kM)) + s / d < 1` lies in its own noncontextual class
and satisfies `d_NC(C_F) = 0`. -/
theorem sphericalCOPE_small_fragment_noncontextual {d nP nM : ℕ}
    (hd : 2 ≤ d) (hnP : 0 < nP) (hnM : 0 < nM)
    (v : Fin nP → (Fin d → ℝ)) (hv : ∀ j, ∑ i, (v j i) ^ 2 = 1)
    (a : Fin nM → (Fin d → ℝ)) (ha : ∀ x, ∑ i, (a x i) ^ 2 = 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (F : (sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).Fragment)
    (hrank : ((sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1).fragment F).rank = d + 1)
    (hsmall : 2 * s * Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
      Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ))) + s / (d : ℝ) < 1) :
    let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
    (C.fragment F).entry ∈ (C.fragment F).NoncontextualClass ∧ (C.fragment F).dNC = 0 := by
  intro C
  obtain ⟨hv_span, ha_span⟩ :=
    sphericalCOPE_fragment_prep_span hnP hnM v hv a ha s hs0 hs1 F hrank
  have hTr : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (∀ w ∈ measPolytope (fun x => a (F.selM x)),
        M.mulVec w ∈ symmPrepBody s (fun j => v (F.selP j))) →
      M.trace ≤ 1 := by
    intro M hM
    have hbound := rademacher_trace_bound hd F.hkP F.hkM hs0
      (fun j => v (F.selP j)) (fun j => hv (F.selP j))
      (fun x => a (F.selM x)) (fun x => ha (F.selM x)) M hM
    exact hbound.trans hsmall.le
  have hid := id_mem_convexHull_outer_of_trace_le (by omega : 0 < d) hs0
    (fun j => v (F.selP j)) hv_span (fun x => a (F.selM x)) ha_span hTr
  exact fragment_mem_noncontextualClass_of_id_mem_convexHull (by omega : 0 < d) hnP hnM
    v hv a ha s hs0 hs1 F hrank hid

/-! ## Section 4: Parametric Gap and Exponential Lower Bound -/

/-- Helper: vectors containing the standard coordinate basis `{e_i}` linearly span `ℝ^d`. -/
private lemma span_range_eq_top_of_has_basis {d n : ℕ} (u : Fin n → (Fin d → ℝ))
    (hbasis : ∀ i : Fin d, ∃ j, u j = Pi.single i 1) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨j, hj⟩ := hbasis i
  exact Submodule.subset_span ⟨j, hj⟩

/-- Helper: vectors containing `{± e_i}` in dimension `d > 0` affinely span `ℝ^d`. -/
private lemma affine_span_of_has_pm_basis {d n : ℕ} (hd : 0 < d) (v : Fin n → (Fin d → ℝ))
    (hv_pos : ∀ i : Fin d, ∃ j, v j = Pi.single i 1)
    (hv_neg : ∀ i : Fin d, ∃ j, v j = -Pi.single i 1) :
    ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0 := by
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

/-- **Theorem 1 of `problems/problem43/proof.md` (Parametric Fragment Gap):**
For every integer `d ≥ 8` and visibility `s ∈ [4 / d, 1 / 2]`, there exists a finite,
quantum-realisable, extremal-distinct, binary-outcome (`∀ x, C.o x = 2`) COPE matrix `C` of rank
`d + 1` with entries in `[1 / 4, 3 / 4]` and `d_NC(C) ≥ s / 2 - 512 / (961 d) > s / 3`, such that
every rank-`(d + 1)` fragment `F` satisfying `2 s √(log(4 d² kP) * log(4 d² kM)) + s / d < 1` is
strictly noncontextual (`d_NC(C_F) = 0`).

Note: for `s = 4 / d`, the fragment size condition becomes non-vacuous for rank-`(d + 1)`
fragments (`max(kP, kM) ≥ d + 1`) starting at `d ≥ 128` (where the exponential lower bound is
`≈ 135.06 > 129 = d + 1`). For smaller `d`, the general `sphericalCOPE_small_fragment_noncontextual`
theorem is still non-vacuous at smaller `s` (demonstrated end-to-end at `d = 4, s = 1 / 20` by
`control_rational_d4_via_small_fragment_theorem`). -/
theorem problem43_parametric_gap (d : ℕ) (hd : 8 ≤ d) (s : ℝ)
    (hs_lo : 4 / (d : ℝ) ≤ s) (hs_hi : s ≤ 1 / 2) :
    ∃ C : COPEMatrix,
      (∀ x, C.o x = 2) ∧
      C.rank = d + 1 ∧
      s / 2 - 512 / (961 * (d : ℝ)) ≤ C.dNC ∧
      s / 3 < C.dNC ∧
      C.IsQuantumRealisable ∧
      C.IsExtremalDistinct ∧
      (∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4) ∧
      ∀ F : C.Fragment,
        (C.fragment F).rank = d + 1 →
        2 * s * Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
          Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ))) + s / (d : ℝ) < 1 →
        (C.fragment F).entry ∈ (C.fragment F).NoncontextualClass ∧ (C.fragment F).dNC = 0 := by
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨nP, nM, hnP, hnM, v, a, hv, ha, hv_inj, ha_dist, hv_pos, hv_neg, ha_pos,
    hv_net, ha_net⟩ := exists_sphere_quarter_net_with_basis d hd_pos
  let C := sphericalCOPE hnP hnM v hv a ha s (le_of_lt hs0) hs1
  have hspanA : Submodule.span ℝ (Set.range a) = ⊤ := span_range_eq_top_of_has_basis a ha_pos
  have hspanV : Submodule.span ℝ (Set.range v) = ⊤ := span_range_eq_top_of_has_basis v hv_pos
  have haffV : ∀ c₀ : ℝ, ∀ b : Fin d → ℝ, (∀ j, c₀ + ∑ i, b i * v j i = 0) → c₀ = 0 ∧ b = 0 :=
    affine_span_of_has_pm_basis hd_pos v hv_pos hv_neg
  obtain ⟨hrank, hdNC_lo⟩ := sphericalCOPE_dNC_lower hd_pos hnP hnM v hv a ha s hs0 hs1
    hv_pos hv_neg ha_pos hv_net ha_net
  have hdNC_gt : s / 3 < C.dNC := by
    have hgap : s / 3 < s / 2 - 512 / (961 * (d : ℝ)) := by
      have h1 : 512 / (961 * (d : ℝ)) < (4 / (d : ℝ)) / 6 := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    exact lt_of_lt_of_le hgap hdNC_lo
  have hQ : C.IsQuantumRealisable :=
    sphericalCOPE_isQuantumRealisable (by omega : 1 ≤ d) hnP hnM v hv a ha s hs0 hs1 hspanA haffV
  have hext : C.IsExtremalDistinct :=
    sphericalCOPE_isExtremalDistinct hnP hnM v hv a ha s hs0 hs1 hv_inj ha_dist hspanA hspanV
  have hentry : ∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4 :=
    sphericalCOPE_entry_mem_Icc hnP hnM v hv a ha s (le_of_lt hs0) hs_hi
  refine ⟨C, fun _ => rfl, hrank, hdNC_lo, hdNC_gt, hQ, hext, hentry, fun F hFrank hsmall => ?_⟩
  exact sphericalCOPE_small_fragment_noncontextual (by omega : 2 ≤ d) hnP hnM
    v hv a ha s hs0 hs1 F hFrank hsmall

/-- **Corollary 1 of `problems/problem43/proof.md` (Exponential Fragment Size Lower Bound):**
For every integer `d ≥ 8`, specialising `problem43_parametric_gap` to `s = 4 / d` yields a finite,
quantum-realisable, extremal-distinct, binary-outcome (`∀ x, C.o x = 2`) COPE matrix `C` with
entries in `[1 / 4, 3 / 4]`, `rank C = d + 1`, and `d_NC(C) ≥ 1 / d` (so `δ = 1 / d` and
`r = δ⁻¹ + 1`), such that every rank-`(d + 1)` fragment `F` with `d_NC(C_F) > 0` satisfies
`max (F.kP) (F.kM) ≥ (1 / (4 d²)) * exp ((d - 4 / d) / 8)` (`exp(Ω(δ⁻¹))` along `r = δ⁻¹ + 1`;
quantitatively nontrivial beyond `d + 1` for `d ≥ 128`). -/
theorem problem43_exponential_lower_bound (d : ℕ) (hd : 8 ≤ d) :
    ∃ C : COPEMatrix,
      (∀ x, C.o x = 2) ∧
      C.rank = d + 1 ∧
      (1 : ℝ) / (d : ℝ) ≤ C.dNC ∧
      C.IsQuantumRealisable ∧
      C.IsExtremalDistinct ∧
      (∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4) ∧
      ∀ F : C.Fragment,
        (C.fragment F).rank = d + 1 →
        0 < (C.fragment F).dNC →
        (1 / (4 * (d : ℝ) ^ 2)) * Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) ≤
          max (F.kP : ℝ) (F.kM : ℝ) := by
  have hd_real : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hs_hi : 4 / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    linarith
  obtain ⟨C, hbin, hrank, _, hdNC_gt, hQ, hext, hentry, hfrag⟩ :=
    problem43_parametric_gap d hd (4 / (d : ℝ)) le_rfl hs_hi
  have hdNC_ge : (1 : ℝ) / (d : ℝ) ≤ C.dNC := by
    have h1 : (1 : ℝ) / (d : ℝ) < (4 / (d : ℝ)) / 3 := by
      rw [div_div, div_lt_div_iff₀ hd_pos (by positivity)]
      linarith
    exact (lt_trans h1 hdNC_gt).le
  refine ⟨C, hbin, hrank, hdNC_ge, hQ, hext, hentry, fun F hFrank hpos => ?_⟩
  by_contra hlt
  push Not at hlt
  set M : ℝ := max (F.kP : ℝ) (F.kM : ℝ)
  have hkP_pos : (0 : ℝ) < (F.kP : ℝ) := Nat.cast_pos.mpr F.hkP
  have hkM_pos : (0 : ℝ) < (F.kM : ℝ) := Nat.cast_pos.mpr F.hkM
  have hkP_ge1 : (1 : ℝ) ≤ (F.kP : ℝ) := by exact_mod_cast F.hkP
  have hkM_ge1 : (1 : ℝ) ≤ (F.kM : ℝ) := by exact_mod_cast F.hkM
  have hM_ge1 : (1 : ℝ) ≤ M := le_trans hkP_ge1 (le_max_left _ _)
  have h4d2_pos : (0 : ℝ) < 4 * (d : ℝ) ^ 2 := by positivity
  have hargM_lt : 4 * (d : ℝ) ^ 2 * M < Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) := by
    have hmul := mul_lt_mul_of_pos_left hlt h4d2_pos
    have hsimp : 4 * (d : ℝ) ^ 2 * ((1 / (4 * (d : ℝ) ^ 2)) *
        Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8)) = Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) := by
      field_simp [h4d2_pos.ne']
    linarith
  have hlogM_lt : Real.log (4 * (d : ℝ) ^ 2 * M) < ((d : ℝ) - 4 / (d : ℝ)) / 8 := by
    have hpos_arg : 0 < 4 * (d : ℝ) ^ 2 * M := by positivity
    rw [← Real.log_exp (((d : ℝ) - 4 / (d : ℝ)) / 8)]
    exact Real.log_lt_log hpos_arg hargM_lt
  have hlogP_nonneg : 0 ≤ Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hlogM_nonneg : 0 ≤ Real.log (4 * (d : ℝ) ^ 2 * M) :=
    Real.log_nonneg (by nlinarith)
  have hlogP_le : Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) ≤ Real.log (4 * (d : ℝ) ^ 2 * M) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (le_max_left _ _) h4d2_pos.le)
  have hlogQ_le : Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ)) ≤ Real.log (4 * (d : ℝ) ^ 2 * M) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) h4d2_pos.le)
  have hsqrt_le :
      Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
        Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ))) ≤ Real.log (4 * (d : ℝ) ^ 2 * M) := by
    calc Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
            Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ)))
        ≤ Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * M) * Real.log (4 * (d : ℝ) ^ 2 * M)) := by
          refine Real.sqrt_le_sqrt ?_
          exact mul_le_mul hlogP_le hlogQ_le (Real.log_nonneg (by nlinarith)) hlogM_nonneg
      _ = Real.log (4 * (d : ℝ) ^ 2 * M) := Real.sqrt_mul_self hlogM_nonneg
  have hsqrt_lt :
      Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
        Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ))) < ((d : ℝ) - 4 / (d : ℝ)) / 8 :=
    lt_of_le_of_lt hsqrt_le hlogM_lt
  have hsmall :
      2 * (4 / (d : ℝ)) * Real.sqrt (Real.log (4 * (d : ℝ) ^ 2 * (F.kP : ℝ)) *
        Real.log (4 * (d : ℝ) ^ 2 * (F.kM : ℝ))) + (4 / (d : ℝ)) / (d : ℝ) < 1 := by
    have hcoeff_pos : 0 < 2 * (4 / (d : ℝ)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hcoeff_pos
    have hsimp : 2 * (4 / (d : ℝ)) * (((d : ℝ) - 4 / (d : ℝ)) / 8) + (4 / (d : ℝ)) / (d : ℝ) = 1 := by
      field_simp [hd_pos.ne']
      ring
    linarith
  have hdNC_zero : (C.fragment F).dNC = 0 := (hfrag F hFrank hsmall).2
  linarith

/-! ## Section 5: Main Negative Resolution of OpenContexts Problem #43 -/

/-- Elementary growth domination: for every real constant `B` and exponent `K : ℕ`, there exists
`d ≥ 8` such that `B * ((d + 1) + d) ^ K < (1 / (4 d²)) * exp ((d - 4 / d) / 8)`. -/
private lemma exists_dim_poly_lt_exp (B : ℝ) (K : ℕ) :
    ∃ d : ℕ, 8 ≤ d ∧
      B * ((d + 1 : ℝ) + (d : ℝ)) ^ K <
        (1 / (4 * (d : ℝ) ^ 2)) * Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) := by
  let B' : ℝ := max B 1
  have hB'_ge1 : 1 ≤ B' := le_max_right B 1
  have hB_le : B ≤ B' := le_max_left B 1
  have hB'_pos : 0 < B' := by linarith
  let Cconst : ℝ := (4 * B' * (3 : ℝ) ^ K) * ((16 : ℝ) ^ (K + 3) * (((K + 3).factorial : ℕ) : ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt Cconst
  let d : ℕ := max 8 N
  have hd8 : 8 ≤ d := le_max_left 8 N
  have hd_real : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hN_le_d : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_right 8 N)
  have hd_gt : Cconst < (d : ℝ) := lt_of_lt_of_le hN hN_le_d
  refine ⟨d, hd8, ?_⟩
  have hden_pos : (0 : ℝ) < (16 : ℝ) ^ (K + 3) * (((K + 3).factorial : ℕ) : ℝ) := by positivity
  have h1 : 4 * B' * (3 : ℝ) ^ K <
      (d : ℝ) / ((16 : ℝ) ^ (K + 3) * (((K + 3).factorial : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ hden_pos]
    exact hd_gt
  have h2 : (4 * B' * (3 : ℝ) ^ K) * (d : ℝ) ^ (K + 2) <
      ((d : ℝ) / 16) ^ (K + 3) / (((K + 3).factorial : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (d : ℝ) ^ (K + 2))
    have heq : (d : ℝ) / ((16 : ℝ) ^ (K + 3) * (((K + 3).factorial : ℕ) : ℝ)) * (d : ℝ) ^ (K + 2) =
        ((d : ℝ) / 16) ^ (K + 3) / (((K + 3).factorial : ℕ) : ℝ) := by
      rw [div_pow, div_div, mul_comm (16 ^ (K + 3) : ℝ), div_mul_eq_mul_div]
      have hpow : (d : ℝ) * (d : ℝ) ^ (K + 2) = (d : ℝ) ^ (K + 3) := by ring
      rw [hpow, mul_comm (((K + 3).factorial : ℕ) : ℝ)]
    linarith
  have h3 : ((d : ℝ) / 16) ^ (K + 3) / (((K + 3).factorial : ℕ) : ℝ) ≤
      Real.exp ((d : ℝ) / 16) :=
    Real.pow_div_factorial_le_exp ((d : ℝ) / 16) (by positivity) (K + 3)
  have h4 : Real.exp ((d : ℝ) / 16) ≤ Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) := by
    refine Real.exp_le_exp.mpr ?_
    have h4d : 4 / (d : ℝ) ≤ (d : ℝ) / 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]
      nlinarith
    linarith
  have h5 : (4 * B' * (3 : ℝ) ^ K) * (d : ℝ) ^ (K + 2) <
      Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) :=
    lt_of_lt_of_le h2 (h3.trans h4)
  have h4d2_pos : (0 : ℝ) < 4 * (d : ℝ) ^ 2 := by positivity
  have h6 : B' * (3 * (d : ℝ)) ^ K <
      (1 / (4 * (d : ℝ) ^ 2)) * Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) := by
    have hmul : (4 * (d : ℝ) ^ 2) * (B' * (3 * (d : ℝ)) ^ K) =
        (4 * B' * (3 : ℝ) ^ K) * (d : ℝ) ^ (K + 2) := by
      rw [mul_pow, pow_add]
      ring
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ h4d2_pos]
    linarith
  have hsum_le : (d + 1 : ℝ) + (d : ℝ) ≤ 3 * (d : ℝ) := by linarith
  have hpow_le : ((d + 1 : ℝ) + (d : ℝ)) ^ K ≤ (3 * (d : ℝ)) ^ K :=
    pow_le_pow_left₀ (by positivity) hsum_le K
  have h7 : B * ((d + 1 : ℝ) + (d : ℝ)) ^ K ≤ B' * (3 * (d : ℝ)) ^ K := by
    calc B * ((d + 1 : ℝ) + (d : ℝ)) ^ K
        ≤ B' * ((d + 1 : ℝ) + (d : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ ≤ B' * (3 * (d : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_left hpow_le hB'_pos.le
  exact lt_of_le_of_lt h7 h6

/-- **Negative Resolution of OpenContexts Problem #43 (Explicit Polynomial-Growth Form):**
For every real constant `B` and degree `K : ℕ`, there exist a finite, quantum-realisable,
extremal-distinct, binary-outcome (`∀ x, C.o x = 2`) COPE matrix `C` (with entries in
`[1 / 4, 3 / 4]`) and `δ > 0` with `δ ≤ C.dNC`, such that every full-rank fragment `F` of size
at most `B * (C.rank + δ⁻¹) ^ K` satisfies `(C.fragment F).dNC = 0` (and hence `< δ / 2`). -/
theorem main_theorem_problem43_poly_bound (B : ℝ) (K : ℕ) :
    ∃ (C : COPEMatrix) (δ : ℝ),
      0 < δ ∧
      (∀ x, C.o x = 2) ∧
      δ ≤ C.dNC ∧
      C.IsQuantumRealisable ∧
      C.IsExtremalDistinct ∧
      (∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4) ∧
      ∀ F : C.Fragment,
        (F.kP : ℝ) ≤ B * ((C.rank : ℝ) + δ⁻¹) ^ K →
        (F.kM : ℝ) ≤ B * ((C.rank : ℝ) + δ⁻¹) ^ K →
        (C.fragment F).rank = C.rank →
        (C.fragment F).dNC = 0 ∧ (C.fragment F).dNC < δ / 2 := by
  obtain ⟨d, hd8, hlt⟩ := exists_dim_poly_lt_exp B K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C, hbin, hrank, hdNC, hQ, hext, hentry, hexp⟩ := problem43_exponential_lower_bound d hd8
  refine ⟨C, (1 : ℝ) / (d : ℝ), by positivity, hbin, hdNC, hQ, hext, hentry, fun F hkP hkM hFrank => ?_⟩
  have hinv : ((1 : ℝ) / (d : ℝ))⁻¹ = (d : ℝ) := by field_simp [hd_pos.ne']
  have hrank_cast : (C.rank : ℝ) = (d + 1 : ℝ) := by rw [hrank]; push_cast; rfl
  rw [hinv, hrank_cast] at hkP hkM
  have hmax_lt : max (F.kP : ℝ) (F.kM : ℝ) <
      (1 / (4 * (d : ℝ) ^ 2)) * Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) :=
    lt_of_le_of_lt (max_le hkP hkM) hlt
  have hdNC_zero : (C.fragment F).dNC = 0 := by
    by_contra hne
    have hpos : 0 < (C.fragment F).dNC :=
      lt_of_le_of_ne (C.fragment F).dNC_nonneg (Ne.symm hne)
    have hge := hexp F (by rw [hFrank, hrank]) hpos
    linarith
  exact ⟨hdNC_zero, by rw [hdNC_zero]; positivity⟩

/-- Every bivariate real polynomial `q : MvPolynomial (Fin 2) ℝ` is bounded above on nonnegative
inputs with `1 ≤ x + y` by `(∑ e ∈ q.support, |q.coeff e|) * (x + y) ^ q.totalDegree`. -/
private lemma mvPolynomial_eval_le_sum_abs_mul_pow (q : MvPolynomial (Fin 2) ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) :
    MvPolynomial.eval ![x, y] q ≤
      (∑ e ∈ q.support, |q.coeff e|) * (x + y) ^ q.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdeg : e 0 + e 1 ≤ q.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree he
    have hsum : (e.sum fun _ n => n) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rwa [hsum] at h1
  have hmono_nonneg : 0 ≤ x ^ e 0 * y ^ e 1 := by positivity
  have hmono_le : x ^ e 0 * y ^ e 1 ≤ (x + y) ^ q.totalDegree := by
    calc x ^ e 0 * y ^ e 1
        ≤ (x + y) ^ e 0 * (x + y) ^ e 1 :=
          mul_le_mul (pow_le_pow_left₀ hx (by linarith) _)
            (pow_le_pow_left₀ hy (by linarith) _) (by positivity) (by positivity)
      _ = (x + y) ^ (e 0 + e 1) := (pow_add _ _ _).symm
      _ ≤ (x + y) ^ q.totalDegree := pow_le_pow_right₀ hxy hdeg
  calc q.coeff e * (x ^ e 0 * y ^ e 1)
      ≤ |q.coeff e| * (x ^ e 0 * y ^ e 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hmono_nonneg
    _ ≤ |q.coeff e| * (x + y) ^ q.totalDegree :=
        mul_le_mul_of_nonneg_left hmono_le (abs_nonneg _)

/-- **Main Theorem (Complete Negative Resolution of OpenContexts Problem #43):**
For every universal bivariate polynomial `q : MvPolynomial (Fin 2) ℝ`, there exist a finite,
quantum-realisable, extremal-distinct, binary-outcome (`∀ x, C.o x = 2`) COPE matrix `C` (with
entries in `[1 / 4, 3 / 4]`) and `δ > 0` with `δ ≤ C.dNC`, such that every full-rank fragment
`F` of `C` with `F.kP ≤ q(rank C, δ⁻¹)` and `F.kM ≤ q(rank C, δ⁻¹)` is strictly noncontextual:
`(C.fragment F).dNC = 0` and `(C.fragment F).dNC < δ / 2`. -/
theorem main_theorem_problem43 (q : MvPolynomial (Fin 2) ℝ) :
    ∃ (C : COPEMatrix) (δ : ℝ),
      0 < δ ∧
      (∀ x, C.o x = 2) ∧
      δ ≤ C.dNC ∧
      C.IsQuantumRealisable ∧
      C.IsExtremalDistinct ∧
      (∀ e j, (1 / 4 : ℝ) ≤ C.entry e j ∧ C.entry e j ≤ 3 / 4) ∧
      ∀ F : C.Fragment,
        (F.kP : ℝ) ≤ MvPolynomial.eval ![(C.rank : ℝ), δ⁻¹] q →
        (F.kM : ℝ) ≤ MvPolynomial.eval ![(C.rank : ℝ), δ⁻¹] q →
        (C.fragment F).rank = C.rank →
        (C.fragment F).dNC = 0 ∧ (C.fragment F).dNC < δ / 2 := by
  let B : ℝ := ∑ e ∈ q.support, |q.coeff e|
  let K : ℕ := q.totalDegree
  obtain ⟨d, hd8, hlt⟩ := exists_dim_poly_lt_exp B K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C, hbin, hrank, hdNC, hQ, hext, hentry, hexp⟩ := problem43_exponential_lower_bound d hd8
  refine ⟨C, (1 : ℝ) / (d : ℝ), by positivity, hbin, hdNC, hQ, hext, hentry, fun F hkP hkM hFrank => ?_⟩
  have hinv : ((1 : ℝ) / (d : ℝ))⁻¹ = (d : ℝ) := by field_simp [hd_pos.ne']
  have hrank_cast : (C.rank : ℝ) = (d + 1 : ℝ) := by rw [hrank]; push_cast; rfl
  rw [hinv, hrank_cast] at hkP hkM
  have hq_le : MvPolynomial.eval ![(d + 1 : ℝ), (d : ℝ)] q ≤ B * ((d + 1 : ℝ) + (d : ℝ)) ^ K :=
    mvPolynomial_eval_le_sum_abs_mul_pow q (by positivity) hd_pos.le (by linarith)
  have hmax_lt : max (F.kP : ℝ) (F.kM : ℝ) <
      (1 / (4 * (d : ℝ) ^ 2)) * Real.exp (((d : ℝ) - 4 / (d : ℝ)) / 8) :=
    lt_of_le_of_lt (max_le (hkP.trans hq_le) (hkM.trans hq_le)) hlt
  have hdNC_zero : (C.fragment F).dNC = 0 := by
    by_contra hne
    have hpos : 0 < (C.fragment F).dNC :=
      lt_of_le_of_ne (C.fragment F).dNC_nonneg (Ne.symm hne)
    have hge := hexp F (by rw [hFrank, hrank]) hpos
    linarith
  exact ⟨hdNC_zero, by rw [hdNC_zero]; positivity⟩

/-! ## Section 6: End-to-End Strict-Fragment Control (`d = 4, s = 1 / 20`) -/

section StrictFragmentControl

/-- Seven unit preparation vectors on `S³` extending `rationalD4Prep` with `-e₀`. -/
noncomputable def rationalD4ParentPrep : Fin 7 → (Fin 4 → ℝ) := fun j =>
  if h : j.val < 6 then rationalD4Prep ⟨j.val, h⟩ else ![-1, 0, 0, 0]

/-- Seven unit measurement vectors on `S³` extending `rationalD4Meas` with `(3/5, -4/5, 0, 0)`. -/
noncomputable def rationalD4ParentMeas : Fin 7 → (Fin 4 → ℝ) := fun x =>
  if h : x.val < 6 then rationalD4Meas ⟨x.val, h⟩ else ![3 / 5, -4 / 5, 0, 0]

/-- Every vector in `rationalD4ParentPrep` has unit Euclidean norm. -/
lemma rationalD4ParentPrep_unit (j : Fin 7) :
    ∑ i : Fin 4, (rationalD4ParentPrep j i) ^ 2 = 1 := by
  fin_cases j <;> simp [rationalD4ParentPrep, rationalD4Prep, Fin.sum_univ_four] <;> norm_num

/-- Every vector in `rationalD4ParentMeas` has unit Euclidean norm. -/
lemma rationalD4ParentMeas_unit (x : Fin 7) :
    ∑ i : Fin 4, (rationalD4ParentMeas x i) ^ 2 = 1 := by
  fin_cases x <;> simp [rationalD4ParentMeas, rationalD4Meas, Fin.sum_univ_four] <;> norm_num

/-- Parent `7 × 7` spherical COPE matrix (`d = 4, s = 1 / 20`) containing `rationalD4COPE` as a
strict `6 × 6` fragment. -/
noncomputable def rationalD4ParentCOPE : COPEMatrix :=
  sphericalCOPE (by omega : 0 < 7) (by omega : 0 < 7)
    rationalD4ParentPrep rationalD4ParentPrep_unit
    rationalD4ParentMeas rationalD4ParentMeas_unit
    (1 / 20) (by norm_num) (by norm_num)

/-- Strict `6 × 6` fragment selecting the first 6 preparations and first 6 measurements of
`rationalD4ParentCOPE`. -/
noncomputable def rationalD4StrictFragment : rationalD4ParentCOPE.Fragment where
  kP := 6
  hkP := by omega
  kM := 6
  hkM := by omega
  selP := ⟨fun j => ⟨j.val, by show j.val < 7; omega⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  selM := ⟨fun x => ⟨x.val, by show x.val < 7; omega⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- **End-to-End Strict-Fragment Control (`control_rational_d4_via_small_fragment_theorem`):**
Embeds `rationalD4COPE` (`d = 4, s = 1 / 20`, `6 × 6`) as the strict fragment
`rationalD4StrictFragment` of the `7 × 7` spherical COPE matrix `rationalD4ParentCOPE`, verifies
full rank `5` of both parent and fragment, and derives `(C_F).entry ∈ (C_F).NoncontextualClass`
and `(C_F).dNC = 0` directly from `sphericalCOPE_small_fragment_noncontextual` (confirming that
the theorem's small-fragment hypothesis is non-vacuous). -/
theorem control_rational_d4_via_small_fragment_theorem :
    rationalD4ParentCOPE.rank = 5 ∧
    (rationalD4ParentCOPE.fragment rationalD4StrictFragment).rank = 5 ∧
    (∀ (x : Fin 6) (k : Fin 2) (j : Fin 6),
      (rationalD4ParentCOPE.fragment rationalD4StrictFragment).entry ⟨x, k⟩ j =
        rationalD4COPE.entry ⟨x, k⟩ j) ∧
    (rationalD4ParentCOPE.fragment rationalD4StrictFragment).entry ∈
      (rationalD4ParentCOPE.fragment rationalD4StrictFragment).NoncontextualClass ∧
    (rationalD4ParentCOPE.fragment rationalD4StrictFragment).dNC = 0 := by
  have haff_sub : ∀ c₀ : ℝ, ∀ b : Fin 4 → ℝ,
      (∀ j : Fin 6, c₀ + ∑ i : Fin 4, b i * rationalD4Prep j i = 0) →
      c₀ = 0 ∧ b = 0 := by
    intro c₀ b h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp [rationalD4Prep, Fin.sum_univ_four] at h0 h1 h2 h3 h4
    have hc0 : c₀ = 0 := by linarith
    refine ⟨hc0, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  have haff_parent : ∀ c₀ : ℝ, ∀ b : Fin 4 → ℝ,
      (∀ j : Fin 7, c₀ + ∑ i : Fin 4, b i * rationalD4ParentPrep j i = 0) →
      c₀ = 0 ∧ b = 0 := fun c₀ b h => haff_sub c₀ b fun j => by
    have hj := h (Fin.castLE (by omega : 6 ≤ 7) j)
    simpa [rationalD4ParentPrep, j.isLt] using hj
  have hspanA_parent : Submodule.span ℝ (Set.range rationalD4ParentMeas) = ⊤ := by
    refine span_range_eq_top_of_has_basis rationalD4ParentMeas fun i => ?_
    fin_cases i
    · exact ⟨0, by ext k; fin_cases k <;> simp [rationalD4ParentMeas, rationalD4Meas]⟩
    · exact ⟨1, by ext k; fin_cases k <;> simp [rationalD4ParentMeas, rationalD4Meas]⟩
    · exact ⟨2, by ext k; fin_cases k <;> simp [rationalD4ParentMeas, rationalD4Meas]⟩
    · exact ⟨3, by ext k; fin_cases k <;> simp [rationalD4ParentMeas, rationalD4Meas]⟩
  have hrank_parent : rationalD4ParentCOPE.rank = 5 :=
    (sphericalCOPE_rank_iff (by omega : 0 < 7) (by omega : 0 < 7)
      rationalD4ParentPrep rationalD4ParentPrep_unit
      rationalD4ParentMeas rationalD4ParentMeas_unit
      (1 / 20) (by norm_num) (by norm_num)).mpr ⟨haff_parent, hspanA_parent⟩
  have hselP : ∀ j : Fin 6, rationalD4ParentPrep (rationalD4StrictFragment.selP j) = rationalD4Prep j :=
    fun j => by
      change (if h : j.val < 6 then rationalD4Prep ⟨j.val, h⟩ else ![-1, 0, 0, 0]) = rationalD4Prep j
      simp [j.isLt]
  have hselM : ∀ x : Fin 6, rationalD4ParentMeas (rationalD4StrictFragment.selM x) = rationalD4Meas x :=
    fun x => by
      change (if h : x.val < 6 then rationalD4Meas ⟨x.val, h⟩ else ![3 / 5, -4 / 5, 0, 0]) =
        rationalD4Meas x
      simp [x.isLt]
  have hrank_frag : (rationalD4ParentCOPE.fragment rationalD4StrictFragment).rank = 5 := by
    refine (sphericalCOPE_fragment_rank_iff (by omega : 0 < 7) (by omega : 0 < 7)
      rationalD4ParentPrep rationalD4ParentPrep_unit
      rationalD4ParentMeas rationalD4ParentMeas_unit
      (1 / 20) (by norm_num) (by norm_num) rationalD4StrictFragment).mpr ⟨?_, ?_⟩
    · intro c₀ b h
      exact haff_sub c₀ b fun j => by
        have hj : c₀ + ∑ i : Fin 4, b i * rationalD4ParentPrep (rationalD4StrictFragment.selP j) i = 0 := h j
        rw [hselP j] at hj
        exact hj
    · refine span_range_eq_top_of_has_basis _ fun i => ?_
      fin_cases i
      · exact ⟨(0 : Fin 6), (hselM 0).trans (by ext k; fin_cases k <;> simp [rationalD4Meas])⟩
      · exact ⟨(1 : Fin 6), (hselM 1).trans (by ext k; fin_cases k <;> simp [rationalD4Meas])⟩
      · exact ⟨(2 : Fin 6), (hselM 2).trans (by ext k; fin_cases k <;> simp [rationalD4Meas])⟩
      · exact ⟨(3 : Fin 6), (hselM 3).trans (by ext k; fin_cases k <;> simp [rationalD4Meas])⟩
  have hentry_eq : ∀ (x : Fin 6) (k : Fin 2) (j : Fin 6),
      (rationalD4ParentCOPE.fragment rationalD4StrictFragment).entry ⟨x, k⟩ j =
        rationalD4COPE.entry ⟨x, k⟩ j := fun x k j => by
    change (if k.val = 0 then
        (1 + (1 / 20 : ℝ) * ∑ i : Fin 4,
          rationalD4ParentMeas (rationalD4StrictFragment.selM x) i *
            rationalD4ParentPrep (rationalD4StrictFragment.selP j) i) / 2
      else
        (1 - (1 / 20 : ℝ) * ∑ i : Fin 4,
          rationalD4ParentMeas (rationalD4StrictFragment.selM x) i *
            rationalD4ParentPrep (rationalD4StrictFragment.selP j) i) / 2) = _
    rw [hselM x, hselP j]
    rfl
  -- Check the small-fragment threshold: `2 * (1/20) * log(384) + (1/20) / 4 < 1`.
  have hsmall :
      2 * (1 / 20 : ℝ) *
        Real.sqrt (Real.log (4 * (4 : ℝ) ^ 2 * (rationalD4StrictFragment.kP : ℝ)) *
          Real.log (4 * (4 : ℝ) ^ 2 * (rationalD4StrictFragment.kM : ℝ))) +
        (1 / 20 : ℝ) / (4 : ℝ) < 1 := by
    have h384 : 4 * (4 : ℝ) ^ 2 * (rationalD4StrictFragment.kP : ℝ) = 384 := by
      simp [rationalD4StrictFragment]; norm_num
    have h384M : 4 * (4 : ℝ) ^ 2 * (rationalD4StrictFragment.kM : ℝ) = 384 := by
      simp [rationalD4StrictFragment]; norm_num
    rw [h384, h384M]
    have hlog_nn : 0 ≤ Real.log 384 := Real.log_nonneg (by norm_num)
    rw [Real.sqrt_mul_self hlog_nn]
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h384_lt : (384 : ℝ) < Real.exp 6 := by
      have hpow : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have hexp6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hnum : (384 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
      linarith
    have hlog_lt : Real.log 384 < 6 := by
      rw [← Real.log_exp 6]
      exact Real.log_lt_log (by norm_num) h384_lt
    linarith
  obtain ⟨hmem, hdNC0⟩ :=
    sphericalCOPE_small_fragment_noncontextual (by omega : 2 ≤ 4)
      (by omega : 0 < 7) (by omega : 0 < 7)
      rationalD4ParentPrep rationalD4ParentPrep_unit
      rationalD4ParentMeas rationalD4ParentMeas_unit
      (1 / 20) (by norm_num) (by norm_num)
      rationalD4StrictFragment hrank_frag hsmall
  exact ⟨hrank_parent, hrank_frag, hentry_eq, hmem, hdNC0⟩

end StrictFragmentControl

end Contextuality
