# DESIGN.md — OpenContexts Problem #36 in Lean 4

Formalises our complete resolution of [OpenContexts Problem #36](https://www.open-contexts.com/problems/which-scenarios-do-not-admit-contextuality-at-all) (*Which scenarios do not admit contextuality at all?*). Full mathematical proof: `problems/problem36/proof.md`. Independent numerical verification: `problems/problem36/verify_controls.py`.

## Audit-layer definitions (~276 lines total)

Every load-bearing definition appearing in the exported statements of Theorems 1–2, Lemma 1, and the infinite-dimensional / measurable extensions lives in five short locations for human audit:
1. `Contextuality/Scenario/Defs.lean` (126 lines): D1–D5 (`ContextualityScenario`, `OperationalSet`, `NoncontextualSet`, `QuantumSetOfDim`, `QuantumSet`, `QubitSet`, `SigmaP`, `XiM`).
2. `Contextuality/Scenario/Extensions.lean` (64 lines): D7–D8 (`MeasurableNoncontextualSet` over arbitrary measurable ontic spaces `(Λ, Σ)` and `QuantumSetArbDim` over arbitrary complex Hilbert spaces `H`).
3. `Contextuality/Math/PolytopeDefs.lean` (49 lines): D6 (`IsVPolytope`, `IsGeometricSimplex`, `unitDisk`).
4. `Contextuality/Problem36/T4_DirectCriterion.lean:375–405` (~30 lines): the Theorem 2 effect-space definitions (`effectRelSubspace`, `nullEffects`, `nullSpan`, `effectQuot`, `effectClass`, `unitEffect`).
5. `Contextuality/Math/PolytopeFaces.lean:790–796` (~7 lines): the Lemma 1 face definitions (`IsPolytopeFace`, `minimalFace`).

Scope note: Both extensions (arbitrary measurable ontic spaces and arbitrary, possibly infinite-dimensional / non-separable complex Hilbert spaces) are **fully formalised in Lean 4** (`T6a_MeasurableOntic.lean`, `T6b_InfiniteHilbert.lean`, `T6_GeneralTheorem.lean`). Only the polynomial-time LP complexity remark (`problems/problem36/proof.md` §6.3) remains unformalised.

Definitions D1–D6:

- **D1 (`ContextualityScenario`):** A finite prepare-and-measure scenario consisting of:
  - `nP : ℕ` (`hnP : 0 < nP`) preparations indexed by `Fin nP`;
  - `nM : ℕ` (`hnM : 0 < nM`) measurements indexed by `Fin nM`, with `o : Fin nM → ℕ` (`ho : ∀ y, 0 < o y`) outcomes per measurement; let `EffectIdx S := Σ y : Fin S.nM, Fin (S.o y)`.
  - `rP : ℕ` preparation equivalences `eqP : Fin rP → (Fin nP → ℝ)` where each `eqP r` has zero sum (`∑ x, eqP r x = 0`, representing `∑ α_x P_x ≃ ∑ β_x P_x` as `d = α - β`).
  - `rM : ℕ` measurement effect equivalences `eqM : Fin rM → (EffectIdx S → ℝ)` (representing `∑ c_{b,y} [b|y] ≃ 0`).
- **D2 (`Behavior`, `OperationalSet` $\mathcal{C}(\mathbb{S})$):** A behaviour `p : Fin S.nP → EffectIdx S → ℝ` belongs to `S.OperationalSet` iff:
  1. `∀ x e, 0 ≤ p x e` (nonnegativity),
  2. `∀ x y, ∑ b : Fin (S.o y), p x ⟨y, b⟩ = 1` (normalisation),
  3. `∀ r e, ∑ x, S.eqP r x * p x e = 0` (preparation equivalences),
  4. `∀ s x, ∑ e, S.eqM s e * p x e = 0` (measurement equivalences).
- **D3 (`NoncontextualSet` $\mathcal{NC}(\mathbb{S})$):** `p ∈ S.NoncontextualSet` iff there exist a finite ontic space `Λ : ℕ`, epistemic distributions `μ : Fin S.nP → Fin Λ → ℝ` and response functions `ξ : Fin Λ → EffectIdx S → ℝ` such that:
  1. `∀ x l, 0 ≤ μ x l` and `∀ x, ∑ l, μ x l = 1`;
  2. `∀ r l, ∑ x, S.eqP r x * μ x l = 0` (preparation noncontextuality);
  3. `∀ l e, 0 ≤ ξ l e`, `∀ l y, ∑ b, ξ l ⟨y, b⟩ = 1`, and `∀ s l, ∑ e, S.eqM s e * ξ l e = 0` (measurement noncontextuality);
  4. `∀ x e, p x e = ∑ l, μ x l * ξ l e`.
- **D4 (`QuantumSet` $\mathcal{Q}(\mathbb{S})$, `QubitSet` $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})$):** `p ∈ S.QuantumSetOfDim d` (`0 < d`) iff there exist `ρ : Fin S.nP → Matrix (Fin d) (Fin d) ℂ` and `E : EffectIdx S → Matrix (Fin d) (Fin d) ℂ` such that:
  1. `∀ x, (ρ x).PosSemidef` and `∀ x, (ρ x).trace = 1`;
  2. `∀ r, ∑ x, (S.eqP r x : ℂ) • ρ x = 0` (exact operator identity for $\mathcal{E}_P$);
  3. `∀ e, (E e).PosSemidef`, `∀ y, ∑ b, E ⟨y, b⟩ = 1`, and `∀ s, ∑ e, (S.eqM s e : ℂ) • E e = 0` (exact operator identity for $\mathcal{E}_M$);
  4. `∀ x e, (p x e : ℂ) = ((ρ x) * (E e)).trace`.
  Then `S.QuantumSet := {p | ∃ d > 0, p ∈ S.QuantumSetOfDim d}` and `S.QubitSet := S.QuantumSetOfDim 2`.
- **D5 (`SigmaP` $\Sigma_P$, `XiM` $\Xi_M$):**
  - `S.prepSubspace : Submodule ℝ (Fin S.nP → ℝ)` is the span of `Set.range S.eqP`; `S.prepQuot := (Fin S.nP → ℝ) ⧸ S.prepSubspace`; `S.prepVec x := Submodule.Quotient.mk (Pi.single x 1)`; `S.SigmaP := convexHull ℝ (Set.range S.prepVec)`.
  - `S.XiM : Set (EffectIdx S → ℝ) := {ξ | (∀ e, 0 ≤ ξ e) ∧ (∀ y, ∑ b, ξ ⟨y, b⟩ = 1) ∧ (∀ s, ∑ e, S.eqM s e * ξ e = 0)}`.
- **D6 (`IsGeometricSimplex`):** A set `K : Set E` in a real vector space `E` is a geometric simplex iff there exists a finite affinely independent set `V : Finset E` (i.e. `AffineIndependent ℝ (fun v : V => (v : E))`) such that `K = convexHull ℝ (V : Set E)`. (Equivalently, `K` is nonempty and is the convex hull of `finrank (vectorSpan ℝ K) + 1` points.)

## Targets and Controls

### T1 — Affine Equivalence, Simplex Factorisation, Real-Qubit Embedding (`Contextuality/Problem36/T1_AffineQubit.lean`)
1. `nc_subset_quantum`, `qubit_subset_quantum`, `quantum_subset_operational`: $\mathcal{NC}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S}) \subseteq \mathcal{C}(\mathbb{S})$ and $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S})$ (note $\mathcal{NC} \not\subseteq \mathcal{Q}_{\mathbb{C}^2}$ in general, e.g. 3 distinguishable preparations).
2. `operational_iff_affineMap`: `p ∈ S.OperationalSet` iff there exists an affine map `Φ : S.prepQuot →ᵃ[ℝ] (EffectIdx S → ℝ)` with `Φ '' S.SigmaP ⊆ S.XiM` and `∀ x, Φ (S.prepVec x) = p x`.
3. `noncontextual_iff_simplex_factor`: `p ∈ S.NoncontextualSet` iff the corresponding affine map factors through a finite standard simplex $\Delta_\Lambda$.
4. `disk_factor_mem_qubitSet`: if there exist affine maps `α : S.prepQuot →ᵃ[ℝ] (ℝ × ℝ)` mapping `S.SigmaP` into `unitDisk := {z | z.1^2 + z.2^2 ≤ 1}` and `β : (ℝ × ℝ) →ᵃ[ℝ] (EffectIdx S → ℝ)` mapping `unitDisk` into `S.XiM`, then `fun x => β (α (S.prepVec x)) ∈ S.QubitSet`.
5. `simplex_or_empty_implies_nc_eq_operational`: if `S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM`, then `S.NoncontextualSet = S.OperationalSet`.

*Controls for T1:*
- Trivial single-qubit state/effect check: `α(p) = (1, 0)` gives `ρ = (I + σ_x)/2` (eigenvalues 0, 1, trace 1), `β(u,w) = ((1+u)/2, (1-u)/2)` gives `E_0 + E_1 = I`, `Tr(ρ E_0) = 1`.
- 0-simplex control: when all preparations are equated (`rP = nP - 1`, `P_x ≃ P_0`), `SigmaP` is a singleton (0-simplex) and `NC = C`.

### T2 — Polytope Face Geometry & Antipodal Non-Face Lemma (`Contextuality/Math/AntipodalNonFace.lean`)
1. Finite-dimensional polytope V/H duality on top of Mathlib's `Geometry.Convex.Cone.DualFinite`: every `P = convexHull ℝ (V : Set E)` in a finite-dimensional real space is a bounded intersection of finitely many closed half-spaces (and vice versa), with irredundant facet representation.
2. Faces, minimal containing face, midpoint face-minimality (every face of `P` containing `m = (x_- + x_+)/2` contains `G`, `hm_min` at `AntipodalNonFace.lean:1063`), and ridge-in-two-facets (diamond property) for a $d$-polytope ($d \ge 2$).
3. **`antipodal_nonface_lemma` (Lemma 1):** For every finite-dimensional real vector space `E` and convex polytope `P = convexHull ℝ (V : Set E)` that is **not** a geometric simplex (in particular `finrank (vectorSpan ℝ P) ≥ 2`), there exists an affine functional `X : E →ᵃ[ℝ] ℝ` with `X '' P ⊆ Set.Icc (-1) 1`, nonempty faces `F₋ = P ∩ {X = -1}` and `F₊ = P ∩ {X = 1}`, and points `x₋ ∈ F₋`, `x₊ ∈ F₊`, `t₁, t₂ ∈ P`, `δ ∈ Set.Ioo 0 1` such that:
   - `δ • t₁ + (1 - δ) • t₂ = (1/2 : ℝ) • x₋ + (1/2 : ℝ) • x₊`,
   - `t₁ ∉ affineSpan ℝ (F₋ ∪ F₊)`,
   - and there exists an affine functional `Y : E →ᵃ[ℝ] ℝ` vanishing on `F₋ ∪ F₊` with `Y t₁ = 1`.
   (Plus the target version producing `q₋ ∈ H₋`, `q₊ ∈ H₊`, `m_Q = (q₋ + q₊)/2`, `v = w - m_Q`, `h_j` facets of the minimal face `G_Q`, and affine `z` vanishing on `H₋ ∪ H₊` with `z w = 1`.)

*Controls for T2:*
- Square `[-1, 1]^2`: not a simplex, lemma holds with `X(x,y) = (x+y)/2`, `F₋ = {(-1,-1)}`, `F₊ = {(1,1)}`, `t₁ = (1,-1)`, `δ = 1/2`.
- Deliberately asymmetric thin trapezoid `conv{(-1,0), (1,0), (1/100, 1), (-1/100, 1)}`: not a simplex, diagonal `(-1,0)–(1/100, 1)` gives `G = P ⊄ aff(F₋ ∪ F₊)`.
- Triangle (2-simplex): satisfies `IsGeometricSimplex`, confirming non-simpliciality hypothesis is necessary.

### T3 — Main Theorem: Resolution of Problem #36 (`Contextuality/Problem36/T3_MainTheorem.lean`)
1. `non_simplex_implies_real_qubit_linear_witness`, `non_simplex_implies_linear_nc_witness`, and `non_simplex_implies_qubit_contextual`: assuming `S.XiM.Nonempty`, `¬ IsGeometricSimplex S.SigmaP`, and `¬ IsGeometricSimplex S.XiM`, exports an explicit linear noncontextuality inequality `∃ c b, (∀ p ∈ S.NoncontextualSet, ∑ x, ∑ e, c x e * p x e ≤ b)` strictly violated by an explicit single-qubit behaviour realised with **real symmetric** `2 × 2` density operators and POVM effects (`im = 0`, `M i j = M j i`), with `∃ p ∈ S.QubitSet, p ∉ S.NoncontextualSet` as an immediate corollary.
2. **`main_theorem_problem36` (Theorem 1):** Equivalence of all four conditions:
   `S.NoncontextualSet = S.OperationalSet ↔ S.QuantumSet = S.NoncontextualSet ↔ S.QubitSet ⊆ S.NoncontextualSet ↔ (S.XiM = ∅ ∨ IsGeometricSimplex S.SigmaP ∨ IsGeometricSimplex S.XiM)`.

### T4 — Direct Algebraic Criterion in Terms of $(\mathcal{E}_P, \mathcal{E}_M)$ (`Contextuality/Problem36/T4_DirectCriterion.lean`)
1. `sigmaP_isSimplex_iff`: `IsGeometricSimplex S.SigmaP` iff there exists `B : Finset (Fin S.nP)` of cardinality `S.nP - finrank ℝ S.prepSubspace` such that every `x ∉ B` is equivalent modulo `S.prepSubspace` to a convex combination of `{Pi.single i 1 | i ∈ B}`.
2. `xiM_eq_empty_iff`: `S.XiM = ∅` iff `W_M` contains an entrywise strictly positive vector.
3. `xiM_isSimplex_iff`: for `S.XiM.Nonempty`, `IsGeometricSimplex S.XiM` iff the quotient effect cone `K_eff` in `V_eff` is simplicial, iff there exist `k_M = finrank ℝ V_eff` active effects forming a basis of `V_eff` that generate every effect nonnegatively (equivalently, a single `k_M`-outcome parent measurement of which all `M_y` are stochastic post-processings).

### T5 — End-to-End Controls (`Contextuality/Problem36/T5_Controls.lean`)
All concrete scenarios proved as standalone Lean theorems (no hidden assumptions):
1. **No-prep-equivalence control:** Any scenario with `rP = 0` has `IsGeometricSimplex S.SigmaP` and `NC = C`.
2. **At-most-3-preparations control:** Any scenario with `nP ≤ 3` has `IsGeometricSimplex S.SigmaP` and `NC = C`.
3. **Empty-$\Xi_M$ control:** $n_M = 2$, $o_1 = 3$, $o_2 = 2$, with $[0|1] \simeq [1|1] \simeq [2|1] \simeq \frac{1}{2}[0|2] + \frac{1}{2}[1|2]$ has `S.XiM = ∅`, hence `NC = C`.
4. **Deliberately asymmetric contextual control (single measurement, 5 preparations):** 3D bipyramid preparation equivalence $\frac{1}{2} P_0 + \frac{1}{2} P_1 \simeq \frac{1}{3} P_2 + \frac{1}{3} P_3 + \frac{1}{3} P_4$ (`nP = 5`, `rP = 1`) with **one single 4-outcome measurement** (`nM = 1`, `o 0 = 4`) and `[0|1] + [2|1] ≃ [1|1] + [3|1]`: explicit $2\times 2$ qubit matrices `ρ_x`, `E_b` satisfy exact operator identities and achieve exact violation `1/36 > 0` of the NC inequality (verified numerically in `problems/problem36/verify_controls.py`).
5. **Deliberately asymmetric 4-preparation control:** unequal weights $\frac{1}{3} P_0 + \frac{2}{3} P_1 \simeq \frac{1}{5} P_2 + \frac{4}{5} P_3$ with two binary measurements (`rM = 0`): strictly contextual in `S.QubitSet`.

### T6 — Infinite-Dimensional Hilbert Spaces & Arbitrary Measurable Ontic Spaces (`T6a_MeasurableOntic.lean`, `T6b_InfiniteHilbert.lean`, `T6_GeneralTheorem.lean`)
1. **T6a (`T6a_MeasurableOntic.lean`):**
   - `nc_subset_measurableNC`: `S.NoncontextualSet ⊆ S.MeasurableNoncontextualSet` (finite Dirac mixtures on discrete `Fin Λ`).
   - `measurableNC_subset_closure_nc`: `S.MeasurableNoncontextualSet ⊆ closure S.NoncontextualSet` (finite `N`-grid measurable partition of `[0, 1]^{N_E}` with `1/N` oscillation bound).
   - `isCompact_noncontextualSet`, `isClosed_noncontextualSet`: `S.NoncontextualSet` is compact (and hence closed), via Minkowski–Weyl vertex representations of the preparation-cone slice `K₁` and `Ξ_M`.
   - **`measurableNC_eq_nc`:** `S.MeasurableNoncontextualSet = S.NoncontextualSet` unconditionally for every finite scenario `S`, yielding `non_simplex_implies_real_qubit_linear_witness_measurable`, `measurableNC_eq_operational_iff`, `quantum_eq_measurableNC_iff`, and `qubit_subset_measurableNC_iff`.
   - *Control (`continuous_ontic_control`):* explicit uncountable continuous model on `Λ = ℝ` with restricted Lebesgue measure on `[0, 1]` and continuous response `ξ(λ, (0, 0)) = clamp(λ, 0, 1)` giving `(1/2, 1/2)`.
2. **T6b (`T6b_InfiniteHilbert.lean`):**
   - `trace_comp_hasSum_sqrt`, `trace_comp_basis_independent`, `trace_pos_comp_pos_nonneg`: via `CFC.sqrt ρ`, Parseval, and AM-GM absolute summability, proves unconditional summability, arbitrary-basis independence, and positivity of `Tr(ρ E)` for every positive trace-1 `ρ` and bounded positive `E` on an arbitrary (possibly non-separable) complex Hilbert space `H`.
   - `quantumOfDim_subset_quantumArb`, `quantum_subset_quantumArb`, `qubit_subset_quantumArb`, `quantumArb_subset_operational`, `quantumArb_eq_nc_iff`.
   - *Control (`infinite_dim_hilbert_control`):* explicit injective infinite-rank trace-1 density operator `ρ = ∑_{n=0}^∞ 2^{-(n+1)} |e_n⟩⟨e_n|` (`¬ FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap)`) and nontrivial binary POVM `(E₀, E₁)` on `ℓ²(ℕ)` (`¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2)`), realizing `(1/2, 1/2)` via the Born rule.
3. **T6 (`T6_GeneralTheorem.lean`):**
   - **`main_theorem_problem36_general`:** full 6-way equivalence of `MeasurableNoncontextualSet = OperationalSet`, `NoncontextualSet = OperationalSet`, `QuantumSetArbDim = MeasurableNoncontextualSet`, `QuantumSet = NoncontextualSet`, `QubitSet ⊆ MeasurableNoncontextualSet`, and `XiM = ∅ ∨ IsGeometricSimplex SigmaP ∨ IsGeometricSimplex XiM`, plus `quantumArb_eq_measurableNC_iff_direct_criterion`.
