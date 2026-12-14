# DESIGN.md — OpenContexts Problem #43 in Lean 4

Formalises our complete negative resolution of [OpenContexts Problem #43](https://www.open-contexts.com/problems/can-robust-contextuality-always-be-certified-from-a-small-fr) (*Can robust contextuality always be certified from a small fragment of a COPE matrix?*, posed by Farid Shahandeh and Mina Doosti, 2 Dec 2026). Full mathematical proof: `problems/problem43/proof.md`. Independent exact-rational & numerical verification: `problems/problem43/verify_controls.py`.

## Audit-layer definitions (157 lines total)

Every load-bearing definition appearing in the exported statements of Problem #43 lives in one tiny, proof-free, self-contained file for human audit (no imports from Problem #36 or `Scenario/Defs.lean`), audited together with the exported theorem statements in `T3_FragmentNoncontextual.lean`:
1. `Contextuality/Scenario/COPEDefs.lean` (157 lines): C1–C6 (`COPEMatrix`, `COPEMatrix.rank`, `COPEMatrix.NoncontextualClass`, `COPEMatrix.tvDist`, `COPEMatrix.dNC`, `COPEMatrix.Fragment`, `COPEMatrix.fragment`, `COPEMatrix.IsQuantumRealisable`, `COPEMatrix.IsExtremalDistinct`).

Definitions C1–C6:
- **C1 (`COPEMatrix`, `rank`):** Finite matrix `C_{(k,x), j} = p(k | M_x, P_j) ≥ 0` with `nP ≥ 1`, `nM ≥ 1`, `o x ≥ 1`, `∑_k C_{(k,x), j} = 1`, and real matrix rank `C.rank := C.toMatrix.rank`.
- **C2 (`NoncontextualClass` $\mathcal{N}_C$):** `D ∈ C.NoncontextualClass` iff there exist finite `Λ`, nonnegative `R'`, `P'` with `∑_k R'_{(k,x), λ} = 1`, `∑_λ P'_{λ j} = 1`, `ker C ⊆ ker P'`, `ker Cᵀ ⊆ ker (R')ᵀ`, and `D = R' P'`.
- **C3 (`tvDist`, `dNC` $d_{\mathrm{NC}}(C)$):** `C.tvDist D = max_{j, x} (1/2) ∑_k |C_{(k,x), j} - D_{(k,x), j}|`, and `C.dNC = sInf {C.tvDist D | D ∈ C.NoncontextualClass}`.
- **C4 (`Fragment`, `fragment` $C_F$):** Injective selections `selP : Fin kP ↪ Fin C.nP` (`kP ≥ 1`) and `selM : Fin kM ↪ Fin C.nM` (`kM ≥ 1`), retaining all outcomes of each selected measurement.
- **C5 (`IsQuantumRealisable`):** Finite-dimensional density operators `ρ_j` and POVM effects `E_{k|x}` obeying `ker C` and `ker Cᵀ` as exact operator identities and reproducing `C` via the Born rule.
- **C6 (`IsExtremalDistinct`):** Distinct preparation columns, no preparation column a convex combination of the remaining columns, no two distinct measurements with identical rows even up to any outcome bijection, and no effect row a convex combination of the remaining rows (Assumption 3 of `arXiv:2512.10000`).

## Targets and Controls

### P43-T1 — Pure Math: Rademacher Hoeffding, Sphere Net, and Matrix Bipolar Duality (`Contextuality/Math/RademacherHoeffding.lean`)
Pure mathematics (zero COPE/contextuality/quantum imports):
1. `cosh_le_exp_half_sq`: `Real.cosh x ≤ Real.exp (x ^ 2 / 2)` for all `x : ℝ`.
2. `rademacher_mgf_le` and `rademacher_tail_bound`: for uniform `ε : Fin d → Bool` (`sign ε i = ±1`) and `u : Fin d → ℝ` with `∑ i, (u i)^2 ≤ 1`, the fraction of `ε` with `|∑ i, u i * sign ε i| ≥ t` is at most `2 * Real.exp (-t^2 / 2)`.
3. `trace_eq_rademacher_avg`: for every `M : Matrix (Fin d) (Fin d) ℝ`, `M.trace = (2 ^ d : ℝ)⁻¹ * ∑ ε, ∑ i, ∑ j, sign ε i * M i j * sign ε j`.
4. `rademacher_trace_bound`: given `d ≥ 2`, `s > 0`, `n ≥ 1` unit vectors `v : Fin n → (Fin d → ℝ)`, `m ≥ 1` unit vectors `a : Fin m → (Fin d → ℝ)`, and `M : Matrix (Fin d) (Fin d) ℝ` mapping `Q_F = {w | ∀ x, |a_x · w| ≤ 1}` into `P̃_F = conv{± s v_j}`, we have
   `M.trace ≤ 2 * s * Real.sqrt (Real.log (4 * d^2 * n) * Real.log (4 * d^2 * m)) + s / d`.
5. `exists_sphere_quarter_net_with_basis`: for every `d ≥ 1`, there exist nonempty finite `P_pts : Fin nP → (Fin d → ℝ)` and `M_pts : Fin nM → (Fin d → ℝ)` of unit vectors (`‖·‖₂ = 1`) such that:
   - `P_pts` is injective and contains all `± e_i`,
   - `M_pts` contains all `e_i` and has no equal or antipodal pair (`x ≠ x' → M_pts x ≠ M_pts x' ∧ M_pts x ≠ -M_pts x'`),
   - for every unit vector `u` (`‖u‖₂ = 1`), there exist `j` with `‖u - P_pts j‖₂ ≤ 1/4` and `x` with `‖u - M_pts x‖₂ ≤ 1/4 ∨ ‖u + M_pts x‖₂ ≤ 1/4`.
6. `id_mem_convexHull_outer_of_trace_le`: if `P̃_F = conv{± s v_j}` (with `v_j` linearly spanning `ℝ^d`, `s > 0`) and `Q_F = {w | ∀ x, |a_x · w| ≤ 1}` (with `a_x` linearly spanning `ℝ^d`), and every `M : Matrix (Fin d) (Fin d) ℝ` with `M(Q_F) ⊆ P̃_F` satisfies `M.trace ≤ 1`, then `1 : Matrix (Fin d) (Fin d) ℝ` belongs to `convexHull ℝ {Matrix.of (fun i j => w i * u j) | w ∈ Q_F ∧ u ∈ polar P̃_F}`.

*Controls for P43-T1:*
- `control_rademacher_trace_d2`: explicit `2 × 2` matrix trace equals Rademacher average.
- `control_rademacher_tail_d2`: explicit `d = 2` Hoeffding tail check on `(1/√2, 1/√2)`.

### P43-T2 — Sphere COPE Construction, Rank Criterion, and Global Distance Lower Bound (`Contextuality/Problem43/T2_SphereCOPE.lean`)
1. Basic COPE lemmas: `noncontextualClass_nonempty`, `dNC_nonneg`, `dNC_eq_zero_of_mem`, `tvDist_binary_eq`, `noncontextualClass_eq_scenario_noncontextualSet` (bridge to `ContextualityScenario.NoncontextualSet`).
2. `sphericalCOPE`: given unit vectors `v : Fin nP → (Fin d → ℝ)`, `a : Fin nM → (Fin d → ℝ)` (`nP, nM ≥ 1`), and `s ∈ (0, 1]`, constructs the binary-outcome COPE matrix `C_{(k,x), j} = (1 + (-1)^k s (a_x · v_j)) / 2`.
3. `sphericalCOPE_rank_eq_succ`: if `v` affinely spans `ℝ^d` and `a` linearly spans `ℝ^d` (and `s ≠ 0`), then `(sphericalCOPE v a s).rank = d + 1`.
4. `sphericalCOPE_fragment_rank_iff`: for any fragment `F` of `sphericalCOPE v a s` (`s ≠ 0`), `(C.fragment F).rank = d + 1` iff `{s • v (F.selP j)}` affinely spans `ℝ^d` and `{a (F.selM x)}` linearly spans `ℝ^d` (and in particular `{v (F.selP j)}` spans `ℝ^d` linearly).
5. `sphericalCOPE_dNC_lower`: when `v, a` come from a `(1/4)`-net with basis (`exists_sphere_quarter_net_with_basis`) and `0 < s ≤ 1`, every `D ∈ C.NoncontextualClass` has `C.tvDist D ≥ s / 2 - 512 / (961 * d)`, hence `C.dNC ≥ s / 2 - 512 / (961 * d)` (and `> s / 3` whenever `4 / d ≤ s`).

*Controls for P43-T2:*
- `control_tomographic_core_noncontextual`: any COPE matrix with `C.rank = C.nP` satisfies `C.entry ∈ C.NoncontextualClass` and `C.dNC = 0`.
- `control_distinct_sphericalCOPE`, `sphericalCOPE_isExtremalDistinct`, `sphericalCOPE_entry_mem_Icc`: when `v` is injective and `a` has no equal/antipodal pairs (`0 < s ≤ 1`), `sphericalCOPE v a s` satisfies `C.IsExtremalDistinct`, and for `s ≤ 1/2` has every entry in `[1/4, 3/4]`.

### P43-T3 — Small-Fragment Noncontextuality and Main Refutation Theorem (`Contextuality/Problem43/T3_FragmentNoncontextual.lean`)
Depends on P43-T1, P43-T2, and P43-T4:
1. `fragment_mem_noncontextualClass_of_id_mem_convexHull`: if `F` is a rank-`(d+1)` fragment of `sphericalCOPE v a s` (`s > 0`) and `1 ∈ convexHull ℝ {w uᵀ | w ∈ Q_F ∧ u ∈ polar P̃_F}`, then `(C.fragment F).entry ∈ (C.fragment F).NoncontextualClass` and `(C.fragment F).dNC = 0`.
2. `sphericalCOPE_small_fragment_noncontextual`: combining P43-T1 and P43-T2, if `d ≥ 2`, `0 < s ≤ 1`, `F` has `(C.fragment F).rank = d + 1`, and `2 * s * √(log(4 d² kP) * log(4 d² kM)) + s / d < 1`, then `(C.fragment F).dNC = 0`.
3. `problem43_parametric_gap`: for every `d ≥ 8` and `s ∈ [4 / d, 1 / 2]`, there exists a finite, quantum-realisable, extremal-distinct COPE matrix `C` with entries in `[1/4, 3/4]`, `C.rank = d + 1`, `C.dNC ≥ s / 2 - 512 / (961 * d) > s / 3`, such that every rank-`(d+1)` fragment `F` obeying `2 * s * √(log(4 d² kP) * log(4 d² kM)) + s / d < 1` has `(C.fragment F).dNC = 0`.
4. `problem43_exponential_lower_bound`: setting `s = 4 / d` (`d ≥ 8`, `r = d + 1`, `δ = 1 / d`, so `r = δ⁻¹ + 1`), `C` is quantum-realisable, extremal-distinct, has entries in `[1/4, 3/4]`, `C.rank = d + 1`, `C.dNC ≥ 1 / d`, and every rank-`(d+1)` fragment `F` with `(C.fragment F).dNC > 0` satisfies `max (F.kP : ℝ) (F.kM : ℝ) ≥ (1 / (4 * d^2)) * Real.exp ((d - 4 / d) / 8)` (`exp(Ω(δ⁻¹))` along `r = δ⁻¹ + 1`; quantitatively nontrivial beyond `d + 1` for `d ≥ 128`).
5. **`main_theorem_problem43`:** For every bivariate polynomial `q : MvPolynomial (Fin 2) ℝ`, there exists a finite, quantum-realisable, extremal-distinct COPE matrix `C` (with entries in `[1/4, 3/4]`) with `r = C.rank`, `δ > 0`, `C.dNC ≥ δ`, such that every fragment `F : C.Fragment` satisfying `(F.kP : ℝ) ≤ MvPolynomial.eval ![ (r : ℝ), δ⁻¹ ] q`, `(F.kM : ℝ) ≤ MvPolynomial.eval ![ (r : ℝ), δ⁻¹ ] q`, and `(C.fragment F).rank = r` has `(C.fragment F).dNC = 0` (and hence `(C.fragment F).dNC < δ / 2`).
6. **End-to-End Strict-Fragment Control (`control_rational_d4_via_small_fragment_theorem`):** Embeds `rationalD4COPE` (`d = 4, s = 1/20`, 6-prep/6-meas, `12 × 6` matrix) as a strict fragment of a 7-prep/7-meas (`14 × 7`) rank-5 `sphericalCOPE` parent and derives `(C_F).entry ∈ NoncontextualClass` and `(C_F).dNC = 0` directly via `sphericalCOPE_small_fragment_noncontextual`.

### P43-T4 — Quantum Realisability (Clifford Spinors) and Concrete Controls (`Contextuality/Problem43/T4_QuantumAndControls.lean`)
1. `exists_clifford_anticommuting`: for every `k ≥ 1`, constructs `2 * k + 1` anticommuting Hermitian unitary traceless matrices in `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ` via Jordan–Wigner Kronecker products with Pauli `X, Y, Z`.
2. `clifford_quantum_realisable` (re-exported as `sphericalCOPE_isQuantumRealisable` in T3): for any `d ≥ 1`, unit vectors `v, a` with full rank `d+1` (`s ∈ (0, 1]`), `sphericalCOPE v a s` satisfies `COPEMatrix.IsQuantumRealisable` in dimension `2 ^ max 1 (d / 2)`.
3. **Control 1 (`rational_d4_fragment_control`):** Standalone explicit-factorisation control for the exact rational `d = 4, nP = 6, nM = 6, s = 1/20` COPE matrix on `S³`, proved directly via an explicit 16-element Rademacher factorisation to have `rank = 5`, `C ∈ NoncontextualClass`, `dNC = 0`, and `IsQuantumRealisable`.
4. **Control 2 (`chsh_square_contextual_control`):** Explicit 4-preparation, 2-binary-measurement COPE matrix (`r = 3`) with `dNC > 0` (confirming `dNC` genuinely certifies contextuality and is not vacuously 0).
5. **Control 3 (`qubit_clifford_d3_control`):** Explicit `d = 3` Clifford spinors equal the `2 × 2` Pauli matrices `σ_x, σ_y, σ_z` and yield exact Bloch-ball Born probabilities.
