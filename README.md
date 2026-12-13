# AutoContexts — Lean 4 Formalisation of OpenContexts Problem #36

Formalises in Lean 4 + Mathlib (`v4.36.0`) our complete resolution of [OpenContexts Problem #36](https://www.open-contexts.com/problems/which-scenarios-do-not-admit-contextuality-at-all) (*Which scenarios do not admit contextuality at all?*):

- **Theorem 1 (`main_theorem_problem36`, `main_theorem_problem36_general`):** For every finite prepare-and-measure contextuality scenario $\mathbb{S}$,
  $$\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) = \mathcal{NC}(\mathbb{S}),$$
  and the following are equivalent:
  $$\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) = \mathcal{C}(\mathbb{S}) \iff \mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S}) \iff \mathcal{Q}_\infty(\mathbb{S}) = \mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) \iff \mathcal{Q}(\mathbb{S}) = \mathcal{NC}(\mathbb{S}) \iff \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) \iff \Xi_M = \emptyset \lor \Sigma_P\text{ is a simplex} \lor \Xi_M\text{ is a simplex}.$$
  Whenever $\Xi_M \neq \emptyset$ and neither $\Sigma_P$ nor $\Xi_M$ is a simplex, `non_simplex_implies_real_qubit_linear_witness` (and `non_simplex_implies_real_qubit_linear_witness_measurable`) exports an explicit linear noncontextuality inequality valid on every finite or measurable noncontextual model and strictly violated by a single-qubit behaviour realised with real symmetric $2 \times 2$ density operators and POVM effects obeying all operational equivalences as exact operator identities.
- **Theorem 2 (`nc_eq_operational_iff_direct_criterion`, `quantumArb_eq_measurableNC_iff_direct_criterion`, `T4_DirectCriterion.lean`):** Direct algebraic characterisation of the three conditions in terms of $(\mathcal{E}_P, \mathcal{E}_M)$, including the null-effect quotient and parent-measurement post-processing equivalence.

### Audit scope & verification
- `./scripts/check.sh` verifies zero `sorry`/forbidden constructs, strict 3-layer separation (`Math/` ← `Scenario/` ← `Results/`), a clean `lake build`, and that all **85 audited theorems** in `scripts/Audit.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- Load-bearing definition surface for human audit (~274 lines total):
  - `Contextuality/Scenario/Defs.lean` (126 lines) — finite-dimensional $\mathcal{Q}(\mathbb{S})$ and finite-$\Lambda$ $\mathcal{NC}(\mathbb{S})$
  - `Contextuality/Scenario/Extensions.lean` (62 lines) — arbitrary-dimensional Hilbert spaces $\mathcal{Q}_\infty(\mathbb{S})$ and arbitrary measurable ontic spaces $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S})$
  - `Contextuality/Math/PolytopeDefs.lean` (49 lines)
  - `Contextuality/Results/T4_DirectCriterion.lean:375–405` (effect-space definitions)
  - `Contextuality/Math/PolytopeFaces.lean:790–796` (`IsPolytopeFace`, `minimalFace`)
- Lean covers arbitrary (including infinite-dimensional, possibly non-separable) Hilbert spaces $\mathcal{Q}_\infty(\mathbb{S})$ with basis-independent trace (`trace_comp_basis_independent`), arbitrary measurable ontic spaces $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S})$ (proving `measurableNC_eq_nc : S.MeasurableNoncontextualSet = S.NoncontextualSet`), and arbitrary real linear effect equivalences (including inconsistent $\mathcal{E}_M$ giving $\Xi_M = \emptyset$). Only the polynomial-time LP complexity remark (`source/proof.md` §6.3) remains unformalised.
- Authorship & review: proof and Lean formalisation written by Gemini 4 Neon; initial formalisation (`2b92d52`) adversarially reviewed by Claude Opus 5.5 (13 Dec 2026); infinite-dimensional & measurable extensions audited by an independent 3-role judge. See `DESIGN.md`, `AGENTS.md`, and `source/proof.md`.
