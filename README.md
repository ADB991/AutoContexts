# AutoContexts — Lean 4 Formalisation of OpenContexts Problem #36

[OpenContexts](https://www.open-contexts.com/) is an open-problem registry for quantum contextuality and generalised probabilistic theories, tracking concrete mathematical questions about operational equivalences, noncontextual ontological models, and quantum realisability. Each problem states precise definitions and invites verified solutions with explicit attribution. This repository contains a complete, machine-checked Lean 4 + Mathlib (`v4.36.0`) resolution of [OpenContexts Problem #36 (*Which scenarios do not admit contextuality at all?*)](https://www.open-contexts.com/problems/which-scenarios-do-not-admit-contextuality-at-all), posed by Emmanuel Zambrini Cruzeiro (29 Nov 2026).

---

## Problem Statement

A finite prepare-and-measure contextuality scenario $`\mathbb{S} = (P, M, \mathcal{E}_P, \mathcal{E}_M)`$ consists of $`n_P \ge 1`$ preparations $`P_1, \dots, P_{n_P}`$, $`n_M \ge 1`$ measurements $`M_1, \dots, M_{n_M}`$ with $`o_y \ge 1`$ outcomes each ($`N_E := \sum_{y=1}^{n_M} o_y`$), and finite sets $`\mathcal{E}_P, \mathcal{E}_M`$ of linear operational equivalences among preparations ($`\sum_{x=1}^{n_P} d_x P_x \simeq 0`$ with $`\sum_x d_x = 0`$) and among measurement effects ($`\sum_{y,b} c_{b,y} [b \mid y] \simeq 0`$).

Associated to $`\mathbb{S}`$ are the following sets of behaviours $`p(b \mid x, y)`$:

- **Operational behaviours** $`\mathcal{C}(\mathbb{S})`$: all $`p(b \mid x, y) \ge 0`$ satisfying $`\sum_{b=1}^{o_y} p(b \mid x, y) = 1`$ and all operational equivalences in $`\mathcal{E}_P`$ and $`\mathcal{E}_M`$.
- **Noncontextual behaviours** $`\mathcal{NC}(\mathbb{S})`$ and $`\mathcal{NC}_{\mathrm{meas}}(\mathbb{S})`$: behaviours admitting a generalised-noncontextual ontological model on a finite ontic space $`\Lambda`$, or more generally on an arbitrary measurable ontic space $`(\Lambda, \Sigma)`$ with probability measures $`\mu_x`$ and measurable response functions $`\xi(\cdot, e)`$ respecting $`\mathcal{E}_P`$ and $`\mathcal{E}_M`$.
- **Quantum behaviours** $`\mathcal{Q}(\mathbb{S})`$, $`\mathcal{Q}_\infty(\mathbb{S})`$, and $`\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})`$: behaviours realised by density operators $`\{\rho_x\}`$ and POVMs $`\{E_{b|y}\}`$ obeying $`\mathcal{E}_P`$ and $`\mathcal{E}_M`$ as exact operator identities, over arbitrary finite-dimensional Hilbert spaces ($`\mathcal{Q}`$), arbitrary — possibly infinite-dimensional or non-separable — complex Hilbert spaces ($`\mathcal{Q}_\infty`$), or a single qubit $`\mathcal{H} = \mathbb{C}^2`$ ($`\mathcal{Q}_{\mathbb{C}^2}`$).

**Questions (OpenContexts #36):**
1. Characterise the operational equivalence structures $`(\mathcal{E}_P, \mathcal{E}_M)`$ for which every operational behaviour is noncontextual, i.e., $`\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})`$.
2. Decide whether every remaining scenario (where $`\mathcal{NC}(\mathbb{S}) \neq \mathcal{C}(\mathbb{S})`$) admits a quantum contextual behaviour, i.e., whether $`\mathcal{Q}(\mathbb{S}) \not\subseteq \mathcal{NC}(\mathbb{S})`$.

---

## Main Results

Write $`V_P := \mathrm{span}\{d : d \in \mathcal{E}_P\} \subseteq \mathbb{R}^{n_P}`$ with $`r_P := \dim(V_P)`$, and let $`\pi_P : \mathbb{R}^{n_P} \to \mathbb{R}^{n_P}/V_P`$ be the quotient map with $`p_x := \pi_P(e_x)`$. Associate two compact convex polytopes to $`\mathbb{S}`$:

```math
\Sigma_P := \mathrm{conv}\{p_1, \dots, p_{n_P}\} \subseteq \mathbb{R}^{n_P}/V_P,
```

```math
\Xi_M := \left\{ \xi \in \mathbb{R}_{\ge 0}^{N_E} \;\Big|\; \forall y \in \{1, \dots, n_M\},\ \sum_{b=1}^{o_y} \xi(b \mid y) = 1,\ \text{and}\ \forall c \in \mathcal{E}_M,\ \sum_{y,b} c_{b,y}\,\xi(b \mid y) = 0 \right\}.
```

### Theorem 1 — Complete Resolution of OpenContexts Problem #36
*(Formalised as `measurableNC_eq_nc`, `main_theorem_problem36`, `main_theorem_problem36_general`, and `non_simplex_implies_real_qubit_linear_witness_measurable`.)*

For every finite prepare-and-measure contextuality scenario $`\mathbb{S}`$, arbitrary measurable ontic spaces yield no additional noncontextual behaviours beyond finite ontic spaces,

```math
\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) = \mathcal{NC}(\mathbb{S}),
```

and the following six conditions are equivalent:

1. $`\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) = \mathcal{C}(\mathbb{S})`$ (no operational contextuality against arbitrary measurable ontic spaces);
2. $`\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})`$ (no operational contextuality against finite ontic spaces);
3. $`\mathcal{Q}_\infty(\mathbb{S}) = \mathcal{NC}_{\mathrm{meas}}(\mathbb{S})`$ (no quantum contextuality in any Hilbert space dimension);
4. $`\mathcal{Q}(\mathbb{S}) = \mathcal{NC}(\mathbb{S})`$ (no finite-dimensional quantum contextuality);
5. $`\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{NC}_{\mathrm{meas}}(\mathbb{S})`$ (no single-qubit contextuality);
6. $`\Xi_M = \emptyset`$, or $`\Sigma_P`$ is a geometric simplex, or $`\Xi_M`$ is a geometric simplex.

In particular, whenever $`\Xi_M \neq \emptyset`$ and neither $`\Sigma_P`$ nor $`\Xi_M`$ is a simplex, there exists an explicit linear noncontextuality inequality

```math
\sum_{x,e} c_{x,e}\,p(e \mid x) \le b \qquad \forall p \in \mathcal{NC}_{\mathrm{meas}}(\mathbb{S})
```

strictly violated by a single-qubit behaviour $`p \in \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})`$ realised with **real symmetric** $`2 \times 2`$ density operators and POVM effects obeying $`\mathcal{E}_P`$ and $`\mathcal{E}_M`$ as exact operator identities.

### Theorem 2 — Direct Algebraic Criterion in Terms of $`(\mathcal{E}_P, \mathcal{E}_M)`$
*(Formalised as `sigmaP_isSimplex_iff`, `xiM_eq_empty_iff`, `xiM_isSimplex_iff`, `xiM_isSimplex_iff_parent_measurement`, `nc_eq_operational_iff_direct_criterion`, and `quantumArb_eq_measurableNC_iff_direct_criterion`.)*

Let $`W_M \subseteq \mathbb{R}^{N_E}`$ be the subspace spanned by $`\mathcal{E}_M`$ together with the normalisation differences $`\sum_b e_{b,y} - \sum_b e_{b,1}`$ ($`y = 2, \dots, n_M`$). Define the null effects $`Z := \{(b,y) : \exists w \in W_M \cap \mathbb{R}_{\ge 0}^{N_E},\ w_{b,y} > 0\}`$, the operational effect space $`V_{\mathrm{eff}} := \mathbb{R}^{N_E} / (W_M + \mathrm{span}\{e_{b,y} : (b,y) \in Z\})`$ of dimension $`k_M := \dim(V_{\mathrm{eff}})`$, and effect classes $`[b \mid y] \in V_{\mathrm{eff}}`$. Then:

1. $`\Sigma_P`$ **is a simplex** if and only if there exists a subset $`B_P \subseteq \{1, \dots, n_P\}`$ of size $`n_P - r_P`$ such that every $`P_x`$ ($`x \notin B_P`$) is operationally equivalent modulo $`\mathcal{E}_P`$ to a convex mixture of $`\{P_i : i \in B_P\}`$.
2. $`\Xi_M = \emptyset`$ if and only if $`W_M`$ contains an entrywise strictly positive vector $`w \in \mathbb{R}_{>0}^{N_E}`$ (equivalently $`k_M = 0`$).
3. $`\Xi_M`$ **is a nonempty simplex** if and only if $`k_M \ge 1`$ and there exist $`k_M`$ active effects $`(b_1, y_1), \dots, (b_{k_M}, y_{k_M}) \notin Z`$ whose classes form a basis of $`V_{\mathrm{eff}}`$ and generate every effect $`[b \mid y]`$ nonnegatively — equivalently, all measurements $`M_y`$ are classical stochastic post-processings of a single $`k_M`$-outcome parent measurement.

### Lemma 1 — Antipodal Non-Face Lemma
*(Formalised as `antipodal_nonface_geometric` and `antipodal_nonface_lemma` in `Contextuality/Math/AntipodalNonFace.lean`.)*

For every $`d`$-dimensional convex polytope $`P \subset \mathbb{R}^d`$ ($`d \ge 2`$) that is not a $`d`$-simplex, there exists a nonconstant affine functional $`X : P \to [-1, 1]`$ with $`\min_P X = -1`$ and $`\max_P X = +1`$ such that the minimal face $`G`$ of $`P`$ containing $`F_- := P \cap \{X = -1\}`$ and $`F_+ := P \cap \{X = +1\}`$ satisfies

```math
G \not\subseteq \mathrm{aff}(F_- \cup F_+).
```

Applying Lemma 1 to both $`\Sigma_P`$ and $`\Xi_M`$ constructs an affine factorisation $`\Sigma_P \xrightarrow{\alpha} D_2 \xrightarrow{\beta_\tau} \Xi_M`$ through the real-qubit Bloch disk $`D_2`$ whose linear noncontextuality witness scales as $`\delta c \eta_1 \sqrt{\tau} - C \tau > 0`$ for small $`\tau > 0`$.

---

## Repository Structure

The Lean codebase (~9,950 lines across 12 modules) enforces a strict 3-layer dependency order (`Math/` ← `Scenario/` ← `Results/`), checked mechanically by `scripts/check.sh`. The diagram below shows the exact Lean module dependencies leading to Theorem 1 (`main_theorem_problem36` and `main_theorem_problem36_general`):

```mermaid
flowchart TD
    subgraph L1["Layer 1: Contextuality/Math/"]
        PDefs["PolytopeDefs.lean (49 ll., Audit)<br/>IsVPolytope, IsGeometricSimplex, unitDisk"]
        PFaces["PolytopeFaces.lean (1,607 ll.)<br/>Minkowski–Weyl duality, faces, diamond property"]
        Antipodal["AntipodalNonFace.lean (1,676 ll.)<br/>Lemma 1 (antipodal_nonface_lemma)"]
        PDefs --> PFaces --> Antipodal
    end

    subgraph L2["Layer 2: Contextuality/Scenario/ (Human Audit Layer)"]
        Defs["Defs.lean (126 ll., Audit)<br/>ContextualityScenario, C, NC, Q, Qubit, SigmaP, XiM"]
        Ext["Extensions.lean (64 ll., Audit)<br/>MeasurableNoncontextualSet, QuantumSetArbDim"]
        Defs --> Ext
    end

    subgraph L3["Layer 3: Contextuality/Results/"]
        T1["T1_AffineQubit.lean (1,005 ll.)<br/>Affine/simplex factors & real-qubit D₂ embedding"]
        T4["T4_DirectCriterion.lean (1,757 ll.)<br/>Theorem 2 (B_P, W_M, null effects Z, parent POVM)"]
        T5["T5_Controls.lean (928 ll.)<br/>Asymmetric controls (1/36, 3/625, empty XiM)"]
        T3["T3_MainTheorem.lean (1,051 ll.)<br/>Theorem 1 (finite): main_theorem_problem36 & linear witness"]
        T6a["T6a_MeasurableOntic.lean (838 ll.)<br/>NC_meas = NC + [0,1] Lebesgue control"]
        T6b["T6b_InfiniteHilbert.lean (756 ll.)<br/>Basis-independent Q_∞ + l²(N) control"]
        T6["T6_GeneralTheorem.lean (79 ll.)<br/>Theorem 1 (general 6-way): main_theorem_problem36_general"]

        T4 --> T5
        T1 --> T3
        T4 --> T3
        T3 --> T6a --> T6
        T3 --> T6b --> T6
    end

    PDefs --> Defs
    Defs --> T1
    Defs --> T4
    Antipodal --> T3
    Ext --> T6a
    Ext --> T6b

    classDef audit fill:#fff3e0,stroke:#e65100,stroke-width:2px,color:#111;
    classDef main fill:#e0f2f1,stroke:#00695c,stroke-width:2.5px,color:#111;
    class PDefs,Defs,Ext audit;
    class T3,T6 main;
```

| Path | Lines | Role |
|---|---:|---|
| `Contextuality/Math/PolytopeDefs.lean` | 49 | **Audit layer:** `IsVPolytope`, `IsGeometricSimplex`, `unitDisk` |
| `Contextuality/Math/PolytopeFaces.lean` | 1,607 | Minkowski–Weyl duality over $`\mathbb{R}`$, irredundant H-reps, faces (`IsPolytopeFace`, `minimalFace`), diamond property |
| `Contextuality/Math/AntipodalNonFace.lean` | 1,676 | Lemma 1 (`antipodal_nonface_geometric`, `antipodal_nonface_lemma`) + triangle/square/thin-trapezoid controls |
| `Contextuality/Scenario/Defs.lean` | 126 | **Audit layer:** `ContextualityScenario`, `OperationalSet`, `NoncontextualSet`, `QuantumSet`, `QubitSet`, `SigmaP`, `XiM` |
| `Contextuality/Scenario/Extensions.lean` | 64 | **Audit layer:** `MeasurableNoncontextualSet` ($`\mathcal{NC}_{\mathrm{meas}}`$) and `QuantumSetArbDim` ($`\mathcal{Q}_\infty`$) |
| `Contextuality/Results/T1_AffineQubit.lean` | 1,005 | Inclusions, affine-map & simplex-factorisation equivalences, real-qubit disk embedding (`disk_factor_mem_real_qubit`) |
| `Contextuality/Results/T3_MainTheorem.lean` | 1,051 | Polytopality of $`\Sigma_P, \Xi_M`$, explicit real-qubit linear NC witness, Theorem 1 (`main_theorem_problem36`), combined Theorems 1+2 |
| `Contextuality/Results/T4_DirectCriterion.lean` | 1,757 | Theorem 2 effect-space definitions (lines 375–405) and algebraic criteria (`sigmaP_isSimplex_iff`, `xiM_eq_empty_iff`, `xiM_isSimplex_iff`, parent measurement) |
| `Contextuality/Results/T5_Controls.lean` | 928 | Concrete end-to-end scenario controls (no-equiv, $`\le 3`$ preps, empty $`\Xi_M`$, 3D bipyramid $`1/36`$ violation, asymmetric 4-prep $`3/625`$ violation) |
| `Contextuality/Results/T6a_MeasurableOntic.lean` | 838 | `measurableNC_eq_nc` ($`\mathcal{NC}_{\mathrm{meas}} = \mathcal{NC}`$), linear witness transfer, uncountable $`[0,1]`$ Lebesgue control |
| `Contextuality/Results/T6b_InfiniteHilbert.lean` | 756 | Basis-independent infinite-dim Born-rule trace (`CFC.sqrt`, Parseval, Fubini), $`\mathcal{Q} \subseteq \mathcal{Q}_\infty \subseteq \mathcal{C}`$, injective infinite-rank $`\ell^2(\mathbb{N})`$ control |
| `Contextuality/Results/T6_GeneralTheorem.lean` | 79 | Combined 6-way `main_theorem_problem36_general` and `quantumArb_eq_measurableNC_iff_direct_criterion` |
| `paper/main.tex` | — | Self-contained LaTeX manuscript (*Autoresearched Solution to Open Contexts problem #36*, with Methods & formal verification statement) |
| `source/proof.md` | 259 | Full mathematical writeup in Markdown + LaTeX math (Lemma 1, Theorems 1–2, extensions, and prior-work discussion) |
| `DESIGN.md` | 102 | Architectural spec, definition inventory, and targets/controls map |
| `scripts/check.sh`, `scripts/Audit.lean` | — | Build gate: forbidden constructs, 3-layer check, full `lake build`, hardened axiom audit of all 85 theorems |
| `scripts/verify_controls.py` | — | Independent exact-rational (`fractions`) numerical verification of the polytope and scenario controls |

---

## Audit Scope & Verification

- **Run verification:** `./scripts/check.sh` checks zero `sorry`/forbidden constructs, strict 3-layer separation, a clean `lake build` (0 warnings), and that all **85 audited theorems** in `scripts/Audit.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Human audit surface (~276 lines, 26 declarations total):**
  - Core Theorem 1 (`main_theorem_problem36_general` + linear real-qubit witness): **16 definitions** across `Defs.lean` (13), `Extensions.lean` (2), and `PolytopeDefs.lean` (`IsGeometricSimplex`; plus `IsVPolytope`, `unitDisk` = 18 total).
  - Theorem 2 direct algebraic criterion: **+6 definitions** in `T4_DirectCriterion.lean:375–405`.
  - Standalone Lemma 1 geometric statement: **+2 definitions** in `PolytopeFaces.lean:790–796`.
- **Scope:** Lean formalises the complete mathematical statement of Problem #36 without dimension or finiteness restrictions (arbitrary Hilbert spaces $`\mathcal{Q}_\infty`$, arbitrary measurable ontic spaces $`\mathcal{NC}_{\mathrm{meas}}`$, and arbitrary real linear effect equivalences). Only the polynomial-time LP complexity remark (`source/proof.md` §6.3) remains unformalised.
- **Authorship & review:** Proof and Lean formalisation written by Gemini 4 Neon; T1–T5 (`2b92d52`) adversarially reviewed by Claude Opus 5.5 (13 Dec 2026) with all 9 items fixed in `9a9ae47`; T6 extensions (`9debbe6`) audited by an independent 3-role judge. See `DESIGN.md`, `AGENTS.md`, and `source/proof.md`.
