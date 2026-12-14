# AGENTS.md — rules for every agent working on Contextuality

Contextuality (`ADB991/AutoContexts`) formalises, in Lean 4 with Mathlib, autoresearched resolutions of open problems from [OpenContexts](https://www.open-contexts.com/problems/) — currently **Problem #36** (*Which scenarios do not admit contextuality at all?*) and **Problem #43** (*Can robust contextuality always be certified from a small fragment of a COPE matrix?*). The owner is Andrea Di Biagio (GitHub `ADB991`). Each problem lives symmetrically in `Contextuality/Problem<N>/` (Lean proofs) and `problems/problem<N>/` (`DESIGN.md`, `proof.md`, `verify_controls.py`, `writeup/`). This file is the contract between orchestrator, provers, and independent judges; read it and `problems/problem<N>/DESIGN.md` before touching anything.

## toolchain

- Lean `v4.36.0` and Mathlib `v4.36.0`, pinned in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Do not change them. Never run `lake update` or `lake clean`.
- Build everything: `lake build`. Build one file: `lake build Contextuality.Scenario.Defs`.
- Find lemmas by grepping `.lake/packages/mathlib/Mathlib` (especially `Mathlib/Geometry/Convex/Cone/` and `Mathlib/Analysis/Convex/` and `Mathlib/LinearAlgebra/Matrix/PosDef.lean`), and with `exact?`, `apply?`, `rw?`. Check that a name exists before building a proof on it.
- Every file starts with:

  ```lean
  module

  public import ...

  /-! # Title: what the file defines and proves -/

  @[expose] public section

  namespace Contextuality
  ...
  end Contextuality
  ```

- New files are added to `Contextuality.lean` as `public import Contextuality.<Path>`. Each main theorem gets a `#print axioms` line in `scripts/Audit.lean`.

## layers

Three strictly ordered layers, enforced by `scripts/check.sh`:
1. `Contextuality/Math/` — pure convex geometry, polytopes, cones, probability, and linear algebra (no contextuality or quantum vocabulary). Never imports `Scenario/`, `Problem36/`, or `Problem43/`.
2. `Contextuality/Scenario/` — the short proof-free dictionary a physicist audits by reading: `Defs.lean` (`ContextualityScenario`, $\mathcal{C}(\mathbb{S})$, $\mathcal{NC}(\mathbb{S})$, $\mathcal{Q}(\mathbb{S})$, $\Sigma_P$, $\Xi_M$), `Extensions.lean` ($\mathcal{NC}_{\mathrm{meas}}$, $\mathcal{Q}_\infty$), and `COPEDefs.lean` (`COPEMatrix`, `NoncontextualClass`, `dNC`, `Fragment`, `IsQuantumRealisable`). Never imports `Problem36/` or `Problem43/`.
3. `Contextuality/Problem<N>/` (`Problem36/`, `Problem43/`, …) — problem-specific theorems and controls (independent of each other; never cross-import; enforced generically by `scripts/check.sh`). Paired with `problems/problem<N>/` for `DESIGN.md`, `proof.md`, `verify_controls.py`, and `writeup/`.

## working on a target

1. Work in an isolated git worktree created by `scripts/new-worktree.sh <branch-name>` (copy-on-write clone of `.lake`, so the first build takes seconds). Never edit files in the main checkout and never switch its branch.
2. Before writing proofs, state the exact Lean theorem signatures and proof route. Never weaken a target silently: if a target is false, needs an extra hypothesis, or has a subtle edge case, that is a finding — report it explicitly with the counterexample or reason.
3. Prove every control listed in `problems/problem<N>/DESIGN.md` for your target. Never adjust a control to fit a definition.
4. Before reporting done: run `scripts/check.sh` inside your worktree. It must exit 0 with zero `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or non-standard axioms (only `propext`, `Classical.choice`, `Quot.sound`).
5. Commit messages say what was proved. End each with one `Co-Authored-By:` line naming your model: Claude models use their harness's trailer, Gemini 4 Neon uses `Co-Authored-By: Gemini 4 Neon`, with no email. No trailer names Andrea; he is the author. If you open a pull request, its body's first line is `Written by: <model>` (all agents share one GitHub login, so this line is the only record of who wrote it).

## review (three-question panel)

Before merging any branch into `main`, independent judge(s) who did not write the branch check:
1. **Statement judge (blind):** reads only `problems/problem<N>/DESIGN.md` and `problems/problem<N>/proof.md`, writes the expected Lean statement, then compares against the branch for faithfulness and non-weakening.
2. **Vacuity and circularity judge:** builds the branch, runs `scripts/check.sh`, checks that hypotheses are satisfiable, no junk values (`x / 0 = 0`, empty sums, `Subsingleton` tricks) carry the conclusion, and no definition contains its own theorem's conclusion.
3. **Controls and conventions judge:** verifies every control is proved as stated, recomputes at least one control independently from the PR's definitions, checks docstrings and Mathlib naming conventions.

## style

- Namespace `Contextuality`. Mathlib conventions: `theorem snake_case`, `def camelCase`, `structure UpperCamelCase`.
- Every public definition and main theorem has a docstring stating the mathematics.
- Never shadow Mathlib namespaces under `Contextuality` (e.g. never define `Contextuality.Matrix.foo`).
