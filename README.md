# Contextuality — Lean 4 Formalisation of OpenContexts Problem #36

Formalises in Lean 4 + Mathlib (`v4.36.0`) the complete resolution of [OpenContexts Problem #36](https://www.open-contexts.com/problems/which-scenarios-do-not-admit-contextuality-at-all):

- **Theorem 1:** For any finite prepare-and-measure contextuality scenario $\mathbb{S}$,
  $$\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S}) \iff \mathcal{Q}(\mathbb{S}) = \mathcal{NC}(\mathbb{S}) \iff \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{NC}(\mathbb{S}) \iff \Xi_M = \emptyset \lor \Sigma_P\text{ is a simplex} \lor \Xi_M\text{ is a simplex}.$$
- **Theorem 2:** Direct algebraic characterisation of the three conditions in terms of $(\mathcal{E}_P, \mathcal{E}_M)$.

See `DESIGN.md` for target statements and controls, `AGENTS.md` for workflow and review rules, and `source/proof.md` for the full informal proof.
