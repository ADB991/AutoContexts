# Solution to OpenContexts Problem #36: Which Scenarios Do Not Admit Contextuality at All?

**Problem source:** [OpenContexts Problem #36](https://www.open-contexts.com/problems/which-scenarios-do-not-admit-contextuality-at-all) (posed by Emmanuel Zambrini Cruzeiro, 29 Nov 2026)

---

## 1. Main Results

Let $\mathbb{S} = (P, M, \mathcal{E}_P, \mathcal{E}_M)$ be a finite prepare-and-measure contextuality scenario with $n_P \ge 1$ preparations $P_1, \dots, P_{n_P}$, $n_M \ge 1$ measurements $M_1, \dots, M_{n_M}$ having $o_y \ge 1$ outcomes each ($N_E := \sum_{y=1}^{n_M} o_y$), and finite sets $\mathcal{E}_P, \mathcal{E}_M$ of operational equivalences among mixtures of preparations and among mixtures of effects. Denote by $\mathcal{C}(\mathbb{S})$, $\mathcal{Q}(\mathbb{S})$, and $\mathcal{NC}(\mathbb{S})$ the sets of operational-equivalence-respecting behaviors, quantum behaviors (in arbitrary Hilbert-space dimension, with operator-level equivalences), and generalized-noncontextual behaviors, respectively, and by $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S})$ the subset realizable on a single qubit ($\mathcal{H} = \mathbb{C}^2$).

Define the two polytopes associated with $\mathbb{S}$:
- **Preparation polytope $\Sigma_P$:** Write each preparation equivalence in $\mathcal{E}_P$ as $\sum_{x=1}^{n_P} d_x P_x \simeq 0$ (where $d = \alpha - \beta$ is the difference of two probability vectors on $[n_P]$, so $\sum_x d_x = 0$), and let $V_P := \operatorname{span}\{d : \sum_x d_x P_x \simeq 0 \in \mathcal{E}_P\} \subseteq \{v \in \mathbb{R}^{n_P} : \sum_x v_x = 0\}$. Let $\pi_P : \mathbb{R}^{n_P} \to \mathbb{R}^{n_P}/V_P$ be the quotient map and $p_x := \pi_P(e_x)$. Then $\Sigma_P := \pi_P(\Delta_{n_P}) = \operatorname{conv}\{p_1, \dots, p_{n_P}\}$ is a nonempty compact convex polytope of dimension $d_P := n_P - 1 - \dim(V_P)$.
- **Measurement response polytope $\Xi_M$:** Write each effect equivalence in $\mathcal{E}_M$ as $\sum_{y,b} c_{b,y} [b|y] \simeq 0$, and let
  $$
  \Xi_M := \left\{ \xi \in \mathbb{R}_{\ge 0}^{N_E} \;\middle|\; \forall y \in [n_M],\, \sum_{b=1}^{o_y} \xi(b|y) = 1,\ \text{and } \forall c \in \mathcal{E}_M,\, \sum_{y,b} c_{b,y} \xi(b|y) = 0 \right\}.
  $$

### Theorem 1 (Complete Resolution of Problem #36)
For every finite prepare-and-measure contextuality scenario $\mathbb{S} = (P, M, \mathcal{E}_P, \mathcal{E}_M)$, the following four conditions are equivalent:
1. $\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})$ ($\mathbb{S}$ admits no contextuality in any generalized probabilistic theory);
2. $\mathcal{Q}(\mathbb{S}) = \mathcal{NC}(\mathbb{S})$ ($\mathbb{S}$ admits no contextuality in quantum theory);
3. $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{NC}(\mathbb{S})$ ($\mathbb{S}$ admits no contextuality on a single qubit, or even a single real qubit);
4. $\Xi_M = \emptyset$, or $\Sigma_P$ is a simplex, or $\Xi_M$ is a simplex.

In particular:
- **Part 1:** $\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})$ if and only if $\Xi_M = \emptyset$, or $\Sigma_P$ is a simplex, or $\Xi_M$ is a simplex (explicitly reformulated in terms of $\mathcal{E}_P$ and $\mathcal{E}_M$ in Theorem 2 below).
- **Part 2:** **Yes** — every scenario with $\mathcal{NC}(\mathbb{S}) \neq \mathcal{C}(\mathbb{S})$ admits a quantum behavior outside $\mathcal{NC}(\mathbb{S})$. In fact, a **single qubit** ($\mathcal{H} = \mathbb{C}^2$, with real symmetric density operators and POVM elements) always suffices, and its contextuality is witnessed by an explicit linear noncontextuality inequality.

### Theorem 2 (Direct Criterion in Terms of $\mathcal{E}_P$ and $\mathcal{E}_M$)
Let $r_P := \dim(V_P)$, and let
$$
W_M := \operatorname{span}\!\left(\left\{ \sum_{b=1}^{o_y} e_{b,y} - \sum_{b=1}^{o_1} e_{b,1} \right\}_{y=2}^{n_M} \cup \{ c : c \in \mathcal{E}_M \}\right) \subseteq \mathbb{R}^{N_E}.
$$
Define the set of *null effects* $Z := \{(b,y) : \exists w \in W_M \cap \mathbb{R}_{\ge 0}^{N_E} \text{ with } w_{b,y} > 0\}$, and the operational effect space
$$
V_{\mathrm{eff}} := \mathbb{R}^{N_E} \big/ \bigl(W_M + \operatorname{span}\{e_{b,y} : (b,y) \in Z\}\bigr),
$$
writing $[b|y] \in V_{\mathrm{eff}}$ for the equivalence class of effect $(b,y)$ and $k_M := \dim(V_{\mathrm{eff}})$. Then:
1. **$\Sigma_P$ is a simplex** if and only if there exists a subset $B_P \subseteq [n_P]$ of size $|B_P| = n_P - r_P$ such that every preparation $P_x$ ($x \notin B_P$) is operationally equivalent via $\mathcal{E}_P$ to a convex mixture of $\{P_i : i \in B_P\}$, i.e., $V_P$ admits a basis of the form $\{ e_x - \sum_{i \in B_P} \lambda_{x,i} e_i \}_{x \notin B_P}$ with $\lambda_{x,i} \ge 0$ and $\sum_{i \in B_P} \lambda_{x,i} = 1$.
2. **$\Xi_M = \emptyset$** if and only if $W_M$ contains an entrywise strictly positive vector $w \in \mathbb{R}_{>0}^{N_E}$ (equivalently, $Z = [N_E]$, i.e., $k_M = 0$).
3. **$\Xi_M$ is a nonempty simplex** if and only if $k_M \ge 1$ and there exist $k_M$ active effects $(b_1, y_1), \dots, (b_{k_M}, y_{k_M}) \notin Z$ whose classes $[b_1|y_1], \dots, [b_{k_M}|y_{k_M}]$ form a basis of $V_{\mathrm{eff}}$ such that every effect $[b|y]$ is a nonnegative linear combination of them in $V_{\mathrm{eff}}$. Equivalently, rescaling these $k_M$ extreme effects so that they sum to the unit effect $u := \sum_b [b|1]$ produces a single $k_M$-outcome parent measurement of which every $M_y$ is a classical post-processing.

Hence $\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})$ (equivalently $\mathcal{Q}(\mathbb{S}) = \mathcal{NC}(\mathbb{S})$) if and only if at least one of conditions (1), (2), or (3) holds.

---

## 2. Preliminaries: Affine-Map Formulation and Real-Qubit Embedding

For a behavior $p = (p(b|x,y)) \in \mathcal{C}(\mathbb{S})$, write $p_x^{\mathrm{beh}} := (p(b|x,y))_{b,y} \in \Xi_M$. Because $\sum_x d_x p_x^{\mathrm{beh}} = 0$ for all $d \in V_P$, the map $e_x \mapsto p_x^{\mathrm{beh}}$ factors uniquely through an affine map $\Phi : \Sigma_P \to \Xi_M$ with $\Phi(p_x) = p_x^{\mathrm{beh}}$. Conversely, any affine map $\Phi : \Sigma_P \to \Xi_M$ defines $p(b|x,y) := \Phi(p_x)_{b,y} \in \mathcal{C}(\mathbb{S})$. Under this canonical bijection $\mathcal{C}(\mathbb{S}) \cong \operatorname{Aff}(\Sigma_P, \Xi_M)$:

- **Noncontextual behaviors:** $\Phi \in \mathcal{NC}(\mathbb{S})$ if and only if there exist a finite ontic space $\Lambda$, affine functions $\mu_\lambda : \Sigma_P \to [0, 1]$ with $\sum_{\lambda \in \Lambda} \mu_\lambda \equiv 1$, and points $\xi_\lambda \in \Xi_M$ such that $\Phi(s) = \sum_{\lambda \in \Lambda} \mu_\lambda(s)\,\xi_\lambda$ for all $s \in \Sigma_P$ (equivalently, $\Phi$ factors as $\Sigma_P \to \Delta_\Lambda \to \Xi_M$ through a simplex $\Delta_\Lambda$).
- **Single-qubit (rebit) behaviors:** Let $D_2 := \{(u, w) \in \mathbb{R}^2 : u^2 + w^2 \le 1\}$ be the closed unit disk. Suppose $\Phi = \beta \circ \alpha$ for affine maps $\alpha : \Sigma_P \to D_2$ and $\beta : D_2 \to \Xi_M$. Writing $\alpha(p_x) = (u_x, w_x) \in D_2$ and $\beta_{b,y}(u, w) = c_{b,y} + a_{b,y} u + b_{b,y} w$, define the real symmetric $2 \times 2$ operators on $\mathbb{C}^2$:
  $$
  \rho_x := \frac{1}{2}\bigl(\mathbb{I}_2 + u_x \sigma_x + w_x \sigma_z\bigr), \qquad E_{b|y} := c_{b,y} \mathbb{I}_2 + a_{b,y} \sigma_x + b_{b,y} \sigma_z.
  $$
  Then:
  1. Each $\rho_x$ has trace $1$ and eigenvalues $\frac{1}{2}(1 \pm \sqrt{u_x^2 + w_x^2}) \ge 0$, so $\rho_x \in \mathcal{D}(\mathbb{C}^2)$. For any $\sum_x d_x P_x \simeq 0 \in \mathcal{E}_P$, $\sum_x d_x = 0$ and affineness of $\alpha$ gives $\sum_x d_x u_x = \sum_x d_x w_x = 0$, so $\sum_x d_x \rho_x = 0$ as an exact operator identity.
  2. Since $\min_{(u,w) \in D_2}(c_{b,y} + a_{b,y} u + b_{b,y} w) = c_{b,y} - \sqrt{a_{b,y}^2 + b_{b,y}^2} \ge 0$, each $E_{b|y}$ has eigenvalues $c_{b,y} \pm \sqrt{a_{b,y}^2 + b_{b,y}^2} \ge 0$, so $E_{b|y} \succeq 0$. Because $\beta(u, w) \in \Xi_M$ for all $(u, w) \in D_2$, the affine identities $\sum_b \beta_{b,y}(u, w) \equiv 1$ and $\sum_{y,b} c_{b,y}^{(s)} \beta_{b,y}(u, w) \equiv 0$ hold identically in $(u, w)$, forcing their constant, $u$-, and $w$-coefficients to match; hence $\sum_b E_{b|y} = \mathbb{I}_2$ and $\sum_{y,b} c_{b,y}^{(s)} E_{b|y} = 0$ as exact operator identities.
  3. By direct trace computation, $\operatorname{Tr}(\rho_x E_{b|y}) = c_{b,y} + a_{b,y} u_x + b_{b,y} w_x = (\beta \circ \alpha)(p_x)_{b,y}$.

  Thus every map $\Phi : \Sigma_P \to \Xi_M$ factoring affinely through $D_2$ belongs to $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S})$.

---

## 3. The Antipodal Non-Face Lemma

The geometric core of our proof is the following elementary theorem about non-simplex polytopes in arbitrary dimension.

### Lemma 1 (Antipodal Non-Face Lemma)
Let $P \subset \mathbb{R}^d$ ($d \ge 2$) be a $d$-dimensional convex polytope that is **not** a $d$-simplex. Then there exists a nonconstant affine functional $X : P \to [-1, 1]$ with $\min_{s \in P} X(s) = -1$ and $\max_{s \in P} X(s) = +1$ such that, setting
$$
F_- := P \cap \{X = -1\}, \qquad F_+ := P \cap \{X = +1\},
$$
and letting $G$ be the minimal face of $P$ containing $F_- \cup F_+$, we have
$$
G \not\subseteq \operatorname{aff}(F_- \cup F_+).
$$

#### Proof
We proceed by induction on $d \ge 2$, working inside $\operatorname{aff}(P) = \mathbb{R}^d$. Choose any facet $H$ of $P$, defined by $H = P \cap \{n_0 \cdot x = b_0\}$ with $n_0 \cdot x \le b_0$ for all $x \in P$. Let $F_1, \dots, F_r$ be all facets of the $(d-1)$-polytope $H$ (equivalently, the ridges of $P$ contained in $H$). For each $i \in \{1, \dots, r\}$, let $H_i \neq H$ be the unique other facet of $P$ containing $F_i$, defined by $H_i = P \cap \{n_i \cdot x = b_i\}$ with $n_i \cdot x \le b_i$ for all $x \in P$.

We first establish two elementary facts about the neighboring facet hyperplanes $\operatorname{aff}(H_i) = \{n_i \cdot x = b_i\}$.

**Claim A.** *$\bigcap_{i=1}^r \operatorname{aff}(H_i)$ contains at most one point.*

*Proof of Claim A.* Pick $z \in \operatorname{relint}(H)$, so $n_0 \cdot z = b_0$ and $n_i \cdot z < b_i$ for all $i$. Since $H$ is a bounded $(d-1)$-polytope in $\operatorname{aff}(H)$ whose facets are $\{x \in \operatorname{aff}(H) : n_i \cdot x = b_i\}$, the restrictions of $n_1, \dots, n_r$ to $\operatorname{lin}(H) = \ker(n_0)$ positively span $\operatorname{lin}(H)^*$. Hence:
1. $\{n_0, n_1, \dots, n_r\}$ spans $(\mathbb{R}^d)^*$, and
2. there exist scalars $\lambda_1, \dots, \lambda_r > 0$ and $\mu \in \mathbb{R}$ such that $\sum_{i=1}^r \lambda_i n_i = \mu n_0$.

Suppose for contradiction that $p, q \in \bigcap_{i=1}^r \operatorname{aff}(H_i)$ with $p \neq q$, and set $v := p - q \neq 0$. Then $n_i \cdot v = 0$ for all $i = 1, \dots, r$. If $n_0 \cdot v = 0$, then $v \perp \{n_0, n_1, \dots, n_r\}$, forcing $v = 0$, a contradiction. Thus $n_0 \cdot v \neq 0$, so the line $p + \mathbb{R} v \subseteq \bigcap_{i=1}^r \operatorname{aff}(H_i)$ meets $\operatorname{aff}(H) = \{n_0 \cdot x = b_0\}$ at a point $x^*$. Then $x^* - z \in \ker(n_0)$, while $n_i \cdot (x^* - z) = b_i - n_i \cdot z > 0$ for every $i$. Taking the positive combination gives
$$
0 < \sum_{i=1}^r \lambda_i\, n_i \cdot (x^* - z) = \mu\, n_0 \cdot (x^* - z) = 0,
$$
a contradiction. This proves Claim A. $\blacksquare$

**Claim B.** *If there exists $v_0 \in P \setminus H$ with $v_0 \in \bigcap_{i=1}^r H_i$, then $P = \operatorname{conv}(H \cup \{v_0\})$.*

*Proof of Claim B.* With $z \in \operatorname{relint}(H)$ and $\sum_{i=1}^r \lambda_i n_i = \mu n_0$ ($\lambda_i > 0$) as in Claim A, we have $n_0 \cdot (v_0 - z) < 0$ (as $v_0 \in P \setminus H$) and $n_i \cdot (v_0 - z) = b_i - n_i \cdot z > 0$ for all $i$. Hence $\mu\, n_0 \cdot (v_0 - z) = \sum_i \lambda_i n_i \cdot (v_0 - z) > 0$, so $\mu < 0$.

Define $Q_0 := \{x \in \mathbb{R}^d : n_0 \cdot x \le b_0 \text{ and } n_i \cdot x \le b_i\ \forall i = 1, \dots, r\}$. Clearly $\operatorname{conv}(H \cup \{v_0\}) \subseteq P \subseteq Q_0$. Let $x \in Q_0$ be arbitrary. Since $n_i \cdot (x - v_0) \le b_i - b_i = 0$ for all $i$, we obtain
$$
\mu\, n_0 \cdot (x - v_0) = \sum_{i=1}^r \lambda_i\, n_i \cdot (x - v_0) \le 0,
$$
which implies $n_0 \cdot x \ge n_0 \cdot v_0$ because $\mu < 0$.
- If $n_0 \cdot x = n_0 \cdot v_0$, then $\sum_i \lambda_i n_i \cdot (x - v_0) = 0$ forces $n_i \cdot x = b_i$ for all $i$, so $x \in \bigcap_{i=1}^r \operatorname{aff}(H_i) = \{v_0\}$ by Claim A.
- If $n_0 \cdot x = b_0$, then $x \in H$.
- If $n_0 \cdot v_0 < n_0 \cdot x < b_0$, set $t := \frac{n_0 \cdot x - n_0 \cdot v_0}{b_0 - n_0 \cdot v_0} \in (0, 1)$ and $y := v_0 + \frac{1}{t}(x - v_0)$. Then $n_0 \cdot y = b_0$ and $n_i \cdot y = b_i + \frac{1}{t}(n_i \cdot x - b_i) \le b_i$ for all $i$, so $y \in H$ and $x = (1 - t)v_0 + t y \in \operatorname{conv}(H \cup \{v_0\})$.

Thus $Q_0 \subseteq \operatorname{conv}(H \cup \{v_0\})$, proving $P = \operatorname{conv}(H \cup \{v_0\})$. $\blacksquare$

Now let $E := \arg\min_{x \in P} (n_0 \cdot x)$, a nonempty face of $P$ disjoint from $H$. There are two cases.

**Case 1: There exists $i \in \{1, \dots, r\}$ such that $E \not\subseteq H_i$.**  
Set $c := n_0 + \varepsilon n_i$ for $\varepsilon > 0$ sufficiently small. Because $P$ has finitely many vertices:
- For $\varepsilon > 0$ small enough, $\arg\max_{x \in P}(c \cdot x) = \arg\max_{x \in H}(n_i \cdot x) = H \cap H_i = F_i$, and
- $\arg\min_{x \in P}(c \cdot x) = \arg\min_{x \in E}(n_i \cdot x) =: E_i \subseteq E$.

Since $H$ and $H_i$ are distinct facets meeting at the ridge $F_i$, $n_0$ and $n_i$ are linearly independent, so $\operatorname{lin}(F_i) = \ker(n_0) \cap \ker(n_i)$ has dimension $d - 2$. Both $n_0$ and $n_i$ are constant on $E_i$, hence $\operatorname{lin}(E_i) \subseteq \ker(n_0) \cap \ker(n_i) = \operatorname{lin}(F_i)$. Picking any $x_0 \in E_i$, we have $E_i \cup F_i \subseteq \operatorname{aff}(F_i \cup \{x_0\})$, so
$$
\dim \operatorname{aff}(E_i \cup F_i) \le \dim(F_i) + 1 = (d - 2) + 1 = d - 1 < d.
$$
Suppose for contradiction that the minimal face $G$ of $P$ containing $E_i \cup F_i$ satisfies $G \subseteq \operatorname{aff}(E_i \cup F_i)$. Then $\dim(G) \le d - 1$, so $G$ is a proper face of $P$ containing both the ridge $F_i$ and the nonempty set $E_i$ (which is disjoint from $H \supseteq F_i$). Thus $G$ strictly contains the $(d-2)$-face $F_i$, which forces $G$ to be one of the two facets $H$ or $H_i$ containing $F_i$. However:
- $E_i \subseteq E$ is disjoint from $H$, so $G \neq H$;
- $E \not\subseteq H_i$ implies $\min_{x \in E}(n_i \cdot x) < b_i$, so $E_i \cap H_i = \emptyset$, hence $G \neq H_i$.

Contradiction! Rescaling $c \cdot x$ affinely onto $[-1, 1]$ yields the desired functional $X$.

**Case 2: $E \subseteq H_i$ for all $i \in \{1, \dots, r\}$.**  
Then $E \subseteq \bigcap_{i=1}^r H_i$. By Claim A, $E = \{v_0\}$ for a single vertex $v_0 \in P \setminus H$, and by Claim B, $P = \operatorname{conv}(H \cup \{v_0\})$ is a pyramid over $H$.
- If $d = 2$, $H$ is a $1$-simplex (segment), so $P = \operatorname{conv}(H \cup \{v_0\})$ is a $2$-simplex (triangle), contradicting our assumption that $P$ is not a simplex. Hence Case 2 cannot occur for $d = 2$.
- If $d \ge 3$, then because $P$ is not a $d$-simplex, its base facet $H$ cannot be a $(d-1)$-simplex. By the induction hypothesis applied to the $(d-1)$-polytope $H$, there exists an affine functional $X_H : H \to [-1, 1]$ attaining $-1$ and $+1$ on $F_{H,-}, F_{H,+} \subset H$ whose minimal face $G_H \subseteq H$ satisfies $G_H \not\subseteq \operatorname{aff}(F_{H,-} \cup F_{H,+})$. Extend $X_H$ uniquely to an affine functional $X : \mathbb{R}^d \to \mathbb{R}$ by setting $X(v_0) := 0$. Because $P = \operatorname{conv}(H \cup \{v_0\})$ and $X(v_0) = 0 \in (-1, 1)$, we have $\min_P X = -1$, $\max_P X = +1$, $F_- = F_{H,-}$, and $F_+ = F_{H,+}$. Since $H$ is a face of $P$, the minimal face of $P$ containing $F_- \cup F_+$ is $G_H$, which satisfies $G_H \not\subseteq \operatorname{aff}(F_- \cup F_+)$. $\square$

---

## 4. Proof of Theorem 1 (Single-Qubit Construction & Linear Noncontextuality Inequality)

We prove $(4) \Rightarrow (1) \Rightarrow (2) \Rightarrow (3) \Rightarrow (4)$.

- **$(4) \Rightarrow (1)$:** If $\Xi_M = \emptyset$, then $\mathcal{C}(\mathbb{S}) = \mathcal{NC}(\mathbb{S}) = \emptyset$. If $\Sigma_P$ (resp. $\Xi_M$) is a $k$-simplex, then it is affinely isomorphic to $\Delta_{k+1}$, so every affine map $\Phi : \Sigma_P \to \Xi_M$ trivially factors through $\Sigma_P$ (resp. $\Xi_M$) $\cong \Delta_{k+1}$, giving $\mathcal{NC}(\mathbb{S}) = \mathcal{C}(\mathbb{S})$.
- **$(1) \Rightarrow (2) \Rightarrow (3)$:** Since $\mathcal{NC}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S}) \subseteq \mathcal{C}(\mathbb{S})$, $(1) \Rightarrow (2)$; since $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S})$, $(2) \Rightarrow (3)$. (Note that $\mathcal{NC}(\mathbb{S}) \not\subseteq \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})$ in general, e.g., for three perfectly distinguishable preparations.)
- **$(3) \Rightarrow (4)$ (contrapositive):** Assume $\Xi_M \neq \emptyset$ and neither $P := \Sigma_P$ nor $Q := \Xi_M$ is a simplex. In particular, $\dim(P) \ge 2$ and $\dim(Q) \ge 2$ (as every $0$- or $1$-dimensional polytope is a simplex). We construct an explicit family of single-qubit behaviors $\Phi_\tau = \beta_\tau \circ \alpha \in \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})$ ($\tau \in (0, 1)$) and an explicit linear noncontextuality inequality violated by $\Phi_\tau$ for all sufficiently small $\tau > 0$.

### Step 1: Real-Qubit Preparation Map $\alpha : P \to D_2$
Apply Lemma 1 to $P$ to obtain an affine functional $X : P \to [-1, 1]$ with nonempty faces $F_- = P \cap \{X = -1\}$ and $F_+ = P \cap \{X = +1\}$ whose minimal containing face $G_P \subseteq P$ satisfies $G_P \not\subseteq \operatorname{aff}(F_- \cup F_+)$.

Pick $x_- \in \operatorname{relint}(F_-)$ and $x_+ \in \operatorname{relint}(F_+)$, and let $m_P := \frac{1}{2}(x_- + x_+)$. Any face of $P$ containing $m_P$ contains $x_-$ and $x_+$, hence contains $F_- \cup F_+$, hence contains $G_P$; thus $m_P \in \operatorname{relint}(G_P)$. Since $G_P \not\subseteq \operatorname{aff}(F_- \cup F_+)$, pick $t_1 \in G_P \setminus \operatorname{aff}(F_- \cup F_+)$. Because $m_P \in \operatorname{relint}(G_P)$, extending the segment from $t_1$ through $m_P$ inside $G_P$ yields a point $t_2 \in G_P$ and $\delta \in (0, 1)$ such that
$$
\delta t_1 + (1 - \delta) t_2 = m_P = \frac{1}{2} x_- + \frac{1}{2} x_+.
$$
Since $t_1 \notin \operatorname{aff}(F_- \cup F_+)$, there exists an affine functional $Y : P \to \mathbb{R}$ vanishing identically on $\operatorname{aff}(F_- \cup F_+)$ with $Y(t_1) = 1$.

Let $V(P)$ be the finite vertex set of $P$. Because $Y(t_1) = 1 \neq 0$, the set $\{s \in V(P) : Y(s) \neq 0\}$ is nonempty. For every $s \in V(P)$ with $Y(s) \neq 0$, we have $s \notin F_- \cup F_+$, so $|X(s)| < 1$ strictly. Define
$$
\eta_1 := \min\left\{ \frac{\sqrt{1 - X(s)^2}}{|Y(s)|} \;\middle|\; s \in V(P),\, Y(s) \neq 0 \right\} \in (0, \infty),
$$
and set $\alpha(s) := (X(s),\, \eta_1 Y(s))$. For every $s \in V(P)$:
- if $Y(s) = 0$, then $X(s)^2 + \eta_1^2 Y(s)^2 = X(s)^2 \le 1$;
- if $Y(s) \neq 0$, then $X(s)^2 + \eta_1^2 Y(s)^2 \le X(s)^2 + (1 - X(s)^2) = 1$.

By convexity of $D_2$, $\alpha(P) \subseteq D_2$. Moreover, $\alpha(x_-) = (-1, 0)$, $\alpha(x_+) = (+1, 0)$, and $\alpha(t_1) = (X(t_1),\, \eta_1)$.

### Step 2: Real-Qubit Measurement Map $\beta_\tau : D_2 \to Q$
Apply Lemma 1 to $Q$ to obtain an affine functional $\widehat{X} : Q \to [-1, 1]$ with nonempty disjoint faces $H_- = Q \cap \{\widehat{X} = -1\}$ and $H_+ = Q \cap \{\widehat{X} = +1\}$ whose minimal containing face $G_Q \subseteq Q$ satisfies $G_Q \not\subseteq \operatorname{aff}(H_- \cup H_+)$.

Pick $q_- \in \operatorname{relint}(H_-)$ and $q_+ \in \operatorname{relint}(H_+)$, so $m_Q := \frac{1}{2}(q_- + q_+) \in \operatorname{relint}(G_Q)$. Pick $w \in G_Q \setminus \operatorname{aff}(H_- \cup H_+)$ and set $v := w - m_Q \in \operatorname{lin}(G_Q) \setminus \operatorname{lin}(\operatorname{aff}(H_- \cup H_+))$.

Write $G_Q = \{q \in \operatorname{aff}(G_Q) : h_j(q) \ge 0,\ j = 1, \dots, r\}$ using the finitely many facet-defining affine functionals $h_j$ of $G_Q$ (note $\dim G_Q \ge 2$). Because $m_Q \in \operatorname{relint}(G_Q)$, we have $h_j(m_Q) > 0$ for all $j$. Because $G_Q$ is bounded and $v \in \operatorname{lin}(G_Q) \setminus \{0\}$, the linear part $\tilde{h}_j(v) := h_j(m_Q + v) - h_j(m_Q)$ is nonzero for at least one $j$. Define
$$
c := \min\left\{ \frac{h_j(m_Q)}{|\tilde{h}_j(v)|} \;\middle|\; 1 \le j \le r,\ \tilde{h}_j(v) \neq 0 \right\} \in (0, \infty).
$$
For any $\tau \in (0, 1)$, define the affine map $\beta_\tau : D_2 \to \operatorname{aff}(G_Q)$ by
$$
\beta_\tau(u, w) := m_Q + (1 - \tau)\, u \cdot \frac{q_+ - q_-}{2} + c\sqrt{\tau}\, w\, v.
$$
We verify $\beta_\tau(D_2) \subseteq G_Q \subseteq Q$ for all $\tau \in (0, 1)$. For each $j \in \{1, \dots, r\}$,
$$
h_j(\beta_\tau(u, w)) = h_j(m_Q) + (1 - \tau)\, u\, \frac{h_j(q_+) - h_j(q_-)}{2} + c\sqrt{\tau}\, w\, \tilde{h}_j(v).
$$
Minimizing over $(u, w) \in D_2$ gives
$$
\min_{(u,w) \in D_2} h_j(\beta_\tau(u, w)) = h_j(m_Q) - \sqrt{(1 - \tau)^2 \left(\frac{h_j(q_+) - h_j(q_-)}{2}\right)^2 + c^2 \tau\, \tilde{h}_j(v)^2}.
$$
Since $h_j(q_-), h_j(q_+) \ge 0$, we have $\left|\frac{h_j(q_+) - h_j(q_-)}{2}\right| \le \frac{h_j(q_+) + h_j(q_-)}{2} = h_j(m_Q)$, and by definition of $c$, $c^2 \tilde{h}_j(v)^2 \le h_j(m_Q)^2$. Hence for every $\tau \in (0, 1)$,
$$
(1 - \tau)^2 \left(\frac{h_j(q_+) - h_j(q_-)}{2}\right)^2 + c^2 \tau\, \tilde{h}_j(v)^2 \;\le\; \bigl((1 - \tau)^2 + \tau\bigr)\, h_j(m_Q)^2 = \bigl(1 - \tau + \tau^2\bigr)\, h_j(m_Q)^2 \;<\; h_j(m_Q)^2,
$$
so $h_j(\beta_\tau(u, w)) > 0$ on all of $D_2$! Thus $\beta_\tau(D_2) \subseteq G_Q \subseteq Q$, and therefore $\Phi_\tau := \beta_\tau \circ \alpha \in \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})$ for every $\tau \in (0, 1)$.

### Step 3: Explicit Linear Noncontextuality Inequality and Quantum Violation
Define the nonnegative affine functionals on $Q$:
$$
h_-(q) := 1 + \widehat{X}(q) \ge 0, \qquad h_+(q) := 1 - \widehat{X}(q) \ge 0.
$$
Note that $h_-(q) = 0 \iff q \in H_-$ (with $h_-(q_+) = 2$) and $h_+(q) = 0 \iff q \in H_+$ (with $h_+(q_-) = 2$). Because $w \notin \operatorname{aff}(H_- \cup H_+)$, choose an affine functional $z : Q \to \mathbb{R}$ vanishing identically on $\operatorname{aff}(H_- \cup H_+)$ with $z(w) = 1$ (so its linear part satisfies $\tilde{z}(v) = z(w) - z(m_Q) = 1$).

Let $V(Q)$ be the finite vertex set of $Q$. Because $H_-$ and $H_+$ are nonempty and disjoint, both $V(Q) \setminus H_-$ and $V(Q) \setminus H_+$ are nonempty; because $z(w) = 1$, at least one vertex $\xi \in V(Q) \setminus (H_- \cup H_+)$ has $z(\xi) \neq 0$. Define
$$
C := \max\left( \max_{\xi \in V(Q) \setminus H_-} \frac{|z(\xi)|}{h_-(\xi)},\; \max_{\xi \in V(Q) \setminus H_+} \frac{|z(\xi)|}{h_+(\xi)} \right) \in (0, \infty).
$$
For every vertex $\xi \in V(Q)$, $|z(\xi)| \le C\, h_-(\xi)$ (trivially $0 \le 0$ if $\xi \in H_-$) and $|z(\xi)| \le C\, h_+(\xi)$ (trivially $0 \le 0$ if $\xi \in H_+$). Writing any $\xi \in Q$ as a convex combination of $V(Q)$ and using the triangle inequality and affineness of $z, h_\pm$, we obtain
$$
|z(\xi)| \le C\, h_-(\xi) \qquad \text{and} \qquad |z(\xi)| \le C\, h_+(\xi) \qquad \forall \xi \in Q.
$$

**Noncontextual bound:** Let $\Phi \in \mathcal{NC}(\mathbb{S})$ be any noncontextual behavior, with ontological model $\Phi(s) = \sum_{\lambda \in \Lambda} \mu_\lambda(s)\,\xi_\lambda$ ($\mu_\lambda : P \to [0, 1]$ affine, $\sum_\lambda \mu_\lambda \equiv 1$, $\xi_\lambda \in Q$). Using $\delta t_1 + (1 - \delta) t_2 = \frac{1}{2} x_- + \frac{1}{2} x_+$ and nonnegativity of $\mu_\lambda(t_2)$, we have $\delta \mu_\lambda(t_1) \le \frac{1}{2}\mu_\lambda(x_-) + \frac{1}{2}\mu_\lambda(x_+)$ for every $\lambda \in \Lambda$. Therefore:
$$
\begin{aligned}
\delta\, z\bigl(\Phi(t_1)\bigr)
&\le \sum_{\lambda \in \Lambda} \delta \mu_\lambda(t_1)\, |z(\xi_\lambda)| \\
&\le \frac{1}{2} \sum_{\lambda \in \Lambda} \mu_\lambda(x_-)\, |z(\xi_\lambda)| + \frac{1}{2} \sum_{\lambda \in \Lambda} \mu_\lambda(x_+)\, |z(\xi_\lambda)| \\
&\le \frac{C}{2} \sum_{\lambda \in \Lambda} \mu_\lambda(x_-)\, h_-(\xi_\lambda) + \frac{C}{2} \sum_{\lambda \in \Lambda} \mu_\lambda(x_+)\, h_+(\xi_\lambda) \\
&= \frac{C}{2}\, h_-\bigl(\Phi(x_-)\bigr) + \frac{C}{2}\, h_+\bigl(\Phi(x_+)\bigr).
\end{aligned}
$$
Thus every $\Phi \in \mathcal{NC}(\mathbb{S})$ satisfies the linear noncontextuality inequality
$$
\mathcal{I}(\Phi) := \delta\, z\bigl(\Phi(t_1)\bigr) - \frac{C}{2}\, h_-\bigl(\Phi(x_-)\bigr) - \frac{C}{2}\, h_+\bigl(\Phi(x_+)\bigr) \;\le\; 0.
$$

**Quantum violation:** Evaluate $\mathcal{I}$ on $\Phi_\tau = \beta_\tau \circ \alpha \in \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S})$:
- $\Phi_\tau(x_-) = \beta_\tau(-1, 0) = \left(1 - \frac{\tau}{2}\right) q_- + \frac{\tau}{2} q_+$, so $h_-(\Phi_\tau(x_-)) = \frac{\tau}{2} h_-(q_+) = \tau$.
- $\Phi_\tau(x_+) = \beta_\tau(+1, 0) = \frac{\tau}{2} q_- + \left(1 - \frac{\tau}{2}\right) q_+$, so $h_+(\Phi_\tau(x_+)) = \frac{\tau}{2} h_+(q_-) = \tau$.
- $\Phi_\tau(t_1) = \beta_\tau(X(t_1),\, \eta_1) = m_Q + (1 - \tau) X(t_1) \frac{q_+ - q_-}{2} + c\sqrt{\tau}\,\eta_1 v$. Because $m_Q, q_-, q_+ \in \operatorname{aff}(H_- \cup H_+)$ where $z$ vanishes identically, $z(\Phi_\tau(t_1)) = c\,\eta_1 \sqrt{\tau}\,\tilde{z}(v) = c\,\eta_1 \sqrt{\tau}$.

Hence
$$
\mathcal{I}(\Phi_\tau) = \delta\, c\, \eta_1 \sqrt{\tau} - C\, \tau.
$$
Choosing $\tau^* := \min\!\left(\frac{1}{2},\, \left(\frac{\delta c \eta_1}{2 C}\right)^2\right) \in (0, 1)$, we obtain $\mathcal{I}(\Phi_{\tau^*}) > 0$ strictly (specifically, $\mathcal{I}(\Phi_{\tau^*}) = \frac{(\delta c \eta_1)^2}{4C} > 0$ when $\delta c \eta_1 < \sqrt{2}\,C$, and $\mathcal{I}(\Phi_{\tau^*}) \ge C / 2 > 0$ otherwise). Therefore $\Phi_{\tau^*} \in \mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \setminus \mathcal{NC}(\mathbb{S})$, completing the proof of Theorem 1. $\square$

---

## 5. Proof of Theorem 2 (Direct Algebraic Criterion in Terms of $\mathcal{E}_P, \mathcal{E}_M$)

1. **Characterization of $\Sigma_P$:** Since $\Sigma_P = \operatorname{conv}\{p_1, \dots, p_{n_P}\}$ has dimension $d_P = n_P - 1 - r_P$:
   - ($\Rightarrow$) If $\Sigma_P$ is a $d_P$-simplex, it has $d_P + 1 = n_P - r_P$ vertices, each equal to $p_i$ for at least one $i \in [n_P]$. Pick one representative index $i$ per vertex to form $B_P \subseteq [n_P]$ with $|B_P| = n_P - r_P$. Every $p_x$ ($x \notin B_P$) lies in $\Sigma_P = \operatorname{conv}\{p_i : i \in B_P\}$, so $p_x = \sum_{i \in B_P} \lambda_{x,i} p_i$ with $\lambda_{x,i} \ge 0$, $\sum_i \lambda_{x,i} = 1$, meaning $v^{(x)} := e_x - \sum_{i \in B_P} \lambda_{x,i} e_i \in V_P$. The $r_P$ vectors $\{v^{(x)}\}_{x \notin B_P}$ are linearly independent (each has unique nonzero coordinate at $x \notin B_P$) and therefore form a basis of $V_P$.
   - ($\Leftarrow$) Conversely, if $v^{(x)} = e_x - \sum_{i \in B_P} \lambda_{x,i} e_i \in V_P$ for every $x \notin B_P$ with $|B_P| = n_P - r_P$, then $\Sigma_P = \operatorname{conv}\{p_i : i \in B_P\}$ is the convex hull of $d_P + 1$ points in dimension $d_P$, hence a $d_P$-simplex.

2. **Characterization of $\Xi_M = \emptyset$:** Let $u := \sum_{b=1}^{o_1} e_{b,1} \in \mathbb{R}^{N_E}$ and $C_M := \mathbb{R}_{\ge 0}^{N_E} \cap W_M^\perp$. Since $\sum_b e_{b,y} - u \in W_M$ for all $y$, any $\xi \in C_M$ satisfies $u \cdot \xi = \sum_b \xi(b|y)$ for all $y$, so $u \cdot \xi = 0 \iff \xi = 0$. Hence $\Xi_M = \{\xi \in C_M : u \cdot \xi = 1\}$ is empty if and only if $C_M = \{0\}$. By Gordan's / Farkas's lemma, $\mathbb{R}_{\ge 0}^{N_E} \cap W_M^\perp = \{0\}$ if and only if $W_M \cap \mathbb{R}_{>0}^{N_E} \neq \emptyset$.

3. **Characterization of $\Xi_M$ being a nonempty simplex:** Assume $\Xi_M \neq \emptyset$. By Farkas's lemma, an effect $(b, y)$ vanishes on all of $\Xi_M$ (equivalently, on all of $C_M$) if and only if $-e_{b,y} \in C_M^* = \mathbb{R}_{\ge 0}^{N_E} + W_M$, which holds if and only if there exists $w \in W_M \cap \mathbb{R}_{\ge 0}^{N_E}$ with $w_{b,y} > 0$, i.e., $(b, y) \in Z$. (Explicitly: $-e_{b,y} = r + w'$ with $r \ge 0, w' \in W_M \implies w := -w' = e_{b,y} + r \in W_M \cap \mathbb{R}_{\ge 0}^{N_E}$ has $w_{b,y} \ge 1 > 0$; conversely, if $w \in W_M \cap \mathbb{R}_{\ge 0}^{N_E}$ has $w_{b,y} > 0$, then $w \cdot \xi = 0$ with $\xi \ge 0$ forces $\xi(b|y) = 0$.)

   Setting $U_Z := W_M + \operatorname{span}\{e_{b,y} : (b,y) \in Z\}$, we have $C_M \subseteq U_Z^\perp$, and there exists a point $\xi^\circ \in \operatorname{relint}(\Xi_M)$ strictly positive on $[N_E] \setminus Z$. Hence the quotient effect cone
   $$
   K_{\mathrm{eff}} := \operatorname{pos}\bigl\{ [b|y] : (b, y) \notin Z \bigr\} \subseteq V_{\mathrm{eff}} = \mathbb{R}^{N_E}/U_Z
   $$
   is a pointed, generating polyhedral cone of dimension $k_M = \dim(V_{\mathrm{eff}}) = \dim(C_M) = \dim(\Xi_M) + 1$, and its dual cone is canonically $K_{\mathrm{eff}}^* \cong C_M$. Because $\Xi_M$ is a base of $C_M$, $\Xi_M$ is a simplex if and only if $C_M$ is a simplicial cone, which holds if and only if its dual $K_{\mathrm{eff}}$ is a simplicial cone — i.e., $K_{\mathrm{eff}}$ has exactly $k_M$ extreme rays. Since $K_{\mathrm{eff}}$ is finitely generated by $\{[b|y] : (b, y) \notin Z\}$, every extreme ray of $K_{\mathrm{eff}}$ is generated by at least one active effect $[b_k|y_k]$. Thus $K_{\mathrm{eff}}$ is simplicial if and only if there exist $k_M$ active effects $[b_1|y_1], \dots, [b_{k_M}|y_{k_M}]$ forming a basis of $V_{\mathrm{eff}}$ that generate $K_{\mathrm{eff}}$ nonnegatively. Finally, since $u \cdot \xi = 1 > 0$ on $C_M \setminus \{0\}$, we have $u \in \operatorname{int}(K_{\mathrm{eff}})$, so $u = \sum_{k=1}^{k_M} \alpha_k [b_k|y_k]$ with $\alpha_k > 0$; setting $g_k := \alpha_k [b_k|y_k]$ yields $\sum_k g_k = u$, and writing $[b|y] = \sum_k P(b|y, k) g_k$ with $P(b|y, k) \ge 0$ gives $\sum_b P(b|y, k) = 1$ for every $y, k$ by linear independence of $\{g_k\}$. $\square$

---

## 6. Remarks, Extensions, and Relation to Prior Work

1. **Infinite-dimensional Hilbert spaces (formalised in `T6b_InfiniteHilbert.lean` and `T6_GeneralTheorem.lean`):** In addition to finite-dimensional $\mathcal{Q}(\mathbb{S})$, the Lean formalisation defines $\mathcal{Q}_\infty(\mathbb{S})$ (`QuantumSetArbDim`) over an arbitrary (possibly infinite-dimensional, possibly non-separable) complex Hilbert space $\mathcal{H}$, with positive trace-1 trace-class density operators $\rho_x \in \mathcal{B}(\mathcal{H})$ and positive bounded POVM effects $E_{b|y} \in \mathcal{B}(\mathcal{H})$ satisfying $\mathcal{E}_P, \mathcal{E}_M$ as exact operator identities. Using the C*-algebraic positive square root $\sqrt{\rho_x}$ (`CFC.sqrt`), Parseval's identity, and Fubini's theorem, `T6b_InfiniteHilbert.lean` proves unconditional summability, basis-independence (`trace_comp_basis_independent`), and nonnegativity (`trace_pos_comp_pos_nonneg`) of $\operatorname{Tr}(\rho_x E_{b|y})$, establishing $\mathcal{Q}_{\mathbb{C}^2}(\mathbb{S}) \subseteq \mathcal{Q}(\mathbb{S}) \subseteq \mathcal{Q}_\infty(\mathbb{S}) \subseteq \mathcal{C}(\mathbb{S})$ and extending Theorem 1 to $\mathcal{Q}_\infty(\mathbb{S})$ (with a non-vacuity control on $\ell^2(\mathbb{N})$ using an injective infinite-rank density operator).
2. **Measurable / infinite ontic spaces (formalised in `T6a_MeasurableOntic.lean` and `T6_GeneralTheorem.lean`):** In addition to finite-$\Lambda$ $\mathcal{NC}(\mathbb{S})$, the Lean formalisation defines $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S})$ (`MeasurableNoncontextualSet`) over an arbitrary measurable space $(\Lambda, \Sigma)$ with probability measures $\mu_x$ and measurable response functions $\xi(\cdot, e) : \Lambda \to \mathbb{R}$ taking values in $\Xi_M$. By partitioning $[0,1]^{N_E}$ into an $N$-grid (`measurableNC_subset_closure_nc`) to get $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) \subseteq \overline{\mathcal{NC}(\mathbb{S})}$ and using Minkowski–Weyl compactness of $\mathcal{NC}(\mathbb{S})$ (`isCompact_noncontextualSet`), `T6a_MeasurableOntic.lean` proves the unconditional identity $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S}) = \mathcal{NC}(\mathbb{S})$ (`measurableNC_eq_nc`) for every finite scenario $\mathbb{S}$. Consequently, every linear noncontextuality inequality valid on finite ontic models holds on every measurable ontic model, and Theorem 1 holds verbatim for $\mathcal{NC}_{\mathrm{meas}}(\mathbb{S})$ (assembled in the 6-way equivalence `main_theorem_problem36_general`).
3. **Polynomial-time decidability (unformalised sketch):** Both conditions of Theorem 2 can be checked in polynomial time in the description size of $(\mathcal{E}_P, \mathcal{E}_M)$ via linear programming, by counting the distinct extreme points of $\Sigma_P$ (comparing with $n_P - r_P$) and the distinct extreme rays of $K_{\mathrm{eff}}$ (comparing with $k_M$).
4. **Relation to prior work:**
   - The unnormalised cone version ($K_1^* \otimes_{\min} K_2 = K_1^* \otimes_{\max} K_2$ iff $K_1$ or $K_2$ is simplicial) is Aubrun–Lami–Palazuelos–Plávala, *Entangleability of cones*, GAFA 31, 181 (2021), arXiv:1911.09663 (Theorem A, Corollary 1). Problem #36 notes that imposing normalisation changes the question; Theorem 1 Part 1 settles the normalised (channel) version. We did not find the normalised version or the single-qubit existential result in arXiv:1911.09663, Aubrun–Lami–Palazuelos–Plávala (PRL 128, 160402, 2022, arXiv:2109.04446), Bluhm–Nechita–Schmidt (JMP 64, 122201, 2023, arXiv:2304.10920), or Aubrun–La Piana–Müller-Hermes (*Factorization through Lorentz cones*, arXiv:2606.27825, 2026 — which asks the complementary universal question of when *every* positive map factors through a direct sum of Lorentz cones).
   - Plávala, *All measurements in a probabilistic theory are compatible if and only if the state space is a simplex*, PRA 94, 042108 (2016) is the special case of Part 1 where $\Xi_M$ is a square (two binary measurements with no effect equivalences).
   - Theorem 2 makes precise the geometric conditions already stated in the Background of Problem #36, adding the null-effect quotient $Z$ and the explicit LP-checkable / parent-measurement equivalence.
