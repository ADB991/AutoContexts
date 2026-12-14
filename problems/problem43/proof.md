# Negative Resolution of OpenContexts Problem #43

**Source problem:** [OpenContexts Problem #43 (*Can robust contextuality always be certified from a small fragment of a COPE matrix?*)](https://www.open-contexts.com/problems/can-robust-contextuality-always-be-certified-from-a-small-fr), posed by Farid Shahandeh and Mina Doosti (2 Dec 2026).

---

## 1. Problem Statement

A finite **COPE (Conditional Outcome Probabilities of Events) matrix** $C$ encodes a prepare-and-measure scenario with $n_P \ge 1$ preparations $\mathcal{P}$, $n_M \ge 1$ measurements $\mathcal{M}$, and $o_x \ge 1$ outcomes $\mathcal{K}_x$ per measurement $x \in \mathcal{M}$, via entries $C_{(k,x), j} = p(k \mid \mathsf{M}_x, \mathsf{P}_j) \ge 0$ satisfying $\sum_{k \in \mathcal{K}_x} C_{(k,x), j} = 1$ for all $x, j$.

The **noncontextual comparison class** $\mathcal{N}_C$ consists of all matrices $D$ of the same shape admitting a nonnegative factorisation $D = R' P'$ (over some finite ontic space $\Lambda$) with $\sum_\lambda P'_{\lambda j} = 1$, $\sum_{k \in \mathcal{K}_x} R'_{(k,x), \lambda} = 1$, and

$$\ker C \subseteq \ker P', \qquad \ker C^{\mathsf{T}} \subseteq \ker (R')^{\mathsf{T}}.$$

*(Unformalised remark on ontic-space cardinality: Problem #43 defines $\mathcal{N}_C$ via nonnegative matrix factorisations with unrestricted finite inner dimension — formalised via `Fin Λ` in Lean — and as noted in footnote 9 of Shahandeh–Yianni–Doosti (`arXiv:2512.10000`), arbitrary measurable/infinite linear ontic models are limits of finite ones. In our proof of Step 2, the geometric norm bounds hold pointwise for each ontic state $\lambda$, so the lower bound on $d_{\mathrm{NC}}(C)$ also extends to integral mixtures over arbitrary measurable ontic spaces with almost-everywhere qualifiers via Radon–Nikodym densities against $\sum_j \mu_j$; this measurable-ontic extension is not formalised in Lean.)*

The **noncontextual deviation** of $C$ is

$$d_{\mathrm{NC}}(C) := \inf_{D \in \mathcal{N}_C} \max_{j \in \mathcal{P},\, x \in \mathcal{M}} \frac{1}{2} \sum_{k \in \mathcal{K}_x} \bigl| C_{(k,x), j} - D_{(k,x), j} \bigr|.$$

A **fragment** $F = (\mathcal{P}_F, \mathcal{M}_F)$ selects nonempty subsets $\mathcal{P}_F \subseteq \mathcal{P}$ and $\mathcal{M}_F \subseteq \mathcal{M}$ (retaining all outcomes of each selected measurement), forming the submatrix $C_F$ with its own comparison class $\mathcal{N}_{C_F}$ and deviation $d_{\mathrm{NC}}(C_F)$. Classical randomization remains allowed (captured directly by $\mathcal{N}_{C_F}$ via $\ker C_F$ and $\ker C_F^{\mathsf{T}}$).

**Question (Problem #43):** Does there exist a universal bivariate polynomial $q$ such that every finite COPE matrix $C$ with $\operatorname{rank} C = r$ and $d_{\mathrm{NC}}(C) \ge \delta > 0$ has a fragment $F$ satisfying $|\mathcal{P}_F|, |\mathcal{M}_F| \le q(r, \delta^{-1})$, $\operatorname{rank} C_F = r$, and $d_{\mathrm{NC}}(C_F) \ge \delta/2$?

**Answer:** **No.**

---

## 2. Main Results

### Theorem 1 (Parametric Fragment Gap)
For every integer $d \ge 8$ and every $s \in [4/d, 1/2]$, there exists a finite, quantum-realisable, extremal-distinct COPE matrix $C = C^{(d, s)}$ (with binary measurements and entries in $[1/4, 3/4]$) such that:
1. $\operatorname{rank} C = d + 1$;
2. $d_{\mathrm{NC}}(C) \ge \frac{s}{2} - \frac{512}{961 d} > \frac{s}{3}$;
3. every fragment $F = (\mathcal{P}_F, \mathcal{M}_F)$ of $C$ with $\operatorname{rank} C_F = d + 1$, $n := |\mathcal{P}_F|$, $m := |\mathcal{M}_F|$ satisfying
   $$2 s \sqrt{\ln(4 d^2 n) \ln(4 d^2 m)} + \frac{s}{d} < 1$$
   admits an exact noncontextual factorisation $C_F \in \mathcal{N}_{C_F}$, and hence satisfies $d_{\mathrm{NC}}(C_F) = 0$.

### Corollary 1 (Exponential Lower Bound and Refutation of Every Universal Polynomial)
Setting $s = 4/d$ ($d \ge 8$) yields a finite, quantum-realisable, extremal-distinct COPE matrix $C$ (with entries in $[1/4, 3/4]$) of rank $r = d + 1$ with $d_{\mathrm{NC}}(C) \ge \delta := 1/d$ (so $r = \delta^{-1} + 1$) such that every rank-$r$ fragment $F$ with $d_{\mathrm{NC}}(C_F) > 0$ satisfies

$$\max(|\mathcal{P}_F|, |\mathcal{M}_F|) \ge \frac{1}{4 d^2} \exp\!\left(\frac{d - 4/d}{8}\right) = \exp\bigl(\Omega(\delta^{-1})\bigr) \quad \text{along } r = \delta^{-1} + 1.$$

*Scope and quantitative threshold:*
- Along $r = \delta^{-1} + 1$, the lower bound refutes every universal bivariate polynomial $q(r, \delta^{-1})$ (and indeed any function of $(r, \delta^{-1})$ growing slower than $\frac{1}{4 d^2} \exp((d - 4/d)/8)$ on the diagonal $r = d + 1, \delta^{-1} = d$). Note that for **fixed constant** $\delta > 0$, this construction does not apply (since the small-fragment condition requires $s \lesssim 1 / (2 \ln(4 d^2 r))$), so bounds of the form $\operatorname{poly}(r)\, e^{O(1/\delta)}$ are not ruled out by Theorem 1.
- For $s = 4/d$, the small-fragment clause of Theorem 1 becomes quantitatively non-vacuous for rank-$(d+1)$ fragments ($\max(|\mathcal{P}_F|, |\mathcal{M}_F|) \ge d + 1$) starting at **$d \ge 128$** (where $\frac{1}{4 \cdot 128^2} e^{(128 - 1/32)/8} \approx 135.06 > 129 = r$, and at $d = 256$ already exceeds $3 \times 10^8$). At smaller $d$, the underlying small-fragment theorem (`sphericalCOPE_small_fragment_noncontextual`) is non-vacuous at smaller $s$ (verified end-to-end at $d = 4, s = 1/20$ in Lean).

Consequently, for every bivariate polynomial $q(r, \delta^{-1})$, there exists a finite, quantum-realisable, extremal-distinct COPE matrix $C$ with $\operatorname{rank} C = r$ and $d_{\mathrm{NC}}(C) \ge \delta > 0$ whose every rank-$r$ fragment satisfying $|\mathcal{P}_F|, |\mathcal{M}_F| \le q(r, \delta^{-1})$ has $d_{\mathrm{NC}}(C_F) = 0 < \delta/2$.

---

## 3. Proof

### Step 1: Construction of $C^{(d, s)}$ and Rank Criterion (Lemma 1)
Since the unit sphere $S^{d-1} := \{u \in \mathbb{R}^d : \|u\|_2 = 1\}$ is compact, pick a finite $(1/4)$-net $\mathcal{N}_0 \subset S^{d-1}$. Set $\mathcal{P} := \mathcal{N}_0 \cup \{\pm e_1, \dots, \pm e_d\}$, where $e_1, \dots, e_d$ is the standard basis of $\mathbb{R}^d$. For each $a \in \mathcal{N}_0$, let $\operatorname{canon}(a)$ be $a$ if its first nonzero coordinate is positive and $-a$ otherwise, and set $\mathcal{M} := \{e_1, \dots, e_d\} \cup \{\operatorname{canon}(a) : a \in \mathcal{N}_0\}$. Then:
- every $v \in \mathcal{P}$ and $a \in \mathcal{M}$ lies in $S^{d-1}$;
- no two elements of $\mathcal{M}$ are equal or antipodal;
- for every $u \in S^{d-1}$, there exist $v \in \mathcal{P}$ with $\|u - v\|_2 \le 1/4$ and $a \in \mathcal{M}$ with $\min(\|u - a\|_2, \|u + a\|_2) \le 1/4$ (hence $|u \cdot a| \ge 1 - \frac{1}{2}(1/4)^2 = \frac{31}{32}$).

Define the binary-outcome COPE matrix $C = C^{(d,s)}$ with rows $(k, x) \in \{0, 1\} \times \mathcal{M}$ and columns $v \in \mathcal{P}$ by

$$C_{(0,x), v} := \frac{1 + s (a_x \cdot v)}{2}, \qquad C_{(1,x), v} := \frac{1 - s (a_x \cdot v)}{2}.$$

Factor $C = A_M E_P$ where $E_P \in \mathbb{R}^{(d+1) \times |\mathcal{P}|}$ has column $v$ equal to $(1, s v)^{\mathsf{T}}$ and $A_M \in \mathbb{R}^{2|\mathcal{M}| \times (d+1)}$ has row $(k, x)$ equal to $(\frac{1}{2}, \frac{(-1)^k}{2} a_x)$. Because $\{\pm e_i\} \subseteq \mathcal{P}$ and $\{e_i\} \subseteq \mathcal{M}$, both $E_P$ and $A_M$ have full rank $d+1$, so $\operatorname{rank} C = d+1$. For any fragment $F = (\mathcal{P}_F, \mathcal{M}_F)$, $C_F = A_{\mathcal{M}_F} E_{\mathcal{P}_F}$ has rank $d+1$ iff $\{s v : v \in \mathcal{P}_F\}$ affinely spans $\mathbb{R}^d$ (hence linearly spans $\mathbb{R}^d$) and $\{a_x : x \in \mathcal{M}_F\}$ linearly spans $\mathbb{R}^d$.

### Step 2: Lower Bound on $d_{\mathrm{NC}}(C)$ (Lemma 2)
Take any $D = R' P' \in \mathcal{N}_C$. Since $A_M$ is injective and $E_P^{\mathsf{T}}$ is injective, $\ker C = \ker E_P \subseteq \ker P'$ and $\ker C^{\mathsf{T}} = \ker A_M^{\mathsf{T}} \subseteq \ker (R')^{\mathsf{T}}$. Therefore:
- each row $\lambda$ of $P'$ lies in $\operatorname{row}(E_P)$, so $P'_{\lambda, v} = p_\lambda + \tilde{u}_\lambda \cdot (s v)$ for some $p_\lambda \in \mathbb{R}, \tilde{u}_\lambda \in \mathbb{R}^d$. Averaging $v = \pm e_1$ gives $p_\lambda \ge 0$; summing over $\lambda$ on the affinely spanning set $\mathcal{P}$ gives $\sum_\lambda p_\lambda = 1$ and $\sum_\lambda \tilde{u}_\lambda = 0$. For $\tilde{u}_\lambda \neq 0$, pick $v \in \mathcal{P}$ with $\|(-\tilde{u}_\lambda/\|\tilde{u}_\lambda\|_2) - v\|_2 \le 1/4$, so $\tilde{u}_\lambda \cdot v \le -\frac{31}{32}\|\tilde{u}_\lambda\|_2$; then $0 \le P'_{\lambda, v} \le p_\lambda - \frac{31}{32} s \|\tilde{u}_\lambda\|_2$ yields $\|\tilde{u}_\lambda\|_2 \le \frac{32}{31 s} p_\lambda$.
- each column $\lambda$ of $R'$ lies in $\operatorname{col}(A_M)$ and sums to $1$ on each measurement, so $R'_{(k,x), \lambda} = \frac{1 + (-1)^k a_x \cdot w_\lambda}{2}$ with $|a_x \cdot w_\lambda| \le 1$ for all $x \in \mathcal{M}$. For $w_\lambda \neq 0$, choosing $a_x \in \mathcal{M}$ within $1/4$ of $\pm w_\lambda / \|w_\lambda\|_2$ gives $1 \ge |a_x \cdot w_\lambda| \ge \frac{31}{32} \|w_\lambda\|_2$, so $\|w_\lambda\|_2 \le \frac{32}{31}$.

Set $c_0 := \sum_\lambda p_\lambda w_\lambda$ and $L := \sum_\lambda w_\lambda \tilde{u}_\lambda^{\mathsf{T}}$. Then $D_{(0,x), v} = \frac{1 + a_x \cdot (c_0 + s L v)}{2}$, and Cauchy–Schwarz gives

$$\operatorname{Tr}(L) = \sum_\lambda w_\lambda \cdot \tilde{u}_\lambda \le \sum_\lambda \|w_\lambda\|_2 \|\tilde{u}_\lambda\|_2 \le \left(\frac{32}{31}\right)^2 \frac{1}{s} = \frac{1024}{961 s}.$$

By pigeonhole, some $i_0 \in \{1, \dots, d\}$ satisfies $L_{i_0, i_0} \le \frac{1024}{961 s d}$. Evaluating $C - D$ at $x_0 = e_{i_0} \in \mathcal{M}$ and $v_\pm = \pm e_{i_0} \in \mathcal{P}$ cancels $c_0$:

$$\bigl(C_{(0,x_0), e_{i_0}} - D_{(0,x_0), e_{i_0}}\bigr) - \bigl(C_{(0,x_0), -e_{i_0}} - D_{(0,x_0), -e_{i_0}}\bigr) = s - s L_{i_0, i_0} \ge s - \frac{1024}{961 d}.$$

Since the binary TV distance at $(x_0, v)$ equals $|C_{(0,x_0), v} - D_{(0,x_0), v}|$, the triangle inequality yields $\operatorname{tvDist}(C, D) \ge \frac{s}{2} - \frac{512}{961 d}$. Taking the infimum over $D \in \mathcal{N}_C$ gives $d_{\mathrm{NC}}(C) \ge \frac{s}{2} - \frac{512}{961 d}$.

### Step 3: Bipolar Duality for Rank-$(d+1)$ Fragments (Lemma 3)
Let $F = (\mathcal{P}_F, \mathcal{M}_F)$ have $\operatorname{rank} C_F = d + 1$, $n = |\mathcal{P}_F|$, $m = |\mathcal{M}_F|$. Set

$$\tilde{P}_F := \operatorname{conv}\{\pm s v : v \in \mathcal{P}_F\} \subseteq s B_2^d, \qquad Q_F := \{w \in \mathbb{R}^d : |a_x \cdot w| \le 1\ \forall x \in \mathcal{M}_F\} \supseteq B_2^d,$$

and $\tilde{P}_F^\circ := \{u \in \mathbb{R}^d : |u \cdot y| \le 1\ \forall y \in \tilde{P}_F\} \supseteq \frac{1}{s} B_2^d$. By Lemma 1, $\tilde{P}_F, \tilde{P}_F^\circ, Q_F$ are compact, convex, centrally symmetric bodies with $0$ in their interior, so $K := \operatorname{conv}\{w u^{\mathsf{T}} : w \in Q_F,\, u \in \tilde{P}_F^\circ\} \subset \mathbb{R}^{d \times d}$ is compact, convex, symmetric, and contains $0$ in its interior.

Suppose every $M \in \mathbb{R}^{d \times d}$ with $M(Q_F) \subseteq \tilde{P}_F$ satisfies $\operatorname{Tr}(M) \le 1$. If $I_d \notin K$, strict hyperplane separation yields $M \in \mathbb{R}^{d \times d}$ with $\sup_{A \in K} \operatorname{Tr}(M A) \le 1 < \operatorname{Tr}(M)$. For every $w \in Q_F$ and $u \in \tilde{P}_F^\circ$, $u^{\mathsf{T}} M w = \operatorname{Tr}(M (w u^{\mathsf{T}})) \le 1$, so by separation for $\tilde{P}_F$, $M w \in \tilde{P}_F$; thus $M(Q_F) \subseteq \tilde{P}_F$ while $\operatorname{Tr}(M) > 1$, contradiction.

Hence $I_d = \sum_\lambda p_\lambda w_\lambda u_\lambda^{\mathsf{T}}$ for finite $p_\lambda \ge 0$, $\sum_\lambda p_\lambda = 1$, $w_\lambda \in Q_F$, $u_\lambda \in \tilde{P}_F^\circ$. Symmetrising into pairs $(\lambda, \pm)$ and defining

$$P'_{(\lambda, \pm), v} := \frac{p_\lambda}{2}\bigl(1 \pm u_\lambda \cdot (s v)\bigr), \qquad R'_{(k,x), (\lambda, \pm)} := \frac{1 + (-1)^k a_x \cdot (\pm w_\lambda)}{2}$$

yields a valid nonnegative, normalised factorisation $C_F = R' P'$ obeying $\ker C_F \subseteq \ker P'$ and $\ker C_F^{\mathsf{T}} \subseteq \ker (R')^{\mathsf{T}}$. Thus $C_F \in \mathcal{N}_{C_F}$ and $d_{\mathrm{NC}}(C_F) = 0$.

### Step 4: Rademacher Hoeffding Trace Bound (Lemma 4)
Let $M \in \mathbb{R}^{d \times d}$ satisfy $M(Q_F) \subseteq \tilde{P}_F$. For $\epsilon$ uniform on $\{-1, +1\}^d$ and any $u \in S^{d-1}$, $\mathbb{E}_\epsilon[e^{\lambda u \cdot \epsilon}] = \prod_{i=1}^d \cosh(\lambda u_i) \le e^{\lambda^2/2}$, so $\mathbb{P}(|u \cdot \epsilon| \ge t) \le 2 e^{-t^2/2}$. Taking $t_n := \sqrt{2 \ln(4 d^2 n)}$ and $t_m := \sqrt{2 \ln(4 d^2 m)}$, the bad event where $\max_{v \in \mathcal{P}_F} |v \cdot \epsilon| > t_n$ or $\max_{x \in \mathcal{M}_F} |a_x \cdot \epsilon| > t_m$ has probability at most $\frac{1}{d^2}$.
- On the good event $S_{\mathrm{good}}$, $w_\epsilon := \epsilon / t_m \in Q_F$ and $u_\epsilon := \epsilon / (s t_n) \in \tilde{P}_F^\circ$, so $|\epsilon^{\mathsf{T}} M \epsilon| \le s t_n t_m = 2 s \sqrt{\ln(4 d^2 n)\ln(4 d^2 m)}$.
- Off $S_{\mathrm{good}}$, Cauchy–Schwarz gives $|a_x \cdot (\epsilon / \sqrt{d})| \le \|a_x\|_2 \|\epsilon / \sqrt{d}\|_2 = 1$ for all $x$, so $\epsilon / \sqrt{d} \in Q_F$ and hence $y := M(\epsilon / \sqrt{d}) \in \tilde{P}_F = \operatorname{conv}\{\pm s v_j\}$. Every $y \in \tilde{P}_F$ satisfies $|\epsilon \cdot y| \le \max_j s |\epsilon \cdot v_j| \le s \|\epsilon\|_2 = s \sqrt{d}$, yielding $|\epsilon^{\mathsf{T}} M \epsilon| = \sqrt{d}\, |\epsilon \cdot y| \le s d$.

Averaging over all $2^d$ sign vectors $\epsilon$ gives

$$\operatorname{Tr}(M) = \mathbb{E}_\epsilon[\epsilon^{\mathsf{T}} M \epsilon] \le 2 s \sqrt{\ln(4 d^2 n) \ln(4 d^2 m)} + \frac{s}{d} < 1.$$

Combining Steps 3 and 4 proves $d_{\mathrm{NC}}(C_F) = 0$.

### Step 5: Quantum Realisability via Clifford Spinors
For $k = \max(1, \lfloor d/2 \rfloor)$ (so $k \ge 1$ and $2k + 1 \ge d$ for every $d \ge 1$), the standard Jordan–Wigner construction yields $2k + 1$ anticommuting Hermitian unitary matrices $\gamma_1, \dots, \gamma_{2k+1} \in M_{2^k}(\mathbb{C})$ ($\{\gamma_i, \gamma_j\} = 2 \delta_{ij} \mathbb{I}$, $\operatorname{Tr}(\gamma_i) = 0$). Setting $\rho_v := 2^{-k}(\mathbb{I} + s \sum_{i=1}^d v_i \gamma_i)$ and $E_{k|x} := \frac{1}{2}(\mathbb{I} + (-1)^k \sum_{i=1}^d a_{x,i} \gamma_i)$ satisfies $(\sum_i v_i \gamma_i)^2 = \|v\|_2^2 \mathbb{I} = \mathbb{I}$, hence $\rho_v \succeq 0$, $\operatorname{Tr}(\rho_v) = 1$, $E_{k|x} \succeq 0$, $E_{0|x} + E_{1|x} = \mathbb{I}$, exact operator-level operational equivalences for $\ker C$ and $\ker C^{\mathsf{T}}$, and $\operatorname{Tr}(\rho_v E_{k|x}) = \frac{1 + (-1)^k s (a_x \cdot v)}{2} = C_{(k,x), v}$. $\square$
