"""
Verification script for the solution to OpenContexts Problem #36:
"Which scenarios do not admit contextuality at all?"

Verifies:
1. The single-qubit (rebit) construction Phi_tau = beta_tau o alpha and its
   explicit linear noncontextuality inequality across 7 diverse pairs of
   non-simplex polytopes (including thin trapezoids, regular pentagons,
   3D bipyramids, the 4D neighborly cyclic polytope C_4(6), the self-dual
   24-cell whose 2-faces are all triangles in both primal and dual, and an
   asymmetric 3D-to-4D pair).
2. A concrete end-to-end prepare-and-measure contextuality scenario (5
   preparations forming a 3D bipyramid + 1 single 4-outcome measurement with
   an effect equivalence), verifying all 2x2 qubit density operators rho_x and
   POVM effects E_b satisfy positivity, normalization, and all prescribed
   operational equivalences as exact operator identities, while violating the
   explicit linear noncontextuality inequality.
"""

import math


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def scale(s, a):
    return [s * x for x in a]


def verify_polytope_pair(name, V_P, facets_P, c_P, V_Q, facets_Q, c_Q):
    d1 = len(V_P[0])
    d2 = len(V_Q[0])

    # --- Step 1: Domain polytope P -> unit disk D_2 ---
    vals_P = [dot(c_P, v) for v in V_P]
    pmin, pmax = min(vals_P), max(vals_P)

    def X(s):
        return 2.0 * (dot(c_P, s) - pmin) / (pmax - pmin) - 1.0

    F_minus = [v for v in V_P if abs(X(v) + 1.0) < 1e-9]
    F_plus = [v for v in V_P if abs(X(v) - 1.0) < 1e-9]
    x_minus = [sum(v[i] for v in F_minus) / len(F_minus) for i in range(d1)]
    x_plus = [sum(v[i] for v in F_plus) / len(F_plus) for i in range(d1)]
    m_P = scale(0.5, add(x_minus, x_plus))

    active_P = [f for f in facets_P if abs(dot(f[0], m_P) + f[1]) < 1e-9]
    nonactive_P = [f for f in facets_P if dot(f[0], m_P) + f[1] > 1e-9]
    V_GP = [v for v in V_P if all(abs(dot(f[0], v) + f[1]) < 1e-9 for f in active_P)]

    basis_P = []
    for v in [sub(v, x_minus) for v in (F_minus + F_plus)]:
        u = list(v)
        for b in basis_P:
            u = sub(u, scale(dot(u, b), b))
        nrm = math.sqrt(dot(u, u))
        if nrm > 1e-9:
            basis_P.append(scale(1.0 / nrm, u))

    n_P, t1 = None, None
    for v in V_GP:
        u = sub(v, x_minus)
        for b in basis_P:
            u = sub(u, scale(dot(u, b), b))
        nrm = math.sqrt(dot(u, u))
        if nrm > 1e-9:
            n_P, t1 = scale(1.0 / nrm, u), v
            break
    assert n_P is not None, f"{name}: G_P subset aff(F_- U F_+)!"

    denom_Y = dot(n_P, sub(t1, x_minus))

    def Y(s):
        return dot(n_P, sub(s, x_minus)) / denom_Y

    eta1 = min(
        math.sqrt(max(0.0, 1.0 - X(v) ** 2)) / abs(Y(v))
        for v in V_P
        if abs(Y(v)) > 1e-9
    )
    assert all(X(v) ** 2 + (eta1 * Y(v)) ** 2 <= 1.0 + 1e-12 for v in V_P)

    d_vec = sub(t1, m_P)
    s_max = min(
        (dot(f[0], m_P) + f[1]) / dot(f[0], d_vec)
        for f in nonactive_P
        if dot(f[0], d_vec) > 1e-9
    )
    delta = s_max / (1.0 + s_max)
    t2 = sub(m_P, scale(s_max, d_vec))
    assert all(dot(f[0], t2) + f[1] >= -1e-9 for f in facets_P)

    # --- Step 2: Unit disk D_2 -> target polytope Q ---
    vals_Q = [dot(c_Q, v) for v in V_Q]
    qmin, qmax = min(vals_Q), max(vals_Q)

    def X_hat(q):
        return 2.0 * (dot(c_Q, q) - qmin) / (qmax - qmin) - 1.0

    def h_minus(q):
        return 1.0 + X_hat(q)

    def h_plus(q):
        return 1.0 - X_hat(q)

    H_minus = [v for v in V_Q if abs(X_hat(v) + 1.0) < 1e-9]
    H_plus = [v for v in V_Q if abs(X_hat(v) - 1.0) < 1e-9]
    q_minus = [sum(v[i] for v in H_minus) / len(H_minus) for i in range(d2)]
    q_plus = [sum(v[i] for v in H_plus) / len(H_plus) for i in range(d2)]
    m_Q = scale(0.5, add(q_minus, q_plus))

    active_Q = [f for f in facets_Q if abs(dot(f[0], m_Q) + f[1]) < 1e-9]
    nonactive_Q = [f for f in facets_Q if dot(f[0], m_Q) + f[1] > 1e-9]
    V_GQ = [v for v in V_Q if all(abs(dot(f[0], v) + f[1]) < 1e-9 for f in active_Q)]

    basis_Q = []
    for v in [sub(v, q_minus) for v in (H_minus + H_plus)]:
        u = list(v)
        for b in basis_Q:
            u = sub(u, scale(dot(u, b), b))
        nrm = math.sqrt(dot(u, u))
        if nrm > 1e-9:
            basis_Q.append(scale(1.0 / nrm, u))

    w_Q, n_Q = None, None
    for v in V_GQ:
        u = sub(v, q_minus)
        for b in basis_Q:
            u = sub(u, scale(dot(u, b), b))
        nrm = math.sqrt(dot(u, u))
        if nrm > 1e-9:
            w_Q, n_Q = v, scale(1.0 / nrm, u)
            break
    assert w_Q is not None, f"{name}: G_Q subset aff(H_- U H_+)!"
    vec_v = sub(w_Q, m_Q)
    denom_z = dot(n_Q, vec_v)

    def z(q):
        return dot(n_Q, sub(q, q_minus)) / denom_z

    c_val = min(
        (dot(f[0], m_Q) + f[1]) / abs(dot(f[0], vec_v))
        for f in nonactive_Q
        if abs(dot(f[0], vec_v)) > 1e-9
    )
    C_val = max(
        max(abs(z(v)) / h_minus(v) for v in V_Q if h_minus(v) > 1e-9),
        max(abs(z(v)) / h_plus(v) for v in V_Q if h_plus(v) > 1e-9),
    )

    tau = min(0.5, (delta * c_val * eta1 / (2.0 * C_val)) ** 2)
    eta2 = c_val * math.sqrt(tau)

    # Verify beta_tau(D_2) subset Q (exact eigenvalue / facet positivity check)
    q_diff = scale(0.5, sub(q_plus, q_minus))
    min_slack = float("inf")
    for a, b in facets_Q:
        c0 = dot(a, m_Q) + b
        cu = (1.0 - tau) * dot(a, q_diff)
        cw = eta2 * dot(a, vec_v)
        slack = c0 - math.sqrt(cu * cu + cw * cw)
        min_slack = min(min_slack, slack)
    assert min_slack >= -1e-12, f"{name}: beta_tau exits Q! slack={min_slack}"

    def Phi(s):
        u = X(s)
        w = eta1 * Y(s)
        return add(add(m_Q, scale((1.0 - tau) * u, q_diff)), scale(eta2 * w, vec_v))

    lhs = (
        delta * z(Phi(t1))
        - 0.5 * C_val * h_minus(Phi(x_minus))
        - 0.5 * C_val * h_plus(Phi(x_plus))
    )
    print(
        f"{name:30s} | tau*={tau:.3e} | min_slack={min_slack:+.3e} | I(Phi_tau*)={lhs:+.6e} > 0"
    )
    assert lhs > 0.0


def poly2d_facets(V):
    n = len(V)
    cx = sum(p[0] for p in V) / n
    cy = sum(p[1] for p in V) / n
    facets = []
    for i in range(n):
        x1, y1 = V[i]
        x2, y2 = V[(i + 1) % n]
        nx, ny = -(y2 - y1), (x2 - x1)
        b = -(nx * x1 + ny * y1)
        if nx * cx + ny * cy + b < 0:
            nx, ny, b = -nx, -ny, -b
        facets.append(([nx, ny], b))
    return facets


def facet_from_3pts(p1, p2, p3, interior):
    u = sub(p2, p1)
    v = sub(p3, p1)
    n = [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]
    b = -dot(n, p1)
    if dot(n, interior) + b < 0:
        n = scale(-1.0, n)
        b = -b
    return (n, b)


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def facet_from_4pts(pts, interior):
    A = [sub(pts[i], pts[0]) for i in range(1, 4)]
    n = [
        ((-1) ** j)
        * det3([[A[r][c] for c in range(4) if c != j] for r in range(3)])
        for j in range(4)
    ]
    b = -dot(n, pts[0])
    if dot(n, interior) + b < 0:
        n = scale(-1.0, n)
        b = -b
    return (n, b)


def verify_explicit_qubit_scenario():
    def mat_add(A, B):
        return [[A[i][j] + B[i][j] for j in range(2)] for i in range(2)]

    def mat_scale(s, A):
        return [[s * A[i][j] for j in range(2)] for i in range(2)]

    def mat_tr(A):
        return A[0][0] + A[1][1]

    def mat_prod_tr(A, B):
        return sum(A[i][j] * B[j][i] for i in range(2) for j in range(2))

    def mat_min_eig(A):
        tr = A[0][0] + A[1][1]
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        return 0.5 * (tr - math.sqrt(max(0.0, tr * tr - 4.0 * det)))

    def mat_norm(A):
        return max(abs(A[i][j]) for i in range(2) for j in range(2))

    def make_rho(u, w):
        return [[0.5 * (1.0 + w), 0.5 * u], [0.5 * u, 0.5 * (1.0 - w)]]

    def make_E(c, a, b):
        return [[c + b, a], [a, c - b]]

    # 5 preparations forming a 3D bipyramid: (1/2)(P0 + P1) ~ (1/3)(P2 + P3 + P4)
    # 1 single 4-outcome measurement with effect equivalence: [0|1] + [2|1] ~ [1|1] + [3|1]
    V_P = [
        [0, 0, 1],
        [0, 0, -1],
        [1, 0, 0],
        [-0.5, math.sqrt(3) / 2, 0],
        [-0.5, -math.sqrt(3) / 2, 0],
    ]
    rhos = [make_rho(v[2], v[0]) for v in V_P]
    for r in rhos:
        assert mat_min_eig(r) >= -1e-15 and abs(mat_tr(r) - 1.0) < 1e-15

    lhs_op = mat_scale(0.5, mat_add(rhos[0], rhos[1]))
    rhs_op = mat_scale(1.0 / 3.0, mat_add(mat_add(rhos[2], rhos[3]), rhos[4]))
    op_err_P = mat_norm(
        [[lhs_op[i][j] - rhs_op[i][j] for j in range(2)] for i in range(2)]
    )

    tau = 1.0 / 36.0
    eta2 = 1.0 / 6.0
    E = [
        make_E(0.25, (1.0 - tau) / 4.0, eta2 / 4.0),
        make_E(0.25, (1.0 - tau) / 4.0, -eta2 / 4.0),
        make_E(0.25, -(1.0 - tau) / 4.0, -eta2 / 4.0),
        make_E(0.25, -(1.0 - tau) / 4.0, eta2 / 4.0),
    ]
    for Eb in E:
        assert mat_min_eig(Eb) >= -1e-15

    sum_E = mat_add(mat_add(E[0], E[1]), mat_add(E[2], E[3]))
    norm_err_M = mat_norm(
        [[sum_E[i][j] - (1.0 if i == j else 0.0) for j in range(2)] for i in range(2)]
    )
    eq_L = mat_add(E[0], E[2])
    eq_R = mat_add(E[1], E[3])
    op_err_M = mat_norm([[eq_L[i][j] - eq_R[i][j] for j in range(2)] for i in range(2)])

    P_tab = [[mat_prod_tr(rhos[x], E[b]) for b in range(4)] for x in range(5)]
    val = (
        (1.0 / 3.0) * (P_tab[2][0] - P_tab[2][1] - P_tab[2][2] + P_tab[2][3])
        - (P_tab[1][0] + P_tab[1][1])
        - (P_tab[0][2] + P_tab[0][3])
    )
    assert op_err_P < 1e-15 and norm_err_M < 1e-15 and op_err_M < 1e-15
    assert abs(val - 1.0 / 36.0) < 1e-14
    print("\n--- End-to-End Single-Qubit Scenario (Bipyramid -> Single 4-Outcome POVM) ---")
    print(f"Operator identity error (E_P): {op_err_P:.2e}")
    print(f"POVM normalization error:      {norm_err_M:.2e}")
    print(f"Operator identity error (E_M): {op_err_M:.2e}")
    print(f"NC inequality violation:       {val:.6f} == 1/36 (NC bound = 0)")


if __name__ == "__main__":
    print("--- Single-Qubit Construction Verification Across 7 Polytope Pairs ---")
    V_sq = [[-1, -1], [1, -1], [1, 1], [-1, 1]]
    F_sq = poly2d_facets(V_sq)
    verify_polytope_pair("Square -> Square", V_sq, F_sq, [1, 1], V_sq, F_sq, [1, 1])

    eps = 0.1
    V_tr = [[-1, 0], [1, 0], [eps, 1], [-eps, 1]]
    F_tr = poly2d_facets(V_tr)
    verify_polytope_pair(
        "Trapezoid(1/10) -> Trap(1/10)", V_tr, F_tr, [1, 1.5], V_tr, F_tr, [1, 1.5]
    )

    # Exact rational (fractions.Fraction) check for thin trapezoid eps = 1/100 (zero float error)
    from fractions import Fraction
    eps_q = Fraction(1, 100)
    # Vertices: v0=(-1,0), v1=(1,0), v2=(1/100, 1), v3=(-1/100, 1); diagonal v0--v2 with c=(1, 3/2)
    # Values of c.v: -1, 1, 151/100, 149/100 => min=-1 at v0, max=151/100 at v2
    # X(x,y) = 2*(x + 3/2*y + 1)/(251/100) - 1; Y(x,y) = (x - (101/100)*y + 1)/2 (vanishes at v0, v2; Y(v1)=1)
    # m = (v0+v2)/2 = (-99/200, 1/2); v1=(1,0), t2 = (-299/100, ...)? Exact:
    # (1/101)*v0 + (100/101)*v2 = (0, 100/101) = (1/101)*v1 + (100/101)*v3 -> wait: m = (v0+v2)/2 = (-99/200, 1/2)
    # Solve delta*v1 + (1-delta)*t2 = m with t2 on edge [v0, v3] (1 + x - (99/100)*y = 0):
    # At m: 1 + (-99/200) - (99/200) = 1/100 > 0; at v1: 2 > 0; along m - s*(v1 - m), s_max = (1/100)/(2 - 1/100) = 1/199
    # So delta = (1/199)/(1 + 1/199) = 1/200, t2 = m - (1/199)*(v1 - m) = (-19900? exact check below)
    Vq = [(Fraction(-1), Fraction(0)), (Fraction(1), Fraction(0)), (eps_q, Fraction(1)), (-eps_q, Fraction(1))]
    # Facets of trapezoid: y >= 0, 1 - y >= 0, 1 - x - (99/100)y >= 0, 1 + x - (99/100)y >= 0
    Fq = [
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(-1), Fraction(-99, 100), Fraction(1)),
        (Fraction(1), Fraction(-99, 100), Fraction(1)),
    ]
    def Xq(p): return 2 * (p[0] + Fraction(3, 2) * p[1] + 1) / Fraction(251, 100) - 1
    def Yq(p): return (p[0] - Fraction(101, 100) * p[1] + 1) / 2
    assert Xq(Vq[0]) == -1 and Xq(Vq[2]) == 1 and Yq(Vq[0]) == 0 and Yq(Vq[2]) == 0 and Yq(Vq[1]) == 1
    # Check rational eta1^2 <= (1 - X(v)^2)/Y(v)^2 for v in {v1, v3}:
    eta1_sq_bound = min((1 - Xq(v)**2) / (Yq(v)**2) for v in [Vq[1], Vq[3]])
    eta1_q = Fraction(1, 20)
    assert eta1_q**2 <= eta1_sq_bound
    mQ = (Fraction(-99, 200), Fraction(1, 2))
    vQ = (Vq[1][0] - mQ[0], Vq[1][1] - mQ[1])
    delta_q = Fraction(1, 200)
    t2_q = ((mQ[0] - delta_q * Vq[1][0]) / (1 - delta_q), (mQ[1] - delta_q * Vq[1][1]) / (1 - delta_q))
    assert all(a * t2_q[0] + b * t2_q[1] + d >= 0 for a, b, d in Fq)
    c_q = min((a * mQ[0] + b * mQ[1] + d) / abs(a * vQ[0] + b * vQ[1]) for a, b, d in Fq if a * vQ[0] + b * vQ[1] != 0)
    C_q = max(
        max(abs(Yq(v)) / (1 + Xq(v)) for v in Vq if 1 + Xq(v) > 0),
        max(abs(Yq(v)) / (1 - Xq(v)) for v in Vq if 1 - Xq(v) > 0),
    )
    # Pick rational s = sqrt(tau) < delta_q * c_q * eta1_q / C_q so tau = s^2 is exact rational!
    s_q = (delta_q * c_q * eta1_q) / (2 * C_q)
    tau_q = s_q**2
    assert 0 < tau_q < 1
    # Exact disk-in-polytope check: for each facet (a,b,d), c0^2 >= cu^2 + cw^2 (no sqrt!)
    qdiff_q = ((Vq[2][0] - Vq[0][0]) / 2, (Vq[2][1] - Vq[0][1]) / 2)
    for a, b, d in Fq:
        c0 = a * mQ[0] + b * mQ[1] + d
        cu = (1 - tau_q) * (a * qdiff_q[0] + b * qdiff_q[1])
        cw = (c_q * s_q) * (a * vQ[0] + b * vQ[1])
        assert c0 > 0 and c0**2 > cu**2 + cw**2
    viol_q = delta_q * c_q * eta1_q * s_q - C_q * tau_q
    assert viol_q > 0
    print(f"Trapezoid(1/100) EXACT RATIONAL| tau={float(tau_q):.3e} | exact violation={viol_q} ({float(viol_q):.3e}) > 0")

    V_p5 = [[math.cos(2 * math.pi * j / 5), math.sin(2 * math.pi * j / 5)] for j in range(5)]
    F_p5 = poly2d_facets(V_p5)
    verify_polytope_pair(
        "Pentagon -> Pentagon", V_p5, F_p5, [1.0, -0.3], V_p5, F_p5, [1.0, -0.3]
    )

    V_bp = [
        [0, 0, 1],
        [0, 0, -1],
        [1, 0, 0],
        [-0.5, math.sqrt(3) / 2, 0],
        [-0.5, -math.sqrt(3) / 2, 0],
    ]
    F_bp = [
        facet_from_3pts(V_bp[a], V_bp[b], V_bp[c], [0, 0, 0])
        for a, b, c in [(0, 2, 3), (0, 3, 4), (0, 4, 2), (1, 2, 3), (1, 3, 4), (1, 4, 2)]
    ]
    verify_polytope_pair(
        "3D Bipyramid -> 3D Bipyramid", V_bp, F_bp, [0, 0, 1], V_bp, F_bp, [0, 0, 1]
    )

    V_c46 = [[t, t**2, t**3, t**4] for t in range(1, 7)]
    facet_idx = [
        (0, 1, 2, 3),
        (1, 2, 3, 4),
        (2, 3, 4, 5),
        (3, 4, 5, 0),
        (4, 5, 0, 1),
        (5, 0, 1, 2),
        (0, 1, 3, 4),
        (1, 2, 4, 5),
        (2, 3, 5, 0),
    ]
    ctr_c46 = [sum(v[i] for v in V_c46) / 6.0 for i in range(4)]
    F_c46 = [facet_from_4pts([V_c46[i] for i in idx], ctr_c46) for idx in facet_idx]
    verify_polytope_pair(
        "C_4(6) -> C_4(6)", V_c46, F_c46, [-96, 52, -12, 1], V_c46, F_c46, [-96, 52, -12, 1]
    )

    V_24 = []
    for i in range(4):
        for s in [-1.0, 1.0]:
            v = [0.0] * 4
            v[i] = s
            V_24.append(v)
    for s0 in [-0.5, 0.5]:
        for s1 in [-0.5, 0.5]:
            for s2 in [-0.5, 0.5]:
                for s3 in [-0.5, 0.5]:
                    V_24.append([s0, s1, s2, s3])
    F_24 = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in [-1.0, 1.0]:
                for sj in [-1.0, 1.0]:
                    n = [0.0] * 4
                    n[i] = -si
                    n[j] = -sj
                    F_24.append((n, 1.0))
    verify_polytope_pair(
        "24-cell -> 24-cell", V_24, F_24, [1, 0, 0, 0], V_24, F_24, [1, 0, 0, 0]
    )

    V_sp = [[-1, -1, 0], [1, -1, 0], [1, 1, 0], [-1, 1, 0], [0, 0, 1]]
    F_sp = [([0, 0, 1], 0.0)] + [
        facet_from_3pts(V_sp[4], V_sp[i], V_sp[(i + 1) % 4], [0, 0, 0.2])
        for i in range(4)
    ]
    verify_polytope_pair(
        "SquarePyramid -> C_4(6)", V_sp, F_sp, [1, 1, 0], V_c46, F_c46, [-96, 52, -12, 1]
    )

    verify_explicit_qubit_scenario()
    print("\nALL CHECKS PASSED.")
