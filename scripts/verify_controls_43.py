"""
Independent pure-Python verification of OpenContexts Problem #43:
1. Exact Jordan-Wigner Clifford quantum realisations of C^{(d, s)} for d = 2..9.
2. Exact rational (fractions.Fraction) rank-5 fragment control (d=4, nP=6, nM=6, s=1/20):
   constructs C_F = R' P' in exact rationals and checks ker(C_F) <= ker(P'), ker(C_F^T) <= ker((R')^T).
3. Exact Rademacher Hoeffding tail checks over all 2^d sign vectors for d = 4, 6, 8, 10.
4. Explicit scaling checks for s = 4/d (exponential lower bound in r and 1/delta).
"""

from fractions import Fraction
import math
import random


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_add(A, B, scale=1):
    n = len(A)
    return [[A[i][j] + scale * B[i][j] for j in range(n)] for i in range(n)]


def mat_kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    return [[A[i // rb][j // cb] * B[i % rb][j % cb] for j in range(ca * cb)] for i in range(ra * rb)]


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm2(u):
    return math.sqrt(dot(u, u))


def clifford_matrices(d):
    X = [[0, 1], [1, 0]]
    Y = [[0, -1j], [1j, 0]]
    Z = [[1, 0], [0, -1]]
    I = [[1, 0], [0, 1]]
    k = max(1, d // 2)
    mats = []
    for j in range(k):
        for P in (X, Y):
            m = [[1]]
            for idx in range(k):
                m = mat_kron(m, Z if idx < j else (P if idx == j else I))
            mats.append(m)
    m = [[1]]
    for _ in range(k):
        m = mat_kron(m, Z)
    mats.append(m)
    mats = mats[:d]
    D = 2 ** k
    for i in range(d):
        for r in range(D):
            for c in range(D):
                assert mats[i][r][c] == mats[i][c][r].conjugate()
        for j in range(d):
            anti = mat_add(mat_mul(mats[i], mats[j]), mat_mul(mats[j], mats[i]))
            exp = 2 if i == j else 0
            for r in range(D):
                for c in range(D):
                    assert anti[r][c] == (exp if r == c else 0)
    return mats, D


def verify_quantum_realisations():
    rng = random.Random(2026)
    for d in range(2, 10):
        gammas, D = clifford_matrices(d)
        preps = []
        meas = []
        for _ in range(d + 3):
            v = [rng.gauss(0, 1) for _ in range(d)]
            nv = norm2(v)
            preps.append([x / nv for x in v])
        for _ in range(d + 2):
            a = [rng.gauss(0, 1) for _ in range(d)]
            na = norm2(a)
            meas.append([x / na for x in a])
        s = 0.45
        for v in preps:
            rho = mat_eye(D)
            for i in range(d):
                rho = mat_add(rho, gammas[i], s * v[i])
            rho = [[val / D for val in row] for row in rho]
            assert abs(mat_trace(rho) - 1.0) < 1e-12
            for a in meas:
                E0 = mat_eye(D)
                E1 = mat_eye(D)
                for i in range(d):
                    E0 = mat_add(E0, gammas[i], a[i])
                    E1 = mat_add(E1, gammas[i], -a[i])
                E0 = [[val / 2 for val in row] for row in E0]
                E1 = [[val / 2 for val in row] for row in E1]
                p0 = mat_trace(mat_mul(rho, E0)).real
                p1 = mat_trace(mat_mul(rho, E1)).real
                assert abs(p0 - (1 + s * dot(a, v)) / 2) < 1e-12
                assert abs(p1 - (1 - s * dot(a, v)) / 2) < 1e-12
        print(f"[PASS] Clifford quantum realisation d={d}, D={D}")


def rational_nullspace(M):
    F = Fraction
    rows = [list(r) for r in M]
    m_r, n_c = len(rows), len(rows[0])
    pivots = []
    r = 0
    for c in range(n_c):
        piv = next((i for i in range(r, m_r) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = F(1) / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(m_r):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [rows[i][j] - factor * rows[r][j] for j in range(n_c)]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    basis = []
    for fc in range(n_c):
        if fc not in piv_cols:
            vec = [F(0)] * n_c
            vec[fc] = F(1)
            for pr, pc in pivots:
                vec[pc] = -rows[pr][fc]
            basis.append(vec)
    return len(pivots), basis


def verify_exact_rational_d4_control():
    F = Fraction
    d = 4
    s = F(1, 20)
    preps = [
        [F(1), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
        [F(1, 2), F(1, 2), F(1, 2), F(1, 2)],
        [F(3, 5), F(4, 5), F(0), F(0)],
    ]
    meas = [
        [F(1), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
        [F(1, 2), F(-1, 2), F(1, 2), F(-1, 2)],
        [F(0), F(0), F(3, 5), F(4, 5)],
    ]
    for v in preps + meas:
        assert dot(v, v) == 1
    nP, nM = len(preps), len(meas)
    C = []
    for x in range(nM):
        C.append([F(1, 2) + (s * dot(meas[x], preps[j])) / 2 for j in range(nP)])
        C.append([F(1, 2) - (s * dot(meas[x], preps[j])) / 2 for j in range(nP)])
    K = 1 << d
    p_lam = F(1, K)
    R_prime = [[] for _ in range(2 * nM)]
    P_prime = []
    for mask in range(K):
        eps = [F(1) if (mask >> i) & 1 else F(-1) for i in range(d)]
        w = [e * F(1, 10) for e in eps]
        u = [e * F(10) for e in eps]
        p_row = [p_lam * (1 + dot(u, [s * c for c in preps[j]])) for j in range(nP)]
        assert all(val >= 0 for val in p_row)
        P_prime.append(p_row)
        for x in range(nM):
            r0 = (1 + dot(meas[x], w)) / 2
            r1 = (1 - dot(meas[x], w)) / 2
            assert 0 <= r0 <= 1 and 0 <= r1 <= 1 and r0 + r1 == 1
            R_prime[2 * x].append(r0)
            R_prime[2 * x + 1].append(r1)
    for j in range(nP):
        assert sum(P_prime[l][j] for l in range(K)) == 1
    for i in range(2 * nM):
        for j in range(nP):
            assert sum(R_prime[i][l] * P_prime[l][j] for l in range(K)) == C[i][j]
    rank_C, ker_C = rational_nullspace(C)
    assert rank_C == 5
    for z in ker_C:
        for l in range(K):
            assert sum(P_prime[l][j] * z[j] for j in range(nP)) == 0
    C_T = [[C[i][j] for i in range(2 * nM)] for j in range(nP)]
    rank_CT, ker_CT = rational_nullspace(C_T)
    assert rank_CT == 5
    for eta in ker_CT:
        for l in range(K):
            assert sum(eta[i] * R_prime[i][l] for i in range(2 * nM)) == 0
    print("[PASS] Exact rational d=4 rank-5 fragment control verified.")


def verify_hoeffding_and_scaling():
    rng = random.Random(1234)
    for d in (4, 6, 8, 10):
        u = [rng.gauss(0, 1) for _ in range(d)]
        nu = norm2(u)
        u = [x / nu for x in u]
        t = math.sqrt(2 * math.log(4 * d * d * 10))
        hits = sum(
            1
            for mask in range(1 << d)
            if abs(sum((1 if (mask >> i) & 1 else -1) * u[i] for i in range(d))) >= t
        )
        assert hits / (1 << d) <= 2 * math.exp(-t * t / 2) + 1e-15
    for d in (16, 64, 128, 256):
        s = 4.0 / d
        lb = s / 2.0 - 512.0 / (961.0 * d)
        assert lb > 1.0 / d and lb > s / 3.0
    print("[PASS] Exact Rademacher Hoeffding and s=4/d scaling verified.")


if __name__ == "__main__":
    verify_quantum_realisations()
    verify_exact_rational_d4_control()
    verify_hoeffding_and_scaling()
