"""Run 1504: Stepping twelve and thirteen nodes (T12 and T13).

Exact invariant turning subspaces of T12 (Phi_3), T13 (Phi_2, Phi_8), T14 (Phi_5), T15 (Phi_3);
tracking same-y pairs/triplets and dual cosets under T12 and T13;
and testing the 240 stack roots for boundedness, arrow-in-the-label, and -I symmetry.

Clean crystal only: tower.e8, tower.stack, tower.charges, tower.standard_model, pure Python stdlib.
Floats are used ONLY for approximate display of eigenvalues/norms where explicitly labelled.
"""
import sys
import json
import time
import math
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, '<local-path>')
from tower import e8, stack, charges, standard_model

t_start = time.time()

THETA = e8.THETA
OMEGA = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)  # web (0, 0, -1)


# ------------------------------------------------------------------ Exact matrix & lattice tools
def cartan_N(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n - 1):
        C[i][i + 1] = C[i + 1][i] = -1
    return C


def form(C, u, v=None):
    v = u if v is None else v
    n = len(u)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def mirror_mat(C, idx):
    """Exact integer matrix of simple reflection s_{idx+1}."""
    n = len(C)
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def half_step_mat(C, nodes_1based):
    """Product of commuting mirrors on nodes_1based (order does not matter; verified)."""
    n = len(C)
    # Verify pairwise independence
    for a in nodes_1based:
        for b in nodes_1based:
            if a != b:
                assert C[a - 1][b - 1] == 0
    M = eye(n)
    for k in nodes_1based:
        M = mat_mul(mirror_mat(C, k - 1), M)
    return M


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][m] * B[m][j] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_add(A, B, sign=1):
    return [[A[i][j] + sign * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_vec(A, v):
    return tuple(sum(row[j] * v[j] for j in range(len(v))) for row in A)


def mat_pow(A, p):
    n = len(A)
    res = eye(n)
    base = A
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def mat_eval_poly(coeffs_desc, A):
    """Evaluate polynomial (leading coeff first) at square matrix A."""
    n = len(A)
    res = [[0] * n for _ in range(n)]
    for c in coeffs_desc:
        res = mat_mul(res, A)
        if c != 0:
            for i in range(n):
                res[i][i] += c
    return res


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_det_frac(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        piv = A[c][c]
        for r in range(c + 1, n):
            fac = A[r][c] / piv
            if fac != 0:
                for j in range(c, n):
                    A[r][j] -= fac * A[c][j]
    return d


def mat_inv_frac(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            raise ValueError("Singular matrix")
        if p != c:
            A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def charpoly_int(M):
    """Exact charpoly det(tI - M) in descending order [1, c1, ..., cN] via Faddeev-LeVerrier."""
    n = len(M)
    B = eye(n)
    coeffs = [1]
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        tr = sum(MB[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            # Verify Cayley-Hamilton: MB + c_N * I == 0
            Z = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
            assert all(Z[i][j] == 0 for i in range(n) for j in range(n))
    return coeffs


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_div_exact(num, den):
    """Exact polynomial division over Q/Z; asserts zero remainder."""
    num = [F(x) for x in num]
    den = [F(x) for x in den]
    q = []
    while len(num) >= len(den):
        lead = num[0] / den[0]
        q.append(lead)
        for i in range(len(den)):
            num[i] -= lead * den[i]
        num.pop(0)
    assert all(x == 0 for x in num), f"Nonzero remainder: {num}"
    assert all(x.denominator == 1 for x in q)
    return [int(x) for x in q]


def symmetric_inertia(M):
    """Exact (pos, zero, neg) inertia of a symmetric rational matrix."""
    A = [[F(x) for x in row] for row in M]
    n = len(A)
    pos = zero = neg = 0
    for i in range(n):
        if A[i][i] == 0:
            p = next((r for r in range(i + 1, n) if A[r][r] != 0), None)
            if p is not None:
                A[i], A[p] = A[p], A[i]
                for r in range(n):
                    A[r][i], A[r][p] = A[r][p], A[r][i]
            else:
                found = None
                for r in range(i, n):
                    for c in range(r + 1, n):
                        if A[r][c] != 0:
                            found = (r, c)
                            break
                    if found:
                        break
                if found is None:
                    zero += 1
                    continue
                r, c = found
                if r != i:
                    A[i], A[r] = A[r], A[i]
                    for k in range(n):
                        A[k][i], A[k][r] = A[k][r], A[k][i]
                    if c == i:
                        c = r
                for k in range(n):
                    A[i][k] += A[c][k]
                for k in range(n):
                    A[k][i] += A[k][c]
        piv = A[i][i]
        if piv > 0:
            pos += 1
        elif piv < 0:
            neg += 1
        else:
            zero += 1
            continue
        for r in range(i + 1, n):
            fac = A[r][i] / piv
            if fac != 0:
                for c in range(i + 1, n):
                    A[r][c] -= fac * A[i][c]
    return (pos, zero, neg)


def nullspace_rref_frac(A):
    """Exact rational basis for ker(A)."""
    m, n = len(A), len(A[0])
    M = [[F(x) for x in row] for row in A]
    pivots = []
    r = 0
    for c in range(n):
        p = next((row for row in range(r, m) if M[row][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for row in range(m):
            if row != r and M[row][c] != 0:
                fac = M[row][c]
                M[row] = [M[row][k] - fac * M[r][k] for k in range(n)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    basis = []
    for free_c in range(n):
        if free_c in piv_set:
            continue
        v = [F(0)] * n
        v[free_c] = F(1)
        for row_i, pc in enumerate(pivots):
            v[pc] = -M[row_i][free_c]
        basis.append(v)
    return basis


def integer_nullspace_zbasis(A):
    """Exact Z-basis of ker(A) intersect Z^n via unimodular row reduction on A^T."""
    n = len(A[0])
    m = len(A)
    H = [list(col) for col in zip(*A)]  # n x m
    U = eye(n)

    def swap_rows(i, j):
        H[i], H[j] = H[j], H[i]
        U[i], U[j] = U[j], U[i]

    def neg_row(i):
        H[i] = [-x for x in H[i]]
        U[i] = [-x for x in U[i]]

    def add_mul_row(dst, src, q):
        # row[dst] += q * row[src]
        H[dst] = [H[dst][k] + q * H[src][k] for k in range(m)]
        U[dst] = [U[dst][k] + q * U[src][k] for k in range(n)]

    r = 0
    for c in range(m):
        while True:
            nz = [i for i in range(r, n) if H[i][c] != 0]
            if not nz:
                break
            p = min(nz, key=lambda i: abs(H[i][c]))
            if p != r:
                swap_rows(r, p)
            if H[r][c] < 0:
                neg_row(r)
            piv = H[r][c]
            changed = False
            for i in range(r + 1, n):
                if H[i][c] != 0:
                    q = H[i][c] // piv
                    if q != 0:
                        add_mul_row(i, r, -q)
                        changed = True
            # Check if any below still nonzero
            if all(H[i][c] == 0 for i in range(r + 1, n)):
                r += 1
                break
            if not changed:
                # Shouldn't happen since remainder < piv if positive, or handled by min abs
                pass
    assert abs(mat_det_frac(U)) == 1
    zbasis = [tuple(U[i]) for i in range(r, n)]
    # Verify A * b == 0 for all b
    for b in zbasis:
        assert all(x == 0 for x in mat_vec(A, b))
    # Verify dimension matches RREF
    assert len(zbasis) == len(nullspace_rref_frac(A))
    return zbasis


def lll_reduce_zbasis(basis, C):
    """Exact Fraction LLL reduction of a positive-definite Z-basis using the C-inner product."""
    d = len(basis)
    if d <= 1:
        return list(basis)
    B = [list(v) for v in basis]

    def ip(u, v):
        return F(form(C, u, v))

    def gram_schmidt():
        Bstar = []
        mu = [[F(0)] * d for _ in range(d)]
        Bnorm = [F(0)] * d
        for i in range(d):
            v = [F(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = sum(F(B[i][a]) * C[a][b] * Bstar[j][b] for a in range(len(C)) for b in range(len(C))) / Bnorm[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
            Bstar.append(v)
            Bnorm[i] = sum(v[a] * C[a][b] * v[b] for a in range(len(C)) for b in range(len(C)))
            assert Bnorm[i] > 0
        return mu, Bnorm

    def nearest_int(fr):
        # round fr to nearest integer
        num, den = fr.numerator, fr.denominator
        q, rem = divmod(abs(num), den)
        if 2 * rem >= den:
            q += 1
        return q if num >= 0 else -q

    k = 1
    while k < d:
        mu, Bnorm = gram_schmidt()
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > F(1, 2):
                q = nearest_int(mu[k][j])
                B[k] = [B[k][idx] - q * B[j][idx] for idx in range(len(B[k]))]
                mu, Bnorm = gram_schmidt()
        if Bnorm[k] >= (F(3, 4) - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    # Orient consistently (first nonzero positive)
    out = []
    for v in B:
        nz = next((x for x in v if x != 0), 0)
        if nz < 0:
            v = [-x for x in v]
        out.append(tuple(v))
    return out


def express_in_basis(basis, vec):
    """Express vec (tuple of ints/Fractions) in terms of basis vectors (exact Fractions)."""
    # Solve B^T * c = vec where B has rows = basis
    d = len(basis)
    n = len(vec)
    M = [[F(basis[j][i]) for j in range(d)] + [F(vec[i])] for i in range(n)]
    r = 0
    pivs = []
    for c in range(d):
        p = next((row for row in range(r, n) if M[row][c] != 0), None)
        assert p is not None
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for row in range(n):
            if row != r and M[row][c] != 0:
                fac = M[row][c]
                M[row] = [M[row][k] - fac * M[r][k] for k in range(d + 1)]
        pivs.append(c)
        r += 1
    for row in range(r, n):
        assert M[row][d] == 0, "Vector not in subspace!"
    coeffs = [M[i][d] for i in range(d)]
    return coeffs


def shortest_vectors_pd(basis, C, bound_mult=2):
    """Find shortest nonzero integer vectors in positive-definite lattice span_Z(basis)."""
    d = len(basis)
    G = [[form(C, basis[i], basis[j]) for j in range(d)] for i in range(d)]
    min_diag = min(G[i][i] for i in range(d))
    max_sq = min_diag * bound_mult
    # Compute Cholesky-like upper bounds via diagonal of G^-1
    Ginv = mat_inv_frac(G)
    bounds = [int(math.isqrt(int(max_sq * Ginv[i][i]))) + 1 for i in range(d)]
    best_sq = None
    best_vecs = []
    import itertools
    ranges = [range(-b, b + 1) for b in bounds]
    for c in itertools.product(*ranges):
        if not any(c):
            continue
        sq = sum(c[i] * G[i][j] * c[j] for i in range(d) for j in range(d))
        if best_sq is None or sq < best_sq:
            best_sq = sq
            best_vecs = [(c, sq)]
        elif sq == best_sq:
            best_vecs.append((c, sq))
    return best_sq, best_vecs


# ------------------------------------------------------------------ Coordinates (x, L, f; k_1..k_m)
def to_web(t):
    L = t[9]
    f = t[8] - t[9]
    x = tuple(t[i] - t[8] * THETA[i] for i in range(8))
    return (x, L, f)


def from_web(x, L, f):
    c9 = L + f
    return tuple(x[i] + c9 * THETA[i] for i in range(8)) + (c9, L)


def to_en(y, ks):
    t = from_web(*y)
    k1 = ks[0] if ks else 0
    return tuple(t[i] + k1 * OMEGA[i] for i in range(10)) + tuple(ks)


def from_en(c):
    k1 = c[10] if len(c) > 10 else 0
    t = tuple(c[i] - k1 * OMEGA[i] for i in range(10))
    return to_web(t), tuple(c[10:])


def Am_sq(ks):
    if not ks:
        return 0
    return ks[0] ** 2 + sum((ks[i] - ks[i + 1]) ** 2 for i in range(len(ks) - 1)) + ks[-1] ** 2


def web_sq(y):
    x, L, f = y
    return e8.pair(x, x) - 2 * L * f


def fmt_frac(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def fmt_tuple_frac(t):
    return [int(x) if F(x).denominator == 1 else fmt_frac(x) for x in t]


def sm_charges_x(x):
    ch = charges.all_charges(x)
    out = {
        "x2": fmt_frac(e8.pair(x, x)),
        "colour": [fmt_frac(ch["colour_1"]), fmt_frac(ch["colour_3"])],
        "weak": fmt_frac(ch["weak"]),
        "hyper_A": fmt_frac(ch["hyper_A"]),
        "electric": fmt_frac(ch["electric"]),
        "copy_triple": fmt_tuple_frac(x[5:8]),
        "hub": fmt_frac(x[3]),
    }
    if all(F(xi).denominator == 1 for xi in x):
        xi = tuple(int(v) for v in x)
        out["is_e8_root"] = e8.is_root(xi)
    else:
        out["is_e8_root"] = False
    return out


def is_real_root(C, v):
    """Exact Kac-Moody real-root test for square-2 vector in C."""
    if form(C, v) != 2:
        return False
    n = len(C)
    cur = tuple(v)
    if all(x >= 0 for x in cur):
        sgn = 1
    elif all(x <= 0 for x in cur):
        cur = tuple(-x for x in cur)
        sgn = -1
    else:
        return False
    steps = 0
    while True:
        if sum(cur) == 1 and cur.count(1) == 1 and cur.count(0) == n - 1:
            return True
        if any(x < 0 for x in cur):
            return False
        # Find node with positive pairing
        pos_nodes = [i for i in range(n) if sum(C[i][j] * cur[j] for j in range(n)) > 0]
        if not pos_nodes:
            return False
        i = pos_nodes[0]
        p = sum(C[i][j] * cur[j] for j in range(n))
        cur = tuple(cur[j] - (p if j == i else 0) for j in range(n))
        steps += 1
        assert steps < 10000


def sign_of(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def has_mixed_Lfk_signs(c):
    (x, L, f), ks = from_en(c)
    vals = [L, f] + list(ks)
    nz = [sign_of(v) for v in vals if v != 0]
    return len(set(nz)) > 1


# ------------------------------------------------------------------ Build setups
F_NODES = {
    12: [3, 2, 5, 7, 9, 11],
    13: [3, 2, 5, 7, 9, 11, 13],
    14: [3, 2, 5, 7, 9, 11, 13],
    15: [3, 2, 5, 7, 9, 11, 13, 15],
}
G_NODES = {
    12: [1, 4, 6, 8, 10, 12],
    13: [1, 4, 6, 8, 10, 12],
    14: [1, 4, 6, 8, 10, 12, 14],
    15: [1, 4, 6, 8, 10, 12, 14],
}

OUT = {}

# ==================================================================
# PART 1: Turning subspaces of T12, T13, T14, T15
# ==================================================================
print("=== PART 1: Exact invariant turning subspaces ===")
mats = {}
for N in (12, 13, 14, 15):
    C = cartan_N(N)
    FN = half_step_mat(C, F_NODES[N])
    GN = half_step_mat(C, G_NODES[N])
    TN = mat_mul(GN, FN)
    TN_inv = mat_mul(FN, GN)
    assert mat_mul(FN, FN) == eye(N)
    assert mat_mul(GN, GN) == eye(N)
    assert mat_mul(TN, TN_inv) == eye(N)
    # Verify TN preserves C
    assert mat_mul(mat_mul(mat_T(TN), C), TN) == C
    cp = charpoly_int(TN)
    mats[N] = {"C": C, "F": FN, "G": GN, "T": TN, "Tinv": TN_inv, "charpoly": cp}

# Verify charpoly factorizations
phi2 = [1, 1]                  # t + 1
phi3 = [1, 1, 1]               # t^2 + t + 1
phi5 = [1, 1, 1, 1, 1]         # t^4 + t^3 + t^2 + t + 1
phi8 = [1, 0, 0, 0, 1]         # t^4 + 1

red12 = poly_div_exact(mats[12]["charpoly"], phi3)
assert red12 == [1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1], f"Got {red12}"
red13 = poly_div_exact(mats[13]["charpoly"], poly_mul(phi2, phi8))
assert red13 == [1, 0, 0, -1, -1, -1, 0, 0, 1], f"Got {red13}"
red14 = poly_div_exact(mats[14]["charpoly"], phi5)
red15 = poly_div_exact(mats[15]["charpoly"], poly_mul(phi2, phi3))

print("E12 charpoly verified: Phi_3 *", red12)
print("E13 charpoly verified: Phi_2 * Phi_8 *", red13)
print("E14 charpoly verified: Phi_5 *", red14)
print("E15 charpoly verified: Phi_2 * Phi_3 *", red15)


def analyze_subspace(N, poly_coeffs, name, order_expected, check_pow_sign=1):
    C = mats[N]["C"]
    FN = mats[N]["F"]
    GN = mats[N]["G"]
    TN = mats[N]["T"]
    A = mat_eval_poly(poly_coeffs, TN)
    zb_raw = integer_nullspace_zbasis(A)
    zb = lll_reduce_zbasis(zb_raw, C)
    d = len(zb)
    G_gram = [[form(C, zb[i], zb[j]) for j in range(d)] for i in range(d)]
    sig = symmetric_inertia(G_gram)
    detG = mat_det_frac(G_gram)
    assert detG.denominator == 1

    # Induced matrices of T, F, G on Z-basis
    T_sub, F_sub, G_sub = [], [], []
    for vec in zb:
        tc = express_in_basis(zb, mat_vec(TN, vec))
        fc = express_in_basis(zb, mat_vec(FN, vec))
        gc = express_in_basis(zb, mat_vec(GN, vec))
        assert all(x.denominator == 1 for x in tc + fc + gc)
        T_sub.append([int(x) for x in tc])
        F_sub.append([int(x) for x in fc])
        G_sub.append([int(x) for x in gc])
    # Transpose because columns are images
    T_sub = mat_T(T_sub)
    F_sub = mat_T(F_sub)
    G_sub = mat_T(G_sub)
    assert mat_mul(G_sub, F_sub) == T_sub
    assert mat_mul(F_sub, F_sub) == eye(d)
    assert mat_mul(G_sub, G_sub) == eye(d)
    Tp = mat_pow(T_sub, order_expected)
    expected_mat = mat_scale(check_pow_sign, eye(d))
    assert Tp == expected_mat, f"{name}: T^{order_expected} != {check_pow_sign}*I"

    # Shortest vectors
    min_sq, shortest = shortest_vectors_pd(zb, C, bound_mult=2)
    shortest_vecs = []
    for c_comb, sq in shortest[:8]:
        v = tuple(sum(c_comb[i] * zb[i][j] for i in range(d)) for j in range(N))
        shortest_vecs.append({"coeffs_in_basis": list(c_comb), "sq": sq, "node_vec": list(v)})

    # Convert basis vectors to (x, L, f; k) and SM charges
    basis_info = []
    nonzero_nodes = set()
    for i, b in enumerate(zb):
        for j, val in enumerate(b):
            if val != 0:
                nonzero_nodes.add(j + 1)
        (x, L, f), ks = from_en(b)
        basis_info.append({
            "idx": i,
            "node_vec": list(b),
            "C_sq": form(C, b),
            "x": list(x),
            "L": L,
            "f": f,
            "ks": list(ks),
            "sm_on_x": sm_charges_x(x),
            "T_of_b": list(mat_vec(TN, b)),
            "F_of_b": list(mat_vec(FN, b)),
            "G_of_b": list(mat_vec(GN, b)),
        })

    out = {
        "N": N,
        "name": name,
        "dim": d,
        "zbasis": [list(b) for b in zb],
        "gram": G_gram,
        "gram_det": int(detG),
        "signature": list(sig),
        "T_sub": T_sub,
        "F_sub": F_sub,
        "G_sub": G_sub,
        "T_order_checked": order_expected,
        "T_pow_sign": check_pow_sign,
        "nonzero_nodes": sorted(nonzero_nodes),
        "min_nonzero_C_sq": min_sq,
        "num_shortest_pairs_half": len(shortest) // 2,
        "shortest_samples": shortest_vecs,
        "basis_details": basis_info,
    }
    print(f"\n[{name}] dim={d}, sig={sig}, det(Gram)={detG}, min_sq={min_sq}, nonzero_nodes={sorted(nonzero_nodes)}")
    print(f"  Gram = {G_gram}")
    print(f"  T_sub = {T_sub}")
    print(f"  F_sub = {F_sub}, G_sub = {G_sub}")
    for bi in basis_info:
        print(f"  b{bi['idx']}: vec={bi['node_vec']}, sq={bi['C_sq']}, (L,f;ks)=({bi['L']},{bi['f']};{bi['ks']}), x={bi['x']}, Q={bi['sm_on_x']['electric']}, Y={bi['sm_on_x']['hyper_A']}, T3={bi['sm_on_x']['weak']}, col={bi['sm_on_x']['colour']}")
    return out


subspaces = {}
subspaces["E12_Phi3"] = analyze_subspace(12, phi3, "E12_Phi3", 3, 1)
subspaces["E13_Phi2"] = analyze_subspace(13, phi2, "E13_Phi2", 2, 1)
subspaces["E13_Phi8"] = analyze_subspace(13, phi8, "E13_Phi8", 4, -1)
# Also verify T13^8 == +I on E13_Phi8 and (T + T^-1)^2 == 2I
T13_sub = subspaces["E13_Phi8"]["T_sub"]
assert mat_pow(T13_sub, 8) == eye(4)
T13_sub_inv = mat_pow(T13_sub, 7)
assert mat_mul(T13_sub, T13_sub_inv) == eye(4)
S_op = mat_add(T13_sub, T13_sub_inv, 1)
assert mat_mul(S_op, S_op) == mat_scale(2, eye(4))
subspaces["E13_Phi8"]["T_plus_Tinv"] = S_op
subspaces["E13_Phi8"]["T_plus_Tinv_sq_eq_2I"] = True
print("  Verified E13_Phi8: T13^8 == +I and (T13 + T13^-1)^2 == 2*I")

subspaces["E14_Phi5"] = analyze_subspace(14, phi5, "E14_Phi5", 5, 1)
subspaces["E15_Phi2"] = analyze_subspace(15, phi2, "E15_Phi2", 2, 1)
subspaces["E15_Phi3"] = analyze_subspace(15, phi3, "E15_Phi3", 3, 1)

OUT["part1_charpolys"] = {str(N): mats[N]["charpoly"] for N in (12, 13, 14, 15)}
OUT["part1_reduced_polys"] = {"12": red12, "13": red13, "14": red14, "15": red15}
OUT["part1_subspaces"] = subspaces

# Part 1b: Verify exact deleted-node connected components & Coxeter numbers explaining each cyclotomic factor
def connected_components_without(N, drop_1based):
    C = mats[N]["C"]
    keep = [i for i in range(1, N + 1) if i not in drop_1based]
    seen = set()
    comps = []
    for start in keep:
        if start in seen:
            continue
        comp = []
        q = [start]
        seen.add(start)
        while q:
            u = q.pop(0)
            comp.append(u)
            for v in keep:
                if v not in seen and C[u - 1][v - 1] != 0:
                    seen.add(v)
                    q.append(v)
        comps.append(sorted(comp))
    return comps


cut_checks = {}
for label, N, drop, sub_key in (
    ("E12_Phi3", 12, [2, 4, 7, 10], "E12_Phi3"),
    ("E13_Phi8", 13, [6], "E13_Phi8"),
    ("E14_Phi5", 14, [5, 10], "E14_Phi5"),
    ("E15_Phi3", 15, [2, 4, 7, 10, 13], "E15_Phi3"),
):
    comps = connected_components_without(N, drop)
    # Also verify every basis vector of sub_key has 0 on drop and pairs to 0 with drop
    zb = subspaces[sub_key]["zbasis"]
    C = mats[N]["C"]
    zeros_on_drop = all(b[d - 1] == 0 for b in zb for d in drop)
    orth_to_drop = all(sum(C[d - 1][j] * b[j] for j in range(N)) == 0 for b in zb for d in drop)
    assert zeros_on_drop and orth_to_drop
    cut_checks[label] = {"dropped_nodes": drop, "components": comps, "zeros_on_drop": zeros_on_drop, "orth_to_drop": orth_to_drop}
    print(f"  Cut check {label}: drop {drop} -> components {comps} (orth={orth_to_drop})")

OUT["part1_cut_checks"] = cut_checks


# ==================================================================
# PART 2: Tracking same-y pairs/triplets and dual cosets (E12, E13)
# ==================================================================
print("\n=== PART 2: Tracking same-y pairs/triplets and dual cosets ===")
SM = standard_model.build()
ROWS_BY_IDX = {r["i"]: r for r in SM["rows"]}


def find_root_by(pred):
    for r in SM["rows"]:
        if pred(r):
            return e8.ROOTS[r["i"]], r
    raise RuntimeError("not found")


a_e1, info_e1 = find_root_by(lambda r: r["cp"] == [1, 0, 0] and r["mem"] == "e")
r1 = e8.ROOTS[0]
r2 = next(r for r in e8.ROOTS if e8.pair(r1, r) == 0)
x_h2 = e8.add(r1, r2)
assert e8.pair(x_h2, x_h2) == 4
print("a_e1 =", a_e1, "info:", info_e1["i"], info_e1["name"])
print("x_h2 =", x_h2)

STEPS_SHOW = [0, 1, 2, 3, 5, 10]


def track_orbit(N, v0, max_step=10, use_inv=False):
    C = mats[N]["C"]
    M = mats[N]["Tinv"] if use_inv else mats[N]["T"]
    cur = tuple(v0)
    out = {}
    for st in range(max_step + 1):
        if st in STEPS_SHOW:
            (x, L, f), ks = from_en(cur)
            out[st] = {
                "c": list(cur),
                "x": list(x),
                "L": L,
                "f": f,
                "ks": list(ks),
                "x2": e8.pair(x, x),
                "m_web": L * f - e8.pair(x, x) // 2,
                "C_sq": form(C, cur),
                "q_mod3": (ks[0] + ks[1]) % 3 if N == 12 else None,
                "charges_x": sm_charges_x(x),
            }
        cur = mat_vec(M, cur)
    return out


def compare_pair_e12(label, v1, v2):
    res = {}
    for direction, use_inv in (("T12", False), ("T12_inv", True)):
        o1 = track_orbit(12, v1, 10, use_inv)
        o2 = track_orbit(12, v2, 10, use_inv)
        rows = []
        for st in STEPS_SHOW:
            s1, s2 = o1[st], o2[st]
            diff = tuple(b - a for a, b in zip(s1["c"], s2["c"]))
            (dx, dL, df), dks = from_en(diff)
            same_y = (s1["x"] == s2["x"] and s1["L"] == s2["L"] and s1["f"] == s2["f"])
            rows.append({
                "step": st,
                "v1_Lf_k": [s1["L"], s1["f"], s1["ks"][0], s1["ks"][1]],
                "v1_q3": s1["q_mod3"],
                "v1_x2": s1["x2"],
                "v2_Lf_k": [s2["L"], s2["f"], s2["ks"][0], s2["ks"][1]],
                "v2_q3": s2["q_mod3"],
                "v2_x2": s2["x2"],
                "same_y": same_y,
                "diff_Lf_k": [dL, df, dks[0], dks[1]],
                "diff_x2": e8.pair(dx, dx),
                "diff_C_sq": form(mats[12]["C"], diff),
                "diff_max_abs": max(abs(z) for z in diff),
            })
        res[direction] = rows
    print(f"\n[E12 pair: {label}]")
    for row in res["T12"]:
        print(f"  step {row['step']:2d}: v1={row['v1_Lf_k']} q={row['v1_q3']} | v2={row['v2_Lf_k']} q={row['v2_q3']} | same_y={row['same_y']} | diff={row['diff_Lf_k']} max|d|={row['diff_max_abs']}")
    return res


e12_pairs = {}
# Light-line pairs
y_pf = ((0,) * 8, 0, 1)
y_e1 = (a_e1, 1, 1)
assert is_real_root(mats[12]["C"], to_en(y_pf, (1, 0))) and is_real_root(mats[12]["C"], to_en(y_pf, (1, 1)))
assert is_real_root(mats[12]["C"], to_en(y_e1, (1, 0))) and is_real_root(mats[12]["C"], to_en(y_e1, (1, 1)))

e12_pairs["light_pure_frame"] = compare_pair_e12("light (0,0,1): (1,0) vs (1,1)", to_en(y_pf, (1, 0)), to_en(y_pf, (1, 1)))
e12_pairs["light_a_e1"] = compare_pair_e12("light (a_e1,1,1): (1,0) vs (1,1)", to_en(y_e1, (1, 0)), to_en(y_e1, (1, 1)))

# m_web = 3 same-y pair
y_m3 = (a_e1, 2, 2)
assert is_real_root(mats[12]["C"], to_en(y_m3, (2, 0))) and is_real_root(mats[12]["C"], to_en(y_m3, (2, 2)))
e12_pairs["m3_a_e1"] = compare_pair_e12("m_web=3 (a_e1,2,2): (2,0) vs (2,2)", to_en(y_m3, (2, 0)), to_en(y_m3, (2, 2)))

# m_web = 2 singlet (x_h2, 2, 2; 2, 1)
v_m2_singlet = to_en((x_h2, 2, 2), (2, 1))
assert is_real_root(mats[12]["C"], v_m2_singlet)
e12_m2_singlet = {
    "T12": track_orbit(12, v_m2_singlet, 10, False),
    "T12_inv": track_orbit(12, v_m2_singlet, 10, True),
}
print("\n[E12 m_web=2 singlet (x_h2, 2, 2; 2, 1)]")
for st in STEPS_SHOW:
    s = e12_m2_singlet["T12"][st]
    print(f"  step {st:2d}: (L,f;k1,k2)=({s['L']},{s['f']};{s['ks'][0]},{s['ks'][1]}), q_mod3={s['q_mod3']}, x2={s['x2']}, m_web={s['m_web']}")

# Dual weights of E12
C12_inv = mat_inv_frac(mats[12]["C"])
w11 = tuple(C12_inv[10])  # node 11 fundamental weight
w12 = tuple(C12_inv[11])  # node 12 fundamental weight
assert from_en(w11) == (((F(0),) * 8, F(0), F(0)), (F(2, 3), F(1, 3)))
assert from_en(w12) == (((F(0),) * 8, F(0), F(0)), (F(1, 3), F(2, 3)))


def coset_of_dual(w, basis_w1):
    """Return k in 0..d-1 such that w - k*basis_w1 is in Z^N."""
    N = len(w)
    # Test k = 0, 1, ..., 10
    for k in range(10):
        diff = [F(w[i]) - k * F(basis_w1[i]) for i in range(N)]
        if all(x.denominator == 1 for x in diff):
            return k
    raise RuntimeError("Not in cyclic coset")


def track_dual_e12(w, name):
    FN = mats[12]["F"]
    GN = mats[12]["G"]
    TN = mats[12]["T"]
    Fw = tuple(sum(F(FN[i][j]) * w[j] for j in range(12)) for i in range(12))
    Gw = tuple(sum(F(GN[i][j]) * w[j] for j in range(12)) for i in range(12))
    Tw = tuple(sum(F(TN[i][j]) * w[j] for j in range(12)) for i in range(12))
    c0 = coset_of_dual(w, w12)
    cF = coset_of_dual(Fw, w12)
    cG = coset_of_dual(Gw, w12)
    cT = coset_of_dual(Tw, w12)
    # Track steps 0, 1, 2, 3, 5, 10
    cur = w
    steps = {}
    for st in range(11):
        if st in STEPS_SHOW:
            (x, L, f), ks = from_en(cur)
            steps[st] = {
                "c": fmt_tuple_frac(cur),
                "L": fmt_frac(L),
                "f": fmt_frac(f),
                "ks": fmt_tuple_frac(ks),
                "x2": fmt_frac(e8.pair(x, x)),
                "coset_mod_Z12_as_k_w12": coset_of_dual(cur, w12),
                "C_sq": fmt_frac(form(mats[12]["C"], cur)),
            }
        cur = tuple(sum(F(TN[i][j]) * cur[j] for j in range(12)) for i in range(12))
    print(f"\n[E12 dual {name}] coset(w)={c0}*w12, F={cF}*w12, G={cG}*w12, T={cT}*w12")
    for st in STEPS_SHOW:
        s = steps[st]
        print(f"  step {st:2d}: (L,f;k1,k2)=({s['L']},{s['f']};{s['ks'][0]},{s['ks'][1]}), x2={s['x2']}, coset={s['coset_mod_Z12_as_k_w12']}*w12")
    return {"coset_init": c0, "coset_F": cF, "coset_G": cG, "coset_T": cT, "steps": steps}


e12_dual = {
    "w11": track_dual_e12(w11, "w11 = (0; 2/3, 1/3)"),
    "w12": track_dual_e12(w12, "w12 = (0; 1/3, 2/3)"),
}


# E13 triplets and dual cosets
def compare_triplet_e13(label, v1, v2, v3):
    res = {}
    for direction, use_inv in (("T13", False), ("T13_inv", True)):
        o1 = track_orbit(13, v1, 10, use_inv)
        o2 = track_orbit(13, v2, 10, use_inv)
        o3 = track_orbit(13, v3, 10, use_inv)
        rows = []
        for st in STEPS_SHOW:
            s1, s2, s3 = o1[st], o2[st], o3[st]
            y1 = (s1["x"], s1["L"], s1["f"])
            y2 = (s2["x"], s2["L"], s2["f"])
            y3 = (s3["x"], s3["L"], s3["f"])
            d12 = tuple(b - a for a, b in zip(s1["c"], s2["c"]))
            d23 = tuple(b - a for a, b in zip(s2["c"], s3["c"]))
            d13 = tuple(b - a for a, b in zip(s1["c"], s3["c"]))
            rows.append({
                "step": st,
                "v1_Lf_k": [s1["L"], s1["f"]] + s1["ks"],
                "v2_Lf_k": [s2["L"], s2["f"]] + s2["ks"],
                "v3_Lf_k": [s3["L"], s3["f"]] + s3["ks"],
                "same_y_12": y1 == y2,
                "same_y_23": y2 == y3,
                "same_y_13": y1 == y3,
                "d12_sq": form(mats[13]["C"], d12),
                "d23_sq": form(mats[13]["C"], d23),
                "d13_sq": form(mats[13]["C"], d13),
                "d12_max_abs": max(abs(z) for z in d12),
                "d23_max_abs": max(abs(z) for z in d23),
            })
        res[direction] = rows
    print(f"\n[E13 triplet: {label}]")
    for row in res["T13"]:
        print(f"  step {row['step']:2d}: v1={row['v1_Lf_k']} | v2={row['v2_Lf_k']} | v3={row['v3_Lf_k']} | same_y=({row['same_y_12']},{row['same_y_23']},{row['same_y_13']}) max|d12|={row['d12_max_abs']} max|d23|={row['d23_max_abs']}")
    return res


e13_triplets = {}
for name, y in (("light_pure_frame", y_pf), ("light_a_e1", y_e1)):
    vs = [to_en(y, ks) for ks in ((1, 0, 0), (1, 1, 0), (1, 1, 1))]
    assert all(is_real_root(mats[13]["C"], v) for v in vs)
    e13_triplets[name] = compare_triplet_e13(name, *vs)

vs_m2 = [to_en((x_h2, 2, 2), ks) for ks in ((2, 1, 0), (2, 1, 1), (2, 2, 1))]
assert all(is_real_root(mats[13]["C"], v) for v in vs_m2)
e13_triplets["m2_x_h2"] = compare_triplet_e13("m_web=2 (x_h2,2,2): (2,1,0),(2,1,1),(2,2,1)", *vs_m2)

# E13 dual cosets
C13_inv = mat_inv_frac(mats[13]["C"])
w1_13 = tuple(C13_inv[12])  # node 13 fundamental weight
print("\nE13 w1 =", fmt_tuple_frac(from_en(w1_13)[1]), "sq =", fmt_frac(form(mats[13]["C"], w1_13)))
e13_dual = {}
for mult in (1, 2, 3):
    w = tuple(mult * x for x in w1_13)
    FN = mats[13]["F"]
    GN = mats[13]["G"]
    TN = mats[13]["T"]
    Fw = tuple(sum(F(FN[i][j]) * w[j] for j in range(13)) for i in range(13))
    Gw = tuple(sum(F(GN[i][j]) * w[j] for j in range(13)) for i in range(13))
    Tw = tuple(sum(F(TN[i][j]) * w[j] for j in range(13)) for i in range(13))
    cur = w
    steps = {}
    for st in range(11):
        if st in STEPS_SHOW:
            (x, L, f), ks = from_en(cur)
            steps[st] = {
                "L": fmt_frac(L),
                "f": fmt_frac(f),
                "ks": fmt_tuple_frac(ks),
                "x2": fmt_frac(e8.pair(x, x)),
                "coset_mod_Z13": coset_of_dual(cur, w1_13),
                "C_sq": fmt_frac(form(mats[13]["C"], cur)),
            }
        cur = tuple(sum(F(TN[i][j]) * cur[j] for j in range(13)) for i in range(13))
    e13_dual[f"{mult}*w1"] = {
        "coset_init": coset_of_dual(w, w1_13),
        "coset_F": coset_of_dual(Fw, w1_13),
        "coset_G": coset_of_dual(Gw, w1_13),
        "coset_T": coset_of_dual(Tw, w1_13),
        "sq": fmt_frac(form(mats[13]["C"], w)),
        "steps": steps,
    }
    print(f"[E13 dual {mult}*w1] sq={e13_dual[f'{mult}*w1']['sq']}, coset init={coset_of_dual(w, w1_13)}, F={coset_of_dual(Fw, w1_13)}, G={coset_of_dual(Gw, w1_13)}, T={coset_of_dual(Tw, w1_13)}")

OUT["part2_e12_pairs"] = e12_pairs
OUT["part2_e12_m2_singlet"] = e12_m2_singlet
OUT["part2_e12_dual"] = e12_dual
OUT["part2_e13_triplets"] = e13_triplets
OUT["part2_e13_dual"] = e13_dual

# Part 2b: Trace difference vectors T12^n(e_12) and T13^n(e_13), T13^n(e_12) for n = 0..20
def trace_node_diff(N, node_1based, steps=20):
    TN = mats[N]["T"]
    v = tuple(1 if i == node_1based - 1 else 0 for i in range(N))
    out = []
    cur = v
    for st in range(steps + 1):
        (x, L, f), ks = from_en(cur)
        out.append({
            "step": st,
            "max_abs": max(abs(z) for z in cur),
            "L": L, "f": f, "ks": list(ks),
            "x2": e8.pair(x, x),
        })
        cur = mat_vec(TN, cur)
    return out


diff_growth = {
    "T12_e12": trace_node_diff(12, 12, 20),
    "T13_e13": trace_node_diff(13, 13, 20),
    "T13_e12": trace_node_diff(13, 12, 20),
}
print("\n[Difference growth n=0..20]")
for kname, rows in diff_growth.items():
    print(f"  {kname}: max|c| = {[r['max_abs'] for r in rows]}")
OUT["part2b_diff_growth"] = diff_growth


# ==================================================================
# PART 3: 240 stack roots under T12 and T13
# ==================================================================
print("\n=== PART 3: 240 stack roots under T12 and T13 ===")


def analyze_240_roots(N):
    C = mats[N]["C"]
    TN = mats[N]["T"]
    Tinv = mats[N]["Tinv"]
    FN = mats[N]["F"]
    GN = mats[N]["G"]

    # Check -I commutation with all N simple mirrors
    opp_commutes = True
    for i in range(N):
        Si = mirror_mat(C, i)
        # Check Si(-v) == -Si(v) for basis vectors
        for j in range(N):
            ej = tuple(1 if k == j else 0 for k in range(N))
            neg_ej = tuple(-x for x in ej)
            if mat_vec(Si, neg_ej) != tuple(-x for x in mat_vec(Si, ej)):
                opp_commutes = False

    # Boundedness check: check annihilating polynomial of bounded eigenspaces
    if N == 12:
        ann_bounded = mat_eval_poly(phi3, TN)
    else:
        ann_bounded = mat_eval_poly(poly_mul(phi2, phi8), TN)

    roots_N = [tuple(a) + (0,) * (N - 8) for a in e8.ROOTS]
    bounded_by_poly = sum(1 for v in roots_N if all(x == 0 for x in mat_vec(ann_bounded, v)))

    # Track steps 0..20 for max|c| and steps 1, 2, 5, 10 for signs
    step_stats = {}
    for direction, M in ((f"T{N}", TN), (f"T{N}_inv", Tinv)):
        cur_list = list(roots_N)
        dir_stats = {}
        max_abs_at_20 = []
        k1_at_10 = []
        mixed_k1_nz_1_to_20 = []
        mixed_all_1_to_20 = []
        for st in range(1, 21):
            cur_list = [mat_vec(M, v) for v in cur_list]
            mk_nz = sum(1 for v in cur_list if from_en(v)[1][0] != 0 and has_mixed_Lfk_signs(v))
            mk_all = sum(1 for v in cur_list if has_mixed_Lfk_signs(v))
            mixed_k1_nz_1_to_20.append(mk_nz)
            mixed_all_1_to_20.append(mk_all)
            if st in (1, 2, 5, 10):
                L_cnt = Counter()
                k1_cnt = Counter()
                mixed_all = 0
                mixed_k1_nz = 0
                mixed_examples = []
                for idx_r, v in enumerate(cur_list):
                    (x, L, f), ks = from_en(v)
                    L_cnt[sign_of(L)] += 1
                    k1_cnt[sign_of(ks[0])] += 1
                    mx = has_mixed_Lfk_signs(v)
                    if mx:
                        mixed_all += 1
                        if ks[0] != 0:
                            mixed_k1_nz += 1
                        if len(mixed_examples) < 5:
                            mixed_examples.append({"root_idx": idx_r, "L": L, "f": f, "ks": list(ks)})
                dir_stats[str(st)] = {
                    "L_pos_zero_neg": [L_cnt[1], L_cnt[0], L_cnt[-1]],
                    "k1_pos_zero_neg": [k1_cnt[1], k1_cnt[0], k1_cnt[-1]],
                    "mixed_all": mixed_all,
                    "mixed_k1_nz": mixed_k1_nz,
                    "mixed_examples": mixed_examples,
                }
            if st == 10:
                k1_at_10 = [sign_of(from_en(v)[1][0]) for v in cur_list]
            if st == 20:
                max_abs_at_20 = [max(abs(z) for z in v) for v in cur_list]
        step_stats[direction] = {
            "steps": dir_stats,
            "mixed_k1_nz_1_to_20": mixed_k1_nz_1_to_20,
            "mixed_all_1_to_20": mixed_all_1_to_20,
            "min_max_abs_at_20": min(max_abs_at_20),
            "max_max_abs_at_20": max(max_abs_at_20),
        }
        if direction == f"T{N}":
            k1_fwd_10 = k1_at_10
        else:
            k1_inv_10 = k1_at_10

    # Quadrant table at step 10 by sixteen vs mirror vs non-copy
    quads_all = Counter()
    quads_sixteen = Counter()
    quads_mirror = Counter()
    quads_noncopy = Counter()
    for i, r_sm in enumerate(SM["rows"]):
        assert r_sm["i"] == i
        pair_sgn = (k1_fwd_10[i], k1_inv_10[i])
        quads_all[pair_sgn] += 1
        if r_sm["ck"] == "sixteen":
            quads_sixteen[pair_sgn] += 1
        elif r_sm["ck"] == "mirror":
            quads_mirror[pair_sgn] += 1
        else:
            quads_noncopy[pair_sgn] += 1

    # Verify exact -I pairing between sixteen and mirror
    for i in range(240):
        neg_idx = e8.INDEX[e8.neg(e8.ROOTS[i])]
        assert k1_fwd_10[neg_idx] == -k1_fwd_10[i]
        assert k1_inv_10[neg_idx] == -k1_inv_10[i]

    def fmt_quad(cnt):
        return {f"({a},{b})": cnt[(a, b)] for a in (1, -1, 0) for b in (1, -1, 0) if cnt[(a, b)] > 0}

    print(f"\n[240 stack roots in E{N}] opp_commutes={opp_commutes}, bounded_by_cyclotomic={bounded_by_poly}")
    for dname in (f"T{N}", f"T{N}_inv"):
        st_info = step_stats[dname]
        print(f"  {dname}: step20 max|c| range=[{st_info['min_max_abs_at_20']}, {st_info['max_max_abs_at_20']}]")
        print(f"    mixed_k1_nz(1..20)={st_info['mixed_k1_nz_1_to_20']}, mixed_all(1..20)={st_info['mixed_all_1_to_20']}")
        for st in ("1", "2", "5", "10"):
            d = st_info["steps"][st]
            print(f"    step {int(st):2d}: L={d['L_pos_zero_neg']}, k1={d['k1_pos_zero_neg']}, mixed_all={d['mixed_all']}, mixed_k1_nz={d['mixed_k1_nz']}")
    print("  Step 10 (k1_fwd, k1_inv) quadrants:")
    print("    all:", fmt_quad(quads_all))
    print("    sixteen:", fmt_quad(quads_sixteen))
    print("    mirror:", fmt_quad(quads_mirror))
    print("    noncopy:", fmt_quad(quads_noncopy))

    return {
        "N": N,
        "opp_commutes_all_mirrors": opp_commutes,
        "bounded_in_cyclotomic_subspace": bounded_by_poly,
        "orbits": step_stats,
        "step10_k1_quadrants": {
            "all": fmt_quad(quads_all),
            "sixteen": fmt_quad(quads_sixteen),
            "mirror": fmt_quad(quads_mirror),
            "noncopy": fmt_quad(quads_noncopy),
        },
    }


OUT["part3_E12_240_roots"] = analyze_240_roots(12)
OUT["part3_E13_240_roots"] = analyze_240_roots(13)

elapsed = time.time() - t_start
OUT["runtime_seconds"] = round(elapsed, 4)
print(f"\nDone in {elapsed:.4f}s")

with open("<local-path>", "w") as f:
    json.dump(OUT, f, indent=2)
