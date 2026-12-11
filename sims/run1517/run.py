"""Run 1517: Turning Pockets E18_Phi12, E25_Phi18, E38_Phi30, and the 5-Rung Coxeter Ladder
on the Four Matter Copies.

Clean crystal only: tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py.
Pure Python 3.9 stdlib (exact integers and Fractions).
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model

t0 = time.time()

LAB = standard_model.LAB          # [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]
MEMBERS = standard_model.MEMBERS  # ["u", "d", "u^c", "d^c", "nu", "e", "e^c", "nu^c"]
RO = e8.ROOTS
IDX = e8.INDEX


# ---------------------------------------------------------------------------
# Exact linear algebra, polynomial, saturation, and LLL helpers
# ---------------------------------------------------------------------------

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


def edges_of_C(C):
    n = len(C)
    return [(i, j) for i in range(n) for j in range(i + 1, n) if C[i][j] == -1]


def fast_form(edges, u, v=None):
    if v is None:
        v = u
    s = 2 * sum(a * b for a, b in zip(u, v))
    for i, j in edges:
        s -= u[i] * v[j] + u[j] * v[i]
    return s


def slow_form(C, u, v=None):
    if v is None:
        v = u
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    # Skip zero entries for speed
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        Ai = A[i]
        Oi = out[i]
        for m in range(k):
            a = Ai[m]
            if a:
                Bm = B[m]
                for j in range(c):
                    if Bm[j]:
                        Oi[j] += a * Bm[j]
    return out


def mat_vec(A, v):
    return tuple(sum(row[j] * v[j] for j in range(len(v)) if row[j]) for row in A)


def mat_eval_poly(coeffs_desc, A):
    n = len(A)
    res = [[0] * n for _ in range(n)]
    for c in coeffs_desc:
        res = mat_mul(res, A)
        if c != 0:
            for i in range(n):
                res[i][i] += c
    return res


def mirror_mat(C, idx):
    n = len(C)
    M = eye(n)
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def bipartite_mats(C):
    n = len(C)
    f_nodes = [i for i in range(1, n + 1) if i in {2, 3} or (i >= 5 and i % 2 == 1)]
    g_nodes = [i for i in range(1, n + 1) if i not in f_nodes]
    F_mat = eye(n)
    for k in f_nodes:
        F_mat = mat_mul(mirror_mat(C, k - 1), F_mat)
    G_mat = eye(n)
    for k in g_nodes:
        G_mat = mat_mul(mirror_mat(C, k - 1), G_mat)
    T_mat = mat_mul(G_mat, F_mat)
    assert mat_mul(F_mat, F_mat) == eye(n)
    assert mat_mul(G_mat, G_mat) == eye(n)
    return f_nodes, g_nodes, F_mat, G_mat, T_mat


def poly_divmod_int(num, den):
    assert den[0] == 1
    rem = list(num)
    if len(rem) < len(den):
        return [0], rem
    q = []
    while len(rem) >= len(den):
        lead = rem[0]
        q.append(lead)
        if lead != 0:
            for i in range(len(den)):
                rem[i] -= lead * den[i]
        rem.pop(0)
    while len(rem) > 1 and rem[0] == 0:
        rem.pop(0)
    return q, rem


def cyclotomic_polys(kmax):
    phis = {}
    for k in range(1, kmax + 1):
        p = [1] + [0] * (k - 1) + [-1]
        for d in range(1, k):
            if k % d == 0:
                p, rem = poly_divmod_int(p, phis[d])
                assert all(x == 0 for x in rem)
        phis[k] = p
    return phis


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
        piv = A[c][c]
        d *= piv
        for r in range(c + 1, n):
            fac = A[r][c] / piv
            if fac != 0:
                for j in range(c, n):
                    A[r][j] -= fac * A[c][j]
    return d


def inv_mat_frac(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[p] = aug[p], aug[c]
        piv = aug[c][c]
        aug[c] = [x / piv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def symmetric_inertia(M):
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


def rational_nullspace_int(A):
    """Exact rational RREF on integer matrix A, returning primitive integer basis of ker(A)."""
    m, n = len(A), len(A[0])
    M = [[F(x) for x in row] for row in A]
    piv_cols = []
    r = 0
    for c in range(n):
        if r == m:
            break
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][k] - fac * M[r][k] for k in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [F(0)] * n
        vec[fc] = F(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        lcm_d = 1
        for x in vec:
            lcm_d = (lcm_d * x.denominator) // math.gcd(lcm_d, x.denominator)
        ivec = [int(x * lcm_d) for x in vec]
        g = 0
        for x in ivec:
            g = math.gcd(g, abs(x))
        if g > 1:
            ivec = [x // g for x in ivec]
        basis.append(ivec)
    for b in basis:
        assert all(x == 0 for x in mat_vec(A, b))
    return basis


def integer_nullspace_saturated(A):
    """Exact Z-basis of ker(A) intersect Z^n via rational RREF + unimodular saturation."""
    n = len(A[0])
    B = rational_nullspace_int(A)
    d = len(B)
    W_orig = [[B[j][i] for j in range(d)] for i in range(n)]
    W = [list(row) for row in W_orig]
    V = eye(n)

    def swap_rows(i, j):
        W[i], W[j] = W[j], W[i]
        for r in range(n):
            V[r][i], V[r][j] = V[r][j], V[r][i]

    def neg_row(i):
        W[i] = [-x for x in W[i]]
        for r in range(n):
            V[r][i] = -V[r][i]

    def add_mul_row(dst, src, q):
        for k in range(d):
            W[dst][k] += q * W[src][k]
        for r in range(n):
            V[r][src] -= q * V[r][dst]

    r = 0
    for c in range(d):
        while True:
            nz = [i for i in range(r, n) if W[i][c] != 0]
            assert nz, "Rank mismatch in saturation"
            p = min(nz, key=lambda i: abs(W[i][c]))
            if p != r:
                swap_rows(r, p)
            if W[r][c] < 0:
                neg_row(r)
            piv = W[r][c]
            for i in range(r + 1, n):
                if W[i][c] != 0:
                    q = W[i][c] // piv
                    if q != 0:
                        add_mul_row(i, r, -q)
            if all(W[i][c] == 0 for i in range(r + 1, n)):
                r += 1
                break
    assert r == d
    assert mat_mul(V, W) == W_orig
    assert abs(mat_det_frac(V)) == 1
    zbasis = [tuple(V[row][col] for row in range(n)) for col in range(d)]
    for b in zbasis:
        assert all(x == 0 for x in mat_vec(A, b))
    return zbasis


def lll_reduce_zbasis(basis, edges):
    d = len(basis)
    n = len(basis[0])
    if d <= 1:
        return list(basis)
    B = [list(v) for v in basis]

    def gram_schmidt():
        Bstar = []
        mu = [[F(0)] * d for _ in range(d)]
        Bnorm = [F(0)] * d
        for i in range(d):
            v = [F(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = fast_form(edges, B[i], Bstar[j]) / Bnorm[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(n)]
            Bstar.append(v)
            Bnorm[i] = fast_form(edges, v, v)
            assert Bnorm[i] > 0
        return mu, Bnorm

    def nearest_int(fr):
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
                B[k] = [B[k][idx] - q * B[j][idx] for idx in range(n)]
                mu, Bnorm = gram_schmidt()
        if Bnorm[k] >= (F(3, 4) - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    out = []
    for v in B:
        nz = next((x for x in v if x != 0), 0)
        if nz < 0:
            v = [-x for x in v]
        out.append(tuple(v))
    return out


def express_in_basis_int(basis, vec):
    d = len(basis)
    n = len(vec)
    M = [[F(basis[j][i]) for j in range(d)] + [F(vec[i])] for i in range(n)]
    r = 0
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
        r += 1
    for row in range(r, n):
        assert M[row][d] == 0
    out = []
    for i in range(d):
        assert M[i][d].denominator == 1
        out.append(int(M[i][d]))
    return out


def shortest_vectors_exact(G):
    """Exact Cholesky/Gram-Schmidt branch-and-bound for all shortest nonzero vectors in Z^d."""
    d = len(G)
    # Rational Gram-Schmidt on standard basis e_0..e_{d-1} wrt G
    Bstar = []
    mu = [[F(0)] * d for _ in range(d)]
    Bnorm = [F(0)] * d
    for i in range(d):
        v = [F(1 if k == i else 0) for k in range(d)]
        for j in range(i):
            dot_ij = sum(F(G[i][a]) * Bstar[j][a] for a in range(d))
            mu[i][j] = dot_ij / Bnorm[j]
            v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(d)]
        Bstar.append(v)
        Bnorm[i] = sum(v[a] * G[a][b] * v[b] for a in range(d) for b in range(d))
        assert Bnorm[i] > 0

    best_sq = min(G[i][i] for i in range(d))
    vecs = []
    c = [0] * d

    def rec(j, partial_sq):
        nonlocal best_sq, vecs
        rem = F(best_sq) - partial_sq
        if rem < 0:
            return
        shift = sum(c[i] * mu[i][j] for i in range(j + 1, d))
        R = rem / Bnorm[j]
        p, q = R.numerator, R.denominator
        bound = F(math.isqrt(p * q) + 1, q)
        c_lo = math.ceil(-shift - bound)
        c_hi = math.floor(-shift + bound)
        for val in range(c_lo, c_hi + 1):
            c[j] = val
            new_partial = partial_sq + Bnorm[j] * (val + shift) ** 2
            if new_partial <= best_sq:
                if j == 0:
                    if any(c):
                        assert new_partial.denominator == 1
                        sq = new_partial.numerator
                        if sq < best_sq:
                            best_sq = sq
                            vecs = [tuple(c)]
                        elif sq == best_sq:
                            vecs.append(tuple(c))
                else:
                    rec(j - 1, new_partial)

    rec(d - 1, F(0))
    return best_sq, vecs


# ---------------------------------------------------------------------------
# Coordinate, SM, and ADE component helpers
# ---------------------------------------------------------------------------

def web_coords(v):
    n = len(v)
    if n == 9:
        w = stack.w_of(v)
        f = stack.frame_of(v)
        return w, None, f, ()
    x = tuple(v[i] - v[8] * stack.DELTA[i] for i in range(8))
    L = v[9]
    f_web = v[8] - v[9] + (v[10] if n >= 11 else 0)
    tail = tuple(v[10:])
    return x, L, f_web, tail


def sm_charges(x):
    c1, c3 = charges.colour(x)
    return {
        "Q": str(charges.electric(x)),
        "Y": str(charges.hyper_A(x)),
        "T3": str(charges.weak(x)),
        "colour": [int(c1), int(c3)],
        "x_sq": int(e8.pair(x, x)),
    }


def connected_components_without(C, drop_1based):
    n = len(C)
    keep = set(range(1, n + 1)) - set(drop_1based)
    seen = set()
    comps = []
    for u in sorted(keep):
        if u in seen:
            continue
        comp = []
        todo = [u]
        seen.add(u)
        while todo:
            x = todo.pop()
            comp.append(x)
            for v in sorted(keep):
                if v not in seen and C[x - 1][v - 1] != 0:
                    seen.add(v)
                    todo.append(v)
        comp.sort()
        m = len(comp)
        idx = [a - 1 for a in comp]
        subC = [[C[a][b] for b in idx] for a in idx]
        degs = [sum(1 for j in range(m) if j != i and subC[i][j] != 0) for i in range(m)]
        d = int(mat_det_frac(subC))
        if max(degs) <= 2:
            tname, h = f"A_{m}", m + 1
        elif d == 4:
            tname, h = f"D_{m}", 2 * (m - 1)
        elif d == 3 and m == 6:
            tname, h = "E_6", 12
        elif d == 2 and m == 7:
            tname, h = "E_7", 18
        elif d == 1 and m == 8:
            tname, h = "E_8", 30
        else:
            raise AssertionError((comp, d, degs))
        comps.append({"type": tname, "size": m, "det": d, "h": h, "nodes": comp})
    return comps


# ---------------------------------------------------------------------------
# Matter and mirror copy setup (tower/standard_model.py)
# ---------------------------------------------------------------------------

SM = standard_model.build()
COPY_OF = SM["COPY"]
MEMBER_OF = SM["member"]

matter_copies = {
    ci: [r for r in RO if COPY_OF.get(r) == LAB[ci - 1]]
    for ci in (1, 2, 3, 4)
}
mirror_copies = {
    ci: [r for r in RO if COPY_OF.get(r) == tuple(-x for x in LAB[ci - 1])]
    for ci in (1, 2, 3, 4)
}
for ci in (1, 2, 3, 4):
    assert len(matter_copies[ci]) == 16
    assert len(mirror_copies[ci]) == 16


# ---------------------------------------------------------------------------
# Main pocket analyzer
# ---------------------------------------------------------------------------

def analyze_pocket(label, N, k_phi, phis):
    tp0 = time.time()
    C = cartan_N(N)
    edges = edges_of_C(C)
    f_nodes, g_nodes, F_mat, G_mat, T_mat = bipartite_mats(C)

    phi = phis[k_phi]
    A_poly = mat_eval_poly(phi, T_mat)

    zbasis_raw = integer_nullspace_saturated(A_poly)
    d = len(zbasis_raw)
    B = lll_reduce_zbasis(zbasis_raw, edges)
    assert len(B) == d

    # Verify Gram matrix, signature, det
    Gram = [[fast_form(edges, B[i], B[j]) for j in range(d)] for i in range(d)]
    assert Gram == [[slow_form(C, B[i], B[j]) for j in range(d)] for i in range(d)]
    sig = symmetric_inertia(Gram)
    assert sig == (d, 0, 0), f"{label} signature not positive definite: {sig}"
    det_G = mat_det_frac(Gram)
    assert det_G.denominator == 1
    det_int = det_G.numerator
    sqrt_det = math.isqrt(det_int)
    is_sq = (sqrt_det * sqrt_det == det_int)

    # Zero nodes and surviving ADE components
    zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in B)]
    comps = connected_components_without(C, zero_nodes)
    # Verify orthogonality to zero nodes
    for j in zero_nodes:
        ej = tuple(1 if i == j - 1 else 0 for i in range(N))
        assert all(fast_form(edges, b, ej) == 0 for b in B)

    # Subspace actions of F_N, G_N, T_N on B (columns = images of b_j)
    F_cols = [express_in_basis_int(B, mat_vec(F_mat, b)) for b in B]
    G_cols = [express_in_basis_int(B, mat_vec(G_mat, b)) for b in B]
    T_cols = [express_in_basis_int(B, mat_vec(T_mat, b)) for b in B]
    F_sub = [[F_cols[j][i] for j in range(d)] for i in range(d)]
    G_sub = [[G_cols[j][i] for j in range(d)] for i in range(d)]
    T_sub = [[T_cols[j][i] for j in range(d)] for i in range(d)]
    assert mat_mul(G_sub, F_sub) == T_sub
    assert mat_mul(F_sub, F_sub) == eye(d)
    assert mat_mul(G_sub, G_sub) == eye(d)

    # Check T_sub period and half-period
    I_d = eye(d)
    neg_I_d = [[-1 if i == j else 0 for j in range(d)] for i in range(d)]
    T_pow = I_d
    half_period_sign = None
    period = None
    for p in range(1, k_phi + 1):
        T_pow = mat_mul(T_pow, T_sub)
        if k_phi % 2 == 0 and p == k_phi // 2:
            if T_pow == neg_I_d:
                half_period_sign = "-I"
            elif T_pow == I_d:
                half_period_sign = "+I"
            else:
                half_period_sign = "other"
        if T_pow == I_d and period is None:
            period = p
    assert period == k_phi

    # Check T_sub + T_sub^{-1}
    T_inv_sub = mat_mul(F_sub, G_sub)
    assert mat_mul(T_sub, T_inv_sub) == I_d
    S_sum = [[T_sub[i][j] + T_inv_sub[i][j] for j in range(d)] for i in range(d)]
    S_sq = mat_mul(S_sum, S_sum)
    s_sq_scalar = S_sq[0][0] if S_sq == [[S_sq[0][0] if i == j else 0 for j in range(d)] for i in range(d)] else None

    # Shortest vectors and T_N orbits
    min_sq, min_vecs_coords = shortest_vectors_exact(Gram)
    min_vecs_set = set(min_vecs_coords)
    # Verify T_sub preserves Gram
    for c in min_vecs_coords:
        tc = mat_vec(T_sub, c)
        assert tc in min_vecs_set

    # Orbits of shortest vectors under T_sub
    unvisited = set(min_vecs_coords)
    min_orbits = []
    while unvisited:
        start = min(unvisited)
        orb = []
        cur = start
        while cur not in orb:
            orb.append(cur)
            unvisited.remove(cur)
            cur = mat_vec(T_sub, cur)
        assert cur == start
        min_orbits.append(orb)

    # Basis vector details
    basis_info = []
    for idx_b, b in enumerate(B):
        x, L, f_val, tail = web_coords(b)
        row = {
            "idx": idx_b,
            "sq": fast_form(edges, b),
            "vec": list(b),
            "L": L,
            "f": f_val,
            "x": list(x),
            "sm": sm_charges(x),
        }
        basis_info.append(row)

    # Shortest vector orbit details
    min_orbit_info = []
    for orb in min_orbits:
        pts = []
        for c in orb:
            v = tuple(sum(c[i] * B[i][k] for i in range(d)) for k in range(N))
            x, L, f_val, _ = web_coords(v)
            pts.append({
                "coords": list(c),
                "L": L,
                "f": f_val,
                "x_sq": int(e8.pair(x, x)),
                "Q": str(charges.electric(x)),
                "Y": str(charges.hyper_A(x)),
                "T3": str(charges.weak(x)),
                "colour": [int(z) for z in charges.colour(x)],
            })
        min_orbit_info.append({"len": len(orb), "points": pts})

    # Exact inverse of Gram for projections
    Gram_inv = inv_mat_frac(Gram)

    def pair_vec(r):
        vN = r + (0,) * (N - 8)
        return tuple(fast_form(edges, b, vN) for b in B)

    def proj_sq_of_p(p):
        return sum(F(p[i]) * Gram_inv[i][j] * F(p[j]) for i in range(d) for j in range(d))

    # Sanity check: dual action on p(v) for M in {F, G, T, T^-1}
    # For any C_N-isometry M, (p(M v))_k = form(b_k, M v) = form(M^{-1} b_k, v) = ((M_sub^{-1})^T p(v))_k
    def transpose(M):
        return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]

    F_dual = transpose(F_sub)
    G_dual = transpose(G_sub)
    T_dual = transpose(T_inv_sub)
    Tinv_dual = transpose(T_sub)

    for r in matter_copies[1][:4]:
        vN = r + (0,) * (N - 8)
        p0 = pair_vec(r)
        assert tuple(fast_form(edges, b, mat_vec(F_mat, vN)) for b in B) == mat_vec(F_dual, p0)
        assert tuple(fast_form(edges, b, mat_vec(G_mat, vN)) for b in B) == mat_vec(G_dual, p0)
        assert tuple(fast_form(edges, b, mat_vec(T_mat, vN)) for b in B) == mat_vec(T_dual, p0)

    # All 240 roots
    all240_proj = Counter()
    all240_zero = 0
    for r in RO:
        sq = proj_sq_of_p(pair_vec(r))
        all240_proj[sq] += 1
        if sq == 0:
            all240_zero += 1

    # Four matter copies and four mirror copies
    copy_data = {}
    mirror_data = {}
    s_multisets = {}
    for ci in (1, 2, 3, 4):
        p_vecs = []
        sq_cnt = Counter()
        abs_tup_cnt = Counter()
        bk_dists = [Counter() for _ in range(d)]
        zeros = []
        species_sq = defaultdict(Counter)
        sq_sum = F(0)
        for r in matter_copies[ci]:
            p = pair_vec(r)
            p_vecs.append(p)
            sq = proj_sq_of_p(p)
            sq_sum += sq
            sq_cnt[sq] += 1
            abs_tup_cnt[tuple(sorted(abs(x) for x in p))] += 1
            for k_b in range(d):
                bk_dists[k_b][p[k_b]] += 1
            sp = MEMBER_OF(r)
            species_sq[sp][str(sq)] += 1
            if sq == 0:
                zeros.append({
                    "idx": IDX[r],
                    "species": sp,
                    "sm": sm_charges(r),
                })
        s_multisets[ci] = Counter(p_vecs)
        copy_data[ci] = {
            "triple": list(LAB[ci - 1]),
            "distinct_p_count": len(s_multisets[ci]),
            "proj_sq_dist": {str(k): v for k, v in sorted(sq_cnt.items())},
            "mean_proj_sq": str(sq_sum / 16),
            "min_proj_sq": str(min(sq_cnt)),
            "max_proj_sq": str(max(sq_cnt)),
            "zero_count": len(zeros),
            "zeros": zeros,
            "abs_tuple_dist": {str(k): v for k, v in sorted(abs_tup_cnt.items())},
            "bk_dists": [dict(sorted(dd.items())) for dd in bk_dists],
            "species_proj_sq": {sp: dict(sorted(species_sq[sp].items())) for sp in MEMBERS},
        }

        msq_cnt = Counter()
        mzeros = []
        for r in mirror_copies[ci]:
            p = pair_vec(r)
            sq = proj_sq_of_p(p)
            msq_cnt[sq] += 1
            if sq == 0:
                mzeros.append({"idx": IDX[r], "neg_species": MEMBER_OF(e8.neg(r)), "sm": sm_charges(r)})
        mirror_data[ci] = {
            "proj_sq_dist": {str(k): v for k, v in sorted(msq_cnt.items())},
            "zero_count": len(mzeros),
            "zeros": mzeros,
        }
        assert mirror_data[ci]["proj_sq_dist"] == copy_data[ci]["proj_sq_dist"]

    # Check F_N, G_N, T_N action on s_1..s_4 and -s_1..-s_4 (as exact multisets)
    neg_mset = lambda ms: Counter({tuple(-x for x in p): c for p, c in ms.items()})
    named_msets = {
        "s1": s_multisets[1], "s2": s_multisets[2], "s3": s_multisets[3], "s4": s_multisets[4],
        "-s1": neg_mset(s_multisets[1]), "-s2": neg_mset(s_multisets[2]),
        "-s3": neg_mset(s_multisets[3]), "-s4": neg_mset(s_multisets[4]),
    }

    def match_names(ms):
        return [nm for nm, ref in named_msets.items() if ms == ref]

    def apply_mat_mset(M, ms):
        out = Counter()
        for p, c in ms.items():
            out[mat_vec(M, p)] += c
        return out

    def key_mset(ms):
        return frozenset(ms.items())

    fg_actions = {}
    for ci in (1, 2, 3, 4):
        ms = s_multisets[ci]
        fg_actions[f"s{ci}"] = {
            "F": match_names(apply_mat_mset(F_dual, ms)),
            "G": match_names(apply_mat_mset(G_dual, ms)),
            "T": match_names(apply_mat_mset(T_dual, ms)),
            "T_inv": match_names(apply_mat_mset(Tinv_dual, ms)),
        }

    # Full <F, G> orbits on each s_i
    fg_orbits = {}
    for ci in (1, 2, 3, 4):
        orb_hits = []
        seen_keys = set()
        todo = [s_multisets[ci]]
        seen_keys.add(key_mset(s_multisets[ci]))
        while todo:
            cur = todo.pop()
            nms = match_names(cur)
            orb_hits.append(nms if nms else ["external"])
            for M in (F_dual, G_dual):
                nxt = apply_mat_mset(M, cur)
                k_nxt = key_mset(nxt)
                if k_nxt not in seen_keys:
                    seen_keys.add(k_nxt)
                    todo.append(nxt)
        t_cycle = []
        cur_t = s_multisets[ci]
        for step in range(k_phi):
            nms = match_names(cur_t)
            t_cycle.append(nms if nms else ["-"])
            cur_t = apply_mat_mset(T_dual, cur_t)
        assert cur_t == s_multisets[ci]
        fg_orbits[f"s{ci}"] = {
            "fg_orbit_size": len(seen_keys),
            "fg_named_hits": sorted({nm for h in orb_hits for nm in h if nm != "external"}),
            "fg_external_count": sum(1 for h in orb_hits if h == ["external"]),
            "t_cycle": t_cycle,
        }

    # Classify copy split by proj_sq_dist and by fg_orbit
    sig_groups = defaultdict(list)
    for ci in (1, 2, 3, 4):
        sig_groups[tuple(sorted(copy_data[ci]["proj_sq_dist"].items()))].append(ci)
    split_sizes = sorted((len(v) for v in sig_groups.values()), reverse=True)
    split_str = " + ".join(str(x) for x in split_sizes)
    split_groups = [v for v in sorted(sig_groups.values())]

    elapsed = round(time.time() - tp0, 4)
    return {
        "label": label,
        "N": N,
        "k_phi": k_phi,
        "dim": d,
        "signature": list(sig),
        "det_Gram": det_int,
        "det_is_square": is_sq,
        "sqrt_det": sqrt_det if is_sq else None,
        "min_sq": min_sq,
        "num_shortest": len(min_vecs_coords),
        "half_period_sign": half_period_sign,
        "period": period,
        "S_sq_scalar": s_sq_scalar,
        "zero_nodes": zero_nodes,
        "components": comps,
        "Gram": Gram,
        "F_sub": F_sub,
        "G_sub": G_sub,
        "T_sub": T_sub,
        "basis": basis_info,
        "shortest_orbits": min_orbit_info,
        "all240_proj_sq": {str(k): v for k, v in sorted(all240_proj.items())},
        "all240_zero_count": all240_zero,
        "copies": copy_data,
        "fg_actions": fg_actions,
        "fg_orbits": fg_orbits,
        "copy_split": split_str,
        "copy_groups": split_groups,
        "elapsed_sec": elapsed,
    }


def main():
    phis = cyclotomic_polys(30)
    specs = [
        ("E9_Phi5", 9, 5),
        ("E13_Phi8", 13, 8),
        ("E18_Phi12", 18, 12),
        ("E25_Phi18", 25, 18),
        ("E38_Phi30", 38, 30),
        ("E21_Phi8", 21, 8),
        ("E30_Phi12", 30, 12),
    ]
    out = {}
    for label, N, k_phi in specs:
        res = analyze_pocket(label, N, k_phi, phis)
        out[label] = res
        print(
            f"[{label}] N={N} dim={res['dim']} det={res['det_Gram']} "
            f"(sqrt={res['sqrt_det']}) min_sq={res['min_sq']} (#={res['num_shortest']}) "
            f"zero={res['zero_nodes']} split={res['copy_split']} groups={res['copy_groups']} "
            f"({res['elapsed_sec']}s)"
        )

    # Cross-check E13_Phi8 against run1511 / run1513 exact values
    e13 = out["E13_Phi8"]
    assert e13["det_Gram"] == 196 and e13["min_sq"] == 4 and e13["num_shortest"] == 8
    assert e13["copy_groups"] == [[1, 2, 3], [4]]
    assert [e13["copies"][ci]["zero_count"] for ci in (1, 2, 3, 4)] == [1, 1, 1, 0]

    # Cross-check E18_Phi12 against run1511 exact values
    e18 = out["E18_Phi12"]
    assert e18["det_Gram"] == 676 and e18["min_sq"] == 6 and e18["num_shortest"] == 12
    assert e18["S_sq_scalar"] == 3

    # Verify exact s_i identities and node-reflection mechanisms
    def factorize(n):
        facs = {}
        d = 2
        while d * d <= n:
            while n % d == 0:
                facs[d] = facs.get(d, 0) + 1
                n //= d
            d += 1
        if n > 1:
            facs[n] = facs.get(n, 0) + 1
        return facs

    # Node-7 swaps Copy 1 <-> Copy 2; Node-8 swaps Copy 2 <-> Copy 3
    assert {e8.mirror_node(6, r) for r in matter_copies[1]} == set(matter_copies[2])
    assert {e8.mirror_node(7, r) for r in matter_copies[2]} == set(matter_copies[3])
    # In E38_Phi30, check what F_8 = s_2 s_3 s_5 s_7 does to C1..C4
    def apply_F8(r):
        v = r
        for idx0 in (1, 2, 4, 6):
            v = e8.mirror_node(idx0, v)
        return v
    f8_on_copies = {}
    for ci in (1, 2, 3, 4):
        imgs = [apply_F8(r) for r in matter_copies[ci]]
        f8_on_copies[ci] = {
            "in_copy": dict(Counter(standard_model.LAB.index(COPY_OF[u]) + 1 if COPY_OF.get(u) in standard_model.LAB else str(COPY_OF.get(u)) for u in imgs)),
            "same_set_as": [cj for cj in (1, 2, 3, 4) if set(imgs) == set(matter_copies[cj])],
        }

    total_sec = round(time.time() - t0, 4)
    results = {
        "runtime_sec": total_sec,
        "f8_on_copies": f8_on_copies,
        "pockets": out,
    }
    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)

    print("\n--- F8 ON COPIES (nodes 2,3,5,7) ---")
    print(f8_on_copies)

    # Extra diagnostics: all-240 zero roots for E18, E25, E38; rank/det of b[:8] for E38; E18 collision
    print("\n--- EXTRA DIAGNOSTICS ---")
    for lbl in ("E9_Phi5", "E13_Phi8", "E18_Phi12", "E25_Phi18", "E38_Phi30"):
        res = out[lbl]
        N = res["N"]
        B = [tuple(b["vec"]) for b in res["basis"]]
        C = cartan_N(N)
        edges = edges_of_C(C)
        zero_roots = []
        for r in RO:
            vN = r + (0,) * (N - 8)
            p = tuple(fast_form(edges, bk, vN) for bk in B)
            if all(x == 0 for x in p):
                zero_roots.append((IDX[r], r, SM["rows"][IDX[r]]["g"], SM["rows"][IDX[r]]["cp"]))
        print(f"  {lbl} all-240 zeros ({len(zero_roots)}): {zero_roots}")
        if lbl == "E38_Phi30":
            sub8 = [list(bk[:8]) for bk in B]
            d8 = mat_det_frac(sub8)
            print(f"  E38_Phi30 det(b0..b7 restricted to E8 nodes 1..8) = {d8}")
        if lbl == "E18_Phi12":
            for ci in (1, 2, 3, 4):
                by_p = defaultdict(list)
                for r in matter_copies[ci]:
                    vN = r + (0,) * (N - 8)
                    p = tuple(fast_form(edges, bk, vN) for bk in B)
                    by_p[p].append((IDX[r], MEMBER_OF(r), charges.colour(r)))
                cols = [v for v in by_p.values() if len(v) > 1]
                print(f"  E18_Phi12 Copy {ci} p-collisions: {cols}")

    print("\n--- DETAILED SUMMARY PER POCKET ---")
    for label, _, _ in specs:
        res = out[label]
        print(f"\n=== {label} (N={res['N']}, Phi_{res['k_phi']}) ===")
        print("  Components:", [(c["type"], c["det"], c["h"]) for c in res["components"]])
        print("  Gram:", res["Gram"])
        print("  det:", res["det_Gram"], "factors:", factorize(res["det_Gram"]), "is_sq:", res["det_is_square"], "sqrt:", res["sqrt_det"])
        print("  min_sq:", res["min_sq"], "num_shortest:", res["num_shortest"], "orbit_lens:", [o["len"] for o in res["shortest_orbits"]])
        print("  half_period:", res["half_period_sign"], "S_sq_scalar:", res["S_sq_scalar"])
        print("  all240_zero_count:", res["all240_zero_count"], "all240_proj_sq_count:", len(res["all240_proj_sq"]))
        if label in ("E18_Phi12", "E25_Phi18", "E38_Phi30", "E9_Phi5"):
            print("  F_sub:", res["F_sub"])
            print("  G_sub:", res["G_sub"])
            print("  T_sub:", res["T_sub"])
        for b in res["basis"]:
            print(f"  b{b['idx']}: vec={b['vec']}")
            print(f"       L={b['L']} f={b['f']} x={b['x']} x_sq={b['sm']['x_sq']} Q={b['sm']['Q']} Y={b['sm']['Y']} T3={b['sm']['T3']} col={b['sm']['colour']}")
        if label in ("E18_Phi12", "E25_Phi18", "E38_Phi30"):
            for oi, orb in enumerate(res["shortest_orbits"]):
                lf_cnt = Counter((p["L"], p["f"], p["x_sq"]) for p in orb["points"])
                print(f"  shortest_orb[{oi}] len={orb['len']} (L,f,x_sq) counts: {dict(sorted(lf_cnt.items()))}")
        for ci in (1, 2, 3, 4):
            cp = res["copies"][ci]
            zstr = [(z["species"], z["idx"], z["sm"]["Q"], z["sm"]["Y"], z["sm"]["T3"]) for z in cp["zeros"]]
            print(f"  Copy {ci} {cp['triple']} (distinct_p={cp['distinct_p_count']}): mean={cp['mean_proj_sq']} range=[{cp['min_proj_sq']}, {cp['max_proj_sq']}] zeros={zstr}")
            print(f"    proj_sq_dist={cp['proj_sq_dist']}")
            if label in ("E18_Phi12", "E25_Phi18", "E38_Phi30"):
                print(f"    species_proj_sq={cp['species_proj_sq']}")
        print("  fg_actions:", res["fg_actions"])
        print("  fg_orbits:", res["fg_orbits"])

    print(f"\nTotal runtime: {total_sec}s")


if __name__ == "__main__":
    main()
