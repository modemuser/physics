"""Run 1511: Wave 4 exploration on the clean crystal ONLY.

Part A:
  1. Exact integer solution of E18_Phi12 (Z-basis of ker(Phi_12(T_18)), Gram matrix,
     det, signature, min nonzero square, (L, f_web), zero node {7} -> E6 + A11,
     actions of T18, F18, G18, Standard Model readings on x, comparison with E13_Phi8).
  2. Complete 1-node deletion Coxeter match table across N = 8..40, plus exact
     cyclotomic factorisation of charpoly(T_N) across N = 8..40 (verified directly
     against T_N for N = 8..26 and the universal formula for N = 8..40).

Part B:
  1. E10 L = 2 excess sequence d(m) = mult_L2(m) - mult_L1(m) for m = -1..9 (q^0..q^10),
     compared against phi(q)^8, Eisenstein/Lambert series, and exact q-series identities.
  2. Exact E10 Level-3 (L = 3) Peterson recursion across all 5 orbits of E8 / 3 E8
     up to f = 3 (covering m = -1..9), with s_10 self-checks and orbit-splitting tests.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions.
Floats are used ONLY where explicitly labelled for approximate eigenvalue/norm display.
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model

t_start = time.time()


# ---------------------------------------------------------------------------
# Linear algebra, polynomials, and lattice helpers (exact int / Fraction)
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


def form(C, u, v=None):
    v = u if v is None else v
    n = len(u)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][m] * B[m][j] for m in range(k)) for j in range(c)] for i in range(r)]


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
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def bipartite_mats(C):
    """Return F_N, G_N, T_N = G_N * F_N for C_N."""
    n = len(C)
    # Two-colouring matching step-e12-and-e13.md and node-six-and-two-ninths.md:
    # F_N = {2, 3, 5, 7, 9, 11, ...}, G_N = {1, 4, 6, 8, 10, 12, ...}
    f_nodes = [i for i in range(1, n + 1) if i in {2, 3} or (i >= 5 and i % 2 == 1)]
    g_nodes = [i for i in range(1, n + 1) if i not in f_nodes]
    for grp in (f_nodes, g_nodes):
        for a in grp:
            for b in grp:
                if a != b:
                    assert C[a - 1][b - 1] == 0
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


def charpoly_int(M):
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
            Z = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
            assert all(Z[i][j] == 0 for i in range(n) for j in range(n))
    return coeffs


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_divmod_int(num, den):
    """Exact polynomial division over Z (assumes den is monic)."""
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
    """Compute exact Phi_k(t) (descending order) for k = 1..kmax."""
    phis = {}
    for k in range(1, kmax + 1):
        p = [1] + [0] * (k - 1) + [-1]  # t^k - 1
        for d in range(1, k):
            if k % d == 0:
                p, rem = poly_divmod_int(p, phis[d])
                assert all(x == 0 for x in rem)
        phis[k] = p
    return phis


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


def integer_nullspace_zbasis(A):
    n = len(A[0])
    m = len(A)
    H = [list(col) for col in zip(*A)]
    U = eye(n)

    def swap_rows(i, j):
        H[i], H[j] = H[j], H[i]
        U[i], U[j] = U[j], U[i]

    def neg_row(i):
        H[i] = [-x for x in H[i]]
        U[i] = [-x for x in U[i]]

    def add_mul_row(dst, src, q):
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
            for i in range(r + 1, n):
                if H[i][c] != 0:
                    q = H[i][c] // piv
                    if q != 0:
                        add_mul_row(i, r, -q)
            if all(H[i][c] == 0 for i in range(r + 1, n)):
                r += 1
                break
    assert abs(mat_det_frac(U)) == 1
    zbasis = [tuple(U[i]) for i in range(r, n)]
    for b in zbasis:
        assert all(x == 0 for x in mat_vec(A, b))
    return zbasis


def lll_reduce_zbasis(basis, C):
    d = len(basis)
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
                mu[i][j] = sum(F(B[i][a]) * C[a][b] * Bstar[j][b] for a in range(len(C)) for b in range(len(C))) / Bnorm[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
            Bstar.append(v)
            Bnorm[i] = sum(v[a] * C[a][b] * v[b] for a in range(len(C)) for b in range(len(C)))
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
                B[k] = [B[k][idx] - q * B[j][idx] for idx in range(len(B[k]))]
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


def express_in_basis(basis, vec):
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
    return [M[i][d] for i in range(d)]


def web_coords(v):
    """Return (x, L, f_web, tail) for a vector v of length N >= 10."""
    n = len(v)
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


def min_lattice_vectors(G, B):
    """Rigorous enumeration of shortest nonzero vectors in a positive-definite 4D lattice."""
    d = len(G)
    assert d == 4
    # Find Cholesky / rational LDL^T bounds
    # v^T G v = sum_i D_i * (c_i + sum_{j>i} L_{ji} c_j)^2
    A = [[F(G[i][j]) for j in range(d)] for i in range(d)]
    # Instead of Cholesky in reverse, invert G to bound |c_i| <= sqrt(M * (G^-1)_{ii})!
    # Exact inverse of G:
    M = [row + [F(1 if i == j else 0) for j in range(d)] for i, row in enumerate(A)]
    for c in range(d):
        p = next(r for r in range(c, d) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(d):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [M[r][k] - fac * M[c][k] for k in range(2 * d)]
    Ginv = [row[d:] for row in M]
    bound_sq = min(G[i][i] for i in range(d))
    lims = [math.isqrt(int(bound_sq * Ginv[i][i])) + 1 for i in range(d)]
    best = bound_sq
    vecs = []
    for c0 in range(-lims[0], lims[0] + 1):
        for c1 in range(-lims[1], lims[1] + 1):
            for c2 in range(-lims[2], lims[2] + 1):
                for c3 in range(-lims[3], lims[3] + 1):
                    cs = (c0, c1, c2, c3)
                    if cs == (0, 0, 0, 0):
                        continue
                    sq = sum(cs[i] * G[i][j] * cs[j] for i in range(d) for j in range(d))
                    if sq < best:
                        best = sq
                        vecs = [cs]
                    elif sq == best:
                        vecs.append(cs)
    return best, vecs


# ---------------------------------------------------------------------------
# Component identification for C_N \ {j}
# ---------------------------------------------------------------------------

def identify_component(C, nodes_1based):
    """Identify a connected subdiagram of C_N by size, max degree, and det."""
    m = len(nodes_1based)
    idx = [u - 1 for u in nodes_1based]
    subC = [[C[a][b] for b in idx] for a in idx]
    degs = [sum(1 for j in range(m) if j != i and subC[i][j] != 0) for i in range(m)]
    d = mat_det_frac(subC)
    assert d.denominator == 1
    d = int(d)
    max_deg = max(degs) if degs else 0
    if max_deg <= 2:
        # Path graph A_m
        assert d == m + 1
        return {"type": f"A_{m}", "size": m, "finite": True, "det": d, "h": m + 1, "nodes": list(nodes_1based)}
    # Has a branch node (node 4 of E8): check if finite D_m or E_6, E_7, E_8 or infinite
    # In C_N, node 4 has branches of lengths 2 (1-3), 1 (2), and tail (5..end).
    # For finite: D_5 (m=5, det=4, h=8), E_6 (m=6, det=3, h=12), E_7 (m=7, det=2, h=18), E_8 (m=8, det=1, h=30).
    # Wait: what if node 3 is deleted? No, then node 1 is isolated A_1 and node 4 has degree 2 (path)!
    # What if node 1 is deleted? Node 4 still has degree 3: branches 1 (node 3), 1 (node 2), and tail (5..).
    # If m >= 4 and max_deg == 3 with two length-1 legs: that's D_m!
    # Let's distinguish D_m vs E_m directly by computing inertia and det:
    inert = symmetric_inertia(subC)
    if inert == (m, 0, 0):
        # Positive-definite ADE!
        if d == 4:
            return {"type": f"D_{m}", "size": m, "finite": True, "det": 4, "h": 2 * (m - 1), "nodes": list(nodes_1based)}
        if d == 3 and m == 6:
            return {"type": "E_6", "size": 6, "finite": True, "det": 3, "h": 12, "nodes": list(nodes_1based)}
        if d == 2 and m == 7:
            return {"type": "E_7", "size": 7, "finite": True, "det": 2, "h": 18, "nodes": list(nodes_1based)}
        if d == 1 and m == 8:
            return {"type": "E_8", "size": 8, "finite": True, "det": 1, "h": 30, "nodes": list(nodes_1based)}
        raise AssertionError((m, d, degs))
    if d == 0:
        return {"type": f"tilde_E8(m={m})", "size": m, "finite": False, "det": d, "h": None, "nodes": list(nodes_1based)}
    return {"type": f"hyp(m={m},det={d})", "size": m, "finite": False, "det": d, "h": None, "nodes": list(nodes_1based)}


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
        comps.append(identify_component(C, sorted(comp)))
    return comps


def component_coxeter_phis(comp, phis):
    """Exact Phi_k factors of the bipartite Coxeter element of a finite ADE component."""
    if comp["type"].startswith("A_"):
        m = comp["size"]
        # charpoly of Coxeter element of A_m is (t^{m+1} - 1)/(t - 1) = prod_{d | m+1, d > 1} Phi_d
        return [d for d in range(2, m + 2) if (m + 1) % d == 0]
    if comp["type"].startswith("D_"):
        m = comp["size"]
        # Exponents of D_m: 1, 3, ..., 2m-3, and m-1 (mod 2m-2)
        h = 2 * (m - 1)
        exps = [2 * k + 1 for k in range(m - 1)] + [m - 1]
        ords = {h // math.gcd(h, e) for e in exps}
        return sorted(ords)
    if comp["type"] == "E_6":
        return [3, 12]
    if comp["type"] == "E_7":
        return [2, 18]
    if comp["type"] == "E_8":
        return [30]
    raise ValueError(comp)


# ---------------------------------------------------------------------------
# PART A1: Solve E18_Phi12 and compare with E13_Phi8
# ---------------------------------------------------------------------------

def solve_subspace(N, phi_k, poly_desc):
    C = cartan_N(N)
    f_nodes, g_nodes, F_mat, G_mat, T_mat = bipartite_mats(C)
    A = mat_eval_poly(poly_desc, T_mat)
    zb_raw = integer_nullspace_zbasis(A)
    dim = len(zb_raw)
    gram_raw = [[form(C, zb_raw[i], zb_raw[j]) for j in range(dim)] for i in range(dim)]
    sig = symmetric_inertia(gram_raw)
    assert sig == (dim, 0, 0), (N, phi_k, sig)
    zb = lll_reduce_zbasis(zb_raw, C)
    gram = [[form(C, zb[i], zb[j]) for j in range(dim)] for i in range(dim)]
    det_g = mat_det_frac(gram)
    assert det_g.denominator == 1

    # Verify T, F, G preserve Z-span and get exact integer matrices on zb
    T_sub_cols = [express_in_basis(zb, mat_vec(T_mat, b)) for b in zb]
    F_sub_cols = [express_in_basis(zb, mat_vec(F_mat, b)) for b in zb]
    G_sub_cols = [express_in_basis(zb, mat_vec(G_mat, b)) for b in zb]
    for cols in (T_sub_cols, F_sub_cols, G_sub_cols):
        assert all(x.denominator == 1 for col in cols for x in col)
    T_sub = [[int(T_sub_cols[j][i]) for j in range(dim)] for i in range(dim)]
    F_sub = [[int(F_sub_cols[j][i]) for j in range(dim)] for i in range(dim)]
    G_sub = [[int(G_sub_cols[j][i]) for j in range(dim)] for i in range(dim)]
    assert mat_mul(G_sub, F_sub) == T_sub
    assert mat_mul(F_sub, F_sub) == eye(dim)
    assert mat_mul(G_sub, G_sub) == eye(dim)

    zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in zb)]
    orth_to_drop = all(sum(C[j - 1][k] * b[k] for k in range(N)) == 0 for j in zero_nodes for b in zb)
    comps = connected_components_without(C, zero_nodes)

    min_sq, short_cs = min_lattice_vectors(gram, zb)
    short_vecs = [tuple(sum(cs[i] * zb[i][k] for i in range(dim)) for k in range(N)) for cs in short_cs]

    basis_info = []
    for idx_b, b in enumerate(zb):
        x, L, f_web, tail = web_coords(b)
        basis_info.append({
            "name": f"b{idx_b}",
            "vec": list(b),
            "sq": int(form(C, b)),
            "L": int(L),
            "f_web": int(f_web),
            "tail": list(tail),
            "x": list(x),
            "charges": sm_charges(x),
        })

    short_info = []
    for sv in short_vecs:
        x, L, f_web, tail = web_coords(sv)
        short_info.append({
            "vec": list(sv),
            "L": int(L),
            "f_web": int(f_web),
            "x": list(x),
            "charges": sm_charges(x),
        })

    # Check T_sub^6 and T_sub^12 (or general order)
    neg_eye = [[-1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    order = None
    half_minus = False
    for p in range(1, 2 * phi_k + 1):
        Mp = mat_pow(T_sub, p)
        if Mp == neg_eye and not half_minus:
            half_minus = p
        if Mp == eye(dim):
            order = p
            break

    # Trace cycle of T_sub on shortest vectors
    sv_set = set(short_vecs)
    remaining = set(short_vecs)
    cycles = []
    while remaining:
        cur = min(remaining)
        cyc = []
        while cur in remaining:
            remaining.remove(cur)
            cyc.append(cur)
            cur = mat_vec(T_mat, cur)
            assert cur in sv_set
        cycles.append([list(v) for v in cyc])

    return {
        "N": N,
        "phi_k": phi_k,
        "dim": dim,
        "signature": list(sig),
        "gram": gram,
        "det_gram": int(det_g),
        "min_sq": int(min_sq),
        "num_shortest_vecs": len(short_vecs),
        "order_T": order,
        "half_order_minus_I": half_minus,
        "zero_nodes": zero_nodes,
        "orth_to_drop": orth_to_drop,
        "components": comps,
        "basis": basis_info,
        "shortest_vecs": short_info,
        "shortest_T_cycles_lengths": [len(c) for c in cycles],
        "shortest_T_cycles": cycles,
        "T_sub": T_sub,
        "F_sub": F_sub,
        "G_sub": G_sub,
    }


print("=== PART A1: E18_Phi12 and E13_Phi8 ===")
phis = cyclotomic_polys(160)
e18_phi12 = solve_subspace(18, 12, phis[12])
e13_phi8 = solve_subspace(13, 8, phis[8])

# Check also if E18_Phi12 has (T18 + T18^-1)^2 == 3*I_4
T18_sub = e18_phi12["T_sub"]
T18_inv = mat_pow(T18_sub, 11)
assert mat_mul(T18_sub, T18_inv) == eye(4)
S18 = [[T18_sub[i][j] + T18_inv[i][j] for j in range(4)] for i in range(4)]
S18_sq = mat_mul(S18, S18)
assert S18_sq == [[3 if i == j else 0 for j in range(4)] for i in range(4)]
e18_phi12["T_plus_Tinv_sq"] = S18_sq

print("E18_Phi12 dim:", e18_phi12["dim"], "sig:", e18_phi12["signature"],
      "det:", e18_phi12["det_gram"], "min_sq:", e18_phi12["min_sq"],
      "num_short:", e18_phi12["num_shortest_vecs"])
print("E18_Phi12 zero_nodes:", e18_phi12["zero_nodes"],
      "comps:", [(c["type"], c["nodes"]) for c in e18_phi12["components"]])
print("E18_Phi12 order:", e18_phi12["order_T"], "minus_I at:", e18_phi12["half_order_minus_I"],
      "cycle_lens:", e18_phi12["shortest_T_cycles_lengths"])
print("E18_Phi12 Gram:", e18_phi12["gram"])
for b in e18_phi12["basis"]:
    print(" ", b["name"], b["vec"], "sq=", b["sq"], "(L,f)=", (b["L"], b["f_web"]),
          "x=", b["x"], "charges=", b["charges"])
print("E18_Phi12 T_sub:", e18_phi12["T_sub"])
print("E18_Phi12 F_sub:", e18_phi12["F_sub"])
print("E18_Phi12 G_sub:", e18_phi12["G_sub"])


# ---------------------------------------------------------------------------
# PART A2: Complete 1-node deletion table & charpoly(T_N) factors for N = 8..40
# ---------------------------------------------------------------------------

print("\n=== PART A2: N = 8..40 charpoly(T_N) and 1-node deletions ===")

def universal_charpoly(N):
    """Exact polynomial P_N(t) = (t^(N+1) - t^(N-1) - t^(N-2) + t^3 + t^2 - 1) / (t - 1)."""
    # Build numerator t^(N+1) - t^(N-1) - t^(N-2) + t^3 + t^2 - 1
    num = [0] * (N + 2)
    num[0] += 1          # t^(N+1)
    num[2] -= 1          # -t^(N-1)
    num[3] -= 1          # -t^(N-2)
    num[(N + 1) - 3] += 1  # +t^3
    num[(N + 1) - 2] += 1  # +t^2
    num[(N + 1) - 0] -= 1  # -1
    q, rem = poly_divmod_int(num, [1, -1])
    assert all(x == 0 for x in rem)
    assert len(q) == N + 1
    return q


charpoly_verify_8_26 = {}
for N in range(8, 27):
    C = cartan_N(N)
    _, _, _, _, T_mat = bipartite_mats(C)
    cp = charpoly_int(T_mat)
    ucp = universal_charpoly(N)
    assert cp == ucp, (N, cp, ucp)
    charpoly_verify_8_26[N] = True

print("Verified universal charpoly formula directly against T_N matrices for N = 8..26!")

ladder_table = []
all_node_matches = []  # (N, j, comps, match_kind)
for N in range(8, 41):
    C = cartan_N(N)
    P_N = universal_charpoly(N)
    rem = list(P_N)
    phi_factors = []
    for k in range(1, 161):
        pk = phis[k]
        if len(pk) - 1 > len(rem) - 1:
            continue
        while len(rem) >= len(pk):
            q, r = poly_divmod_int(rem, pk)
            if all(x == 0 for x in r):
                phi_factors.append(k)
                rem = q
            else:
                break

    # Check ker(Phi_k(T_N)) for each distinct cyclotomic factor k
    _, _, _, _, T_mat = bipartite_mats(C)
    factor_details = []
    for k in sorted(set(phi_factors)):
        mult = phi_factors.count(k)
        A = mat_eval_poly(phis[k], T_mat)
        zb = integer_nullspace_zbasis(A)
        alg_dim = mult * (len(phis[k]) - 1)
        if not (N == 9 and k == 1):
            assert len(zb) == alg_dim, (N, k, len(zb), alg_dim)
        zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in zb)]
        if N >= 10:
            has_L = any(b[9] != 0 for b in zb)
            has_f = any((b[8] - b[9] + (b[10] if N >= 11 else 0)) != 0 for b in zb)
        elif N == 9:
            has_L = False
            has_f = any((b[8] != 0) for b in zb)
        else:
            has_L = False
            has_f = False
        factor_details.append({
            "k": k,
            "mult": mult,
            "dim": len(zb),
            "zero_nodes": zero_nodes,
            "has_L": has_L,
            "has_f": has_f,
        })

    # Check all 1-node deletions j = 1..N
    one_node_exact_h = []
    one_node_shared_phi = []
    for j in range(1, N + 1):
        comps = connected_components_without(C, [j])
        if all(c["finite"] for c in comps) and len(comps) >= 2:
            hs = [c["h"] for c in comps]
            phi_sets = [set(component_coxeter_phis(c, phis)) for c in comps]
            common_phis = sorted(set.intersection(*phi_sets))
            node10_active = (N >= 10 and j != 10)
            if len(set(hs)) == 1:
                rec = {
                    "N": N,
                    "deleted_node": j,
                    "components": [c["type"] for c in comps],
                    "h": hs[0],
                    "dets": [c["det"] for c in comps],
                    "common_phis": common_phis,
                    "node10_active": node10_active,
                }
                one_node_exact_h.append(rec)
                all_node_matches.append(rec)
            elif common_phis:
                one_node_shared_phi.append({
                    "N": N,
                    "deleted_node": j,
                    "components": [c["type"] for c in comps],
                    "hs": hs,
                    "common_phis": common_phis,
                    "node10_active": node10_active,
                })

    ladder_table.append({
        "N": N,
        "det_C": 9 - N,
        "rem_deg": len(rem) - 1,
        "phi_factors": factor_details,
        "exact_h_1node": one_node_exact_h,
        "shared_phi_1node": one_node_shared_phi,
    })

print("Exact h matches (all finite components) for N = 8..40:")
for rec in all_node_matches:
    print(" ", rec)

print("\nAll N in 8..40 with ANY Phi_k having has_L=True (node 10 active):")
for row in ladder_table:
    nz = [f for f in row["phi_factors"] if f["has_L"]]
    if nz:
        print(f"  N={row['N']:2d}:", nz, " | 1-node shared:",
              [(s["deleted_node"], s["components"], s["common_phis"]) for s in row["exact_h_1node"] + row["shared_phi_1node"]])

print("\nAll N in 8..40 with ANY shared_phi_1node (even if node 10 inactive or not):")
for row in ladder_table:
    if row["shared_phi_1node"]:
        print(f"  N={row['N']:2d}:", row["shared_phi_1node"])


# ---------------------------------------------------------------------------
# PART B: E8 lattice shells H[0..5], E10 L=0..3 Peterson, L=2 excess
# ---------------------------------------------------------------------------

print("\n=== PART B: Building E8 shells H[0..5] ===")
t_b0 = time.time()

CARTAN8 = e8.CARTAN
ROOTS = e8.ROOTS
POS_ROOTS = [r for r in ROOTS if sum(r) > 0]
R_CARTAN = [tuple(sum(CARTAN8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in ROOTS]
ROOT_PAIRS = list(zip(ROOTS, R_CARTAN))
POS_ROOT_PAIRS = [(r, rc) for r, rc in ROOT_PAIRS if sum(r) > 0]

def pair_e8(v, w):
    return sum(v[i] * CARTAN8[i][j] * w[j] for i in range(8) for j in range(8))

def dot_rc(v, rc):
    return (v[0]*rc[0] + v[1]*rc[1] + v[2]*rc[2] + v[3]*rc[3] +
            v[4]*rc[4] + v[5]*rc[5] + v[6]*rc[6] + v[7]*rc[7])

def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2

def build_shells_fast(hmax):
    shells = [{(0,) * 8}]
    if hmax >= 1:
        shells.append(set(ROOTS))
    for h in range(2, hmax + 1):
        nxt = set()
        for x in shells[h - 1]:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            for r, rc in ROOT_PAIRS:
                if (x0*rc[0] + x1*rc[1] + x2*rc[2] + x3*rc[3] +
                    x4*rc[4] + x5*rc[5] + x6*rc[6] + x7*rc[7]) == 0:
                    nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3],
                             x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                x0, x1, x2, x3, x4, x5, x6, x7 = x
                for r, rc in ROOT_PAIRS:
                    if (x0*rc[0] + x1*rc[1] + x2*rc[2] + x3*rc[3] +
                        x4*rc[4] + x5*rc[5] + x6*rc[6] + x7*rc[7]) == 1:
                        nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3],
                                 x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        assert len(nxt) == 240 * stack.sigma3(h), (h, len(nxt), 240 * stack.sigma3(h))
        shells.append(nxt)
    return [sorted(s) for s in shells]

shells = build_shells_fast(5)
print(f"Built H[0..5] ({[len(s) for s in shells]}) in {time.time() - t_b0:.3f}s")

# Precompute (x, x_cartan) for H[0..4] so pair_e8(x, z) is a fast 8-dot product
shells_c = []
for s in shells:
    lst = []
    for x in s:
        xc = tuple(sum(CARTAN8[i][j] * x[j] for j in range(8)) for i in range(8))
        lst.append((x, xc))
    shells_c.append(lst)

# Classify E8 / 2 E8 (3 orbits) and E8 / 3 E8 (5 orbits)
cmap2 = {}
for orb, h in ((0, 0), (1, 1), (2, 2)):
    for x in shells[h]:
        c = tuple(t & 1 for t in x)
        if c not in cmap2:
            cmap2[c] = orb
assert len(cmap2) == 256
assert Counter(cmap2.values()) == {0: 1, 1: 120, 2: 135}

cmap3 = {}
for orb in range(5):
    for x in shells[orb]:
        c = (x[0]%3, x[1]%3, x[2]%3, x[3]%3, x[4]%3, x[5]%3, x[6]%3, x[7]%3)
        if c not in cmap3:
            cmap3[c] = orb
assert len(cmap3) == 6561
counts3 = Counter(cmap3.values())
assert dict(counts3) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}, counts3
print("Verified E8 / 3 E8 coset orbit counts:", dict(counts3))

# Find anti-dominant representatives for all 5 orbits of E8 / 3 E8 (and 3 orbits of E8 / 2 E8)
def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))

reps2 = {}
for orb in range(3):
    cand = [x for x in shells[orb] if is_antidominant(x) and cmap2[tuple(t & 1 for t in x)] == orb]
    assert len(cand) == 1
    reps2[orb] = (cand[0], orb)

reps3 = {}
for orb in range(5):
    cand = [x for x in shells[orb] if is_antidominant(x) and cmap3[tuple(t % 3 for t in x)] == orb]
    assert len(cand) == 1, (orb, cand)
    reps3[orb] = (cand[0], orb)
print("Anti-dominant E8 / 3 E8 reps:", reps3)


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---- L = 0, 1, 2 Peterson up to m1_max = 18, m2_max = 16 ----
m1_max = 18
m2_max = 16

c0_delta = {}
mult0_delta = {}
for k in range(1, m1_max + 4):
    rhs = F(0)
    for d in divisors(k):
        mk = k // d
        rhs += F(-2) * 240 * mk
    c0_delta[k] = rhs / F(-60 * k)
    sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
    mval = c0_delta[k] - sub
    assert mval.denominator == 1 and int(mval) == 8
    mult0_delta[k] = int(mval)

c1 = {-1: F(1)}
mult1 = {-1: 1}
for m in range(0, m1_max + 1):
    v = to_ten((0,) * 8, 1, m)
    assert all(t >= 0 for t in v)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)
    for k in range(1, m + 2):
        rhs += 2 * F(-k) * c0_delta[k] * c1[m - k]
    d = 1
    while d * d <= m + 1:
        r = 0
        while d * d + d * r <= m + 1:
            m_rem = m - d * r - d * d
            count = 120 if r == 0 else 240
            pairing = -2 * d * d - d * r
            rhs += 2 * count * F(pairing, d) * c1[m_rem]
            r += 1
        d += 1
    c1[m] = rhs / denom
    assert c1[m].denominator == 1
    mult1[m] = int(c1[m])

# Check mult1 against p_8(m + 1)
def p8_series(nmax):
    coeffs = [0] * (nmax + 1)
    coeffs[0] = 1
    for k in range(1, nmax + 1):
        for _ in range(8):
            for n in range(k, nmax + 1):
                coeffs[n] += coeffs[n - k]
    return coeffs

p8 = p8_series(m1_max + 1)
for m in range(-1, m1_max + 1):
    assert mult1[m] == p8[m + 1]

# L = 2 up to m2_max = 10
c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
mult2 = {(1, -1): 1, (0, -4): 0}
targets2 = []
for m in range(0, m2_max + 1):
    for orb, (x, h) in reps2.items():
        if (m + h) % 2 == 0:
            f = (m + h) // 2
            targets2.append((f, m, orb, x, h))
targets2.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets2:
    v = to_ten(x, 2, f)
    assert all(t >= 0 for t in v)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)
    k = 1
    while m - 2 * k >= -4:
        mp = m - 2 * k
        if mp >= -1 or (orb == 0 and mp == -4):
            rhs += 2 * F(-2 * k) * c0_delta[k] * c2[(orb, mp)]
        k += 1
    d = 1
    while d * d - 2 * d <= m + 4:
        r = 0
        while True:
            if m - 2 * d * r + 2 * d - d * d < -4:
                break
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            for a, ac in rpairs:
                x2 = (x[0]-d*a[0], x[1]-d*a[1], x[2]-d*a[2], x[3]-d*a[3],
                      x[4]-d*a[4], x[5]-d*a[5], x[6]-d*a[6], x[7]-d*a[7])
                h2 = half_sq(x2)
                mp = 2 * (f - d * r) - h2
                orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                if mp >= -1 or (mp == -4 and orb2 == 0):
                    pairing = d * dot_rc(x2, ac) - 2 * d * r
                    rhs += 2 * F(pairing, d) * c2[(orb2, mp)]
            r += 1
        d += 1

    # (1, 1) terms: h1 + h2 <= f + 2. Since f <= 9 (m=16, h=2 -> f=9), min(h1, h2) <= 5!
    for h1 in range(0, min(5, f + 2) + 1):
        for x1, x1c in shells_c[h1]:
            x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                  x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
            h2 = h - dot_rc(x, x1c) + h1
            if h1 + h2 > f + 2:
                continue
            if h2 <= 5:
                factor = 1
            else:
                factor = 2
            pairing = dot_rc(x2, x1c) - f
            s_c1 = F(0)
            for f1 in range(h1 - 1, f - h2 + 2):
                s_c1 += c1[f1 - h1] * c1[(f - f1) - h2]
            rhs += factor * F(pairing) * s_c1

    c2[(orb, m)] = rhs / denom
    if orb == 0 and m % 4 == 0:
        mval = c2[(orb, m)] - F(1, 2) * mult1[m // 4]
    else:
        mval = c2[(orb, m)]
    assert mval.denominator == 1
    mult2[(orb, m)] = int(mval)

# Verify orbit independence of L=2 up to m = 10
mult_L2_by_m = {-1: 1}
for m in range(0, m2_max + 1):
    vals = [mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2]
    assert len(set(vals)) == 1, (m, vals)
    mult_L2_by_m[m] = vals[0]

print("\nL = 2 multiplicities (m = -1..10):")
for m in range(-1, m2_max + 1):
    print(f"  m={m:2d}: L2={mult_L2_by_m[m]:8d}, L1={mult1[m]:8d}, diff={mult_L2_by_m[m] - mult1[m]}")


# ---- PART B1: Analyze L = 2 excess generating function ----
def series_mul(a, b, deg):
    out = [F(0)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out

def series_pow(a, p, deg):
    res = [F(1)] + [F(0)] * deg
    for _ in range(p):
        res = series_mul(res, a, deg)
    return res

def series_inv(a, deg):
    assert a[0] != 0
    inv0 = F(1) / a[0]
    res = [F(0)] * (deg + 1)
    res[0] = inv0
    for n in range(1, deg + 1):
        s = sum(a[k] * res[n - k] for k in range(1, min(len(a), n + 1)))
        res[n] = -s * inv0
    return res

deg = m2_max + 1  # q^0 .. q^{11} (we have m=-1..10 -> n=0..11)
phi1 = [F(1)] + [F(0)] * deg
for k in range(1, deg + 1):
    fac = [F(0)] * (deg + 1)
    fac[0] = F(1)
    fac[k] = F(-1)
    phi1 = series_mul(phi1, fac, deg)

phi8 = series_pow(phi1, 8, deg)
xi1 = [F(mult1[n - 1]) for n in range(deg + 1)]
xi2 = [F(mult_L2_by_m[n - 1]) for n in range(deg + 1)]
diff_xi = [xi2[n] - xi1[n] for n in range(deg + 1)]

# Verify phi8 * xi1 == 1
prod1 = series_mul(phi8, xi1, deg)
assert prod1 == [F(1)] + [F(0)] * deg

excess_num = series_mul(phi8, diff_xi, deg)
xi2_num = series_mul(phi8, xi2, deg)
xi2_phi16 = series_mul(series_pow(phi1, 16, deg), xi2, deg)
xi2_phi24 = series_mul(series_pow(phi1, 24, deg), xi2, deg)

print("\nphi(q)^8 * (xi_2(q) - xi_1(q)) for q^0..q^11:")
print(" ", [int(x) for x in excess_num])
print("phi(q)^8 * xi_2(q) for q^0..q^11:")
print(" ", [int(x) for x in xi2_num])
print("phi(q)^16 * xi_2(q) for q^0..q^11:")
print(" ", [int(x) for x in xi2_phi16])
print("phi(q)^24 * xi_2(q) for q^0..q^11:")
print(" ", [int(x) for x in xi2_phi24])

# Also check theta / Eisenstein / Lambert building blocks for excess_num!
# Wait: E2(q) = 1 - 24 * sum_{n>=1} sigma_1(n) q^n
# E4(q) = 1 + 240 * sum_{n>=1} sigma_3(n) q^n
# Note that (xi2_num) = 1 + q^4 - q^6 + q^8 + ...!
# Let's check 1 + phi(q^k) products, or theta_3(q), or phi(q)^8 * (xi_2 - xi_1) divided by phi(q^2)^?
phi2 = [F(0)] * (deg + 1)
for n in range(0, deg + 1, 2):
    phi2[n] = phi1[n // 2]
phi4 = [F(0)] * (deg + 1)
for n in range(0, deg + 1, 4):
    phi4[n] = phi1[n // 4]

# Check phi(q)^8 * (xi_2 - xi_1) divided by various eta-quotients or multiplied by phi(q)^k
print("phi(q)^16 * (xi_2 - xi_1):", [int(x) for x in series_mul(series_pow(phi1, 16, deg), diff_xi, deg)])
print("phi(q)^24 * (xi_2 - xi_1):", [int(x) for x in series_mul(series_pow(phi1, 24, deg), diff_xi, deg)])
# Exact KMW / Serre-quotient identity check up to q^{m2_max + 1} (q^{17}):
# xi_2(q) = (1 / (q^2 * phi(q)^8)) * (1 - prod_{k>=1} (1 - q^{4k-2}))
#         = (1 / (q^2 * phi(q)^8)) * (1 - phi(q^2)/phi(q^4))
#         = (1 / (q^2 * phi(q)^8)) * (1 - 1 / prod_{k>=1} (1 + q^{2k}))
deg_ext = deg + 2
phi_ext = [F(1)] + [F(0)] * deg_ext
for k in range(1, deg_ext + 1):
    fac = [F(0)] * (deg_ext + 1)
    fac[0] = F(1)
    fac[k] = F(-1)
    phi_ext = series_mul(phi_ext, fac, deg_ext)
prod_4km2 = [F(1)] + [F(0)] * deg_ext
for k in range(1, deg_ext + 1):
    e = 4 * k - 2
    if e > deg_ext:
        break
    fac = [F(0)] * (deg_ext + 1)
    fac[0] = F(1)
    fac[e] = F(-1)
    prod_4km2 = series_mul(prod_4km2, fac, deg_ext)
# Check 1 - prod(1 - q^{4k-2}) = q^2 * (phi(q)^8 * xi_2(q))
kmw_rhs_shifted = [(-prod_4km2[n + 2]) for n in range(deg + 1)]
assert kmw_rhs_shifted == xi2_num, (kmw_rhs_shifted, xi2_num)
# Check Serre-killed part: p_8(m+3) - mult_L2(m) == [q^{m+3}] (1/(phi(q)^8 * prod(1+q^{2k})))
prod_plus_2k = [F(1)] + [F(0)] * deg_ext
for k in range(1, deg_ext + 1):
    e = 2 * k
    if e > deg_ext:
        break
    fac = [F(0)] * (deg_ext + 1)
    fac[0] = F(1)
    fac[e] = F(1)
    prod_plus_2k = series_mul(prod_plus_2k, fac, deg_ext)
assert series_mul(prod_4km2, prod_plus_2k, deg_ext) == [F(1)] + [F(0)] * deg_ext
xi1_ext = [F(mult1[n - 1]) for n in range(deg_ext + 1)]
serre_killed_series = series_mul(xi1_ext, prod_4km2, deg_ext)
for m in range(-1, m2_max + 1):
    assert int(serre_killed_series[m + 3]) == p8[m + 3] - mult_L2_by_m[m]
print("Verified exact KMW/Serre generating function identity up to q^17 (m = -1..16)!")


# ---- PART B2: Exact Peterson recursion at Level 3 (L = 3) ----
print("\n=== PART B2: L = 3 Peterson recursion (f = 0..3) ===")
t_l3 = time.time()

# Precompute 2*r for f2 = 0 (m2 = -4) in (1, 2)
double_roots_c = [(tuple(2 * t for t in r), tuple(2 * t for t in rc)) for r, rc in ROOT_PAIRS]

c3 = {(1, -1): F(1), (0, -9): F(1, 3)}
mult3 = {(1, -1): 1, (0, -9): 0}

f3_max = 3
targets3 = []
for orb, (x, h) in reps3.items():
    for f in range(0, f3_max + 1):
        m = 3 * f - h
        if m >= -1:
            targets3.append((f, m, orb, x, h))
targets3.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets3:
    if (orb, m) in c3:
        continue
    v = to_ten(x, 3, f)
    assert all(t >= 0 for t in v), (orb, f, m, v)
    denom = F(-2 * m - 2 * sum(v))
    assert denom < 0
    rhs = F(0)

    # (0, 3) + (3, 0) contributions (factor 2)
    # 1. y = 0, k >= 1: x2 = x, f2 = f - k, m2 = m - 3*k
    k = 1
    while m - 3 * k >= -9:
        mp = m - 3 * k
        if mp >= -1 or (orb == 0 and mp == -9):
            rhs += 2 * F(-3 * k) * c0_delta[k] * c3[(orb, mp)]
        k += 1

    # 2. y = d*a, k = d*r: f2 = f - d*r (note f2 = -3 is possible for 3*e_10 at x2=0)
    d = 1
    while d * d - 4 * d <= 3 * f + 9:
        r = 0
        while f - d * r >= -3:
            if 3 * (f - d * r) < -9:
                break
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            f2 = f - d * r
            for a, ac in rpairs:
                x2 = (x[0]-d*a[0], x[1]-d*a[1], x[2]-d*a[2], x[3]-d*a[3],
                      x[4]-d*a[4], x[5]-d*a[5], x[6]-d*a[6], x[7]-d*a[7])
                h2 = h - d * dot_rc(x, ac) + d * d
                mp = 3 * f2 - h2
                if mp >= -1:
                    orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                    pairing = d * dot_rc(x2, ac) - 3 * d * r
                    rhs += 2 * F(pairing, d) * c3[(orb2, mp)]
                elif mp == -9:
                    orb2 = cmap3[(x2[0]%3, x2[1]%3, x2[2]%3, x2[3]%3, x2[4]%3, x2[5]%3, x2[6]%3, x2[7]%3)]
                    if orb2 == 0:
                        pairing = d * dot_rc(x2, ac) - 3 * d * r
                        rhs += 2 * F(pairing, d) * c3[(0, -9)]
            r += 1
        d += 1

    # (1, 2) + (2, 1) contributions (factor 2)
    # v1 = (x1, 1, f1), v2 = (x2, 2, f2), x1 + x2 = x, f1 + f2 = f
    # First: f2 = -2 (only v2 = 2 * e_10 = (0, 2, -2) exists, so f1 = f + 2, x1 = x)
    f1_special = f + 2
    m1_special = f1_special - h
    if m1_special >= -1:
        pairing_special = -f1_special * 2 - (-2) * 1
        rhs += 2 * F(pairing_special) * c1[m1_special] * c2[(0, -4)]

    for f1 in range(-1, f + 1):
        f2 = f - f1
        h1_max = f1 + 1
        if f2 == 0:
            # v2 has h2 <= 1 OR v2 = 2*(r, 1, 0) with h2 = 4 (m2 = -4)
            for h2 in (0, 1):
                for x2, x2c in shells_c[h2]:
                    x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                          x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                    h1 = h - dot_rc(x, x2c) + h2
                    if h1 <= h1_max:
                        m1 = f1 - h1
                        m2 = -h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x1, x2c) - f1 * 2 - f2 * 1
                        rhs += 2 * F(pairing) * c1[m1] * c2[(orb2, m2)]
            for x2, x2c in double_roots_c:
                x1 = (x[0]-x2[0], x[1]-x2[1], x[2]-x2[2], x[3]-x2[3],
                      x[4]-x2[4], x[5]-x2[5], x[6]-x2[6], x[7]-x2[7])
                h1 = h - dot_rc(x, x2c) + 4
                if h1 <= h1_max:
                    m1 = f1 - h1
                    pairing = dot_rc(x1, x2c) - f1 * 2 - f2 * 1
                    rhs += 2 * F(pairing) * c1[m1] * c2[(0, -4)]
        else:
            # f2 >= 1: m2 >= -1 means h2 <= 2*f2 + 1
            h2_max = 2 * f2 + 1
            for h1 in range(0, h1_max + 1):
                m1 = f1 - h1
                c1_val = c1[m1]
                for x1, x1c in shells_c[h1]:
                    x2 = (x[0]-x1[0], x[1]-x1[1], x[2]-x1[2], x[3]-x1[3],
                          x[4]-x1[4], x[5]-x1[5], x[6]-x1[6], x[7]-x1[7])
                    h2 = h - dot_rc(x, x1c) + h1
                    if h2 <= h2_max:
                        m2 = 2 * f2 - h2
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 1
                        rhs += 2 * F(pairing) * c1_val * c2[(orb2, m2)]
                    elif f2 % 2 == 0 and h2 == 2 * f2 + 4:
                        orb2 = cmap2[(x2[0]&1, x2[1]&1, x2[2]&1, x2[3]&1, x2[4]&1, x2[5]&1, x2[6]&1, x2[7]&1)]
                        if orb2 == 0:
                            pairing = dot_rc(x2, x1c) - f1 * 2 - f2 * 1
                            rhs += 2 * F(pairing) * c1_val * c2[(0, -4)]

    c3[(orb, m)] = rhs / denom
    if orb == 0 and m % 9 == 0:
        mval = c3[(orb, m)] - F(1, 3) * mult1[m // 9]
    else:
        mval = c3[(orb, m)]
    assert mval.denominator == 1, (orb, f, m, c3[(orb, m)], mval)
    mult3[(orb, m)] = int(mval)

print(f"Computed L = 3 Peterson (f = 0..{f3_max}) in {time.time() - t_l3:.3f}s")

# Built-in s_10 self-checks!
s10_checks = [
    ((0, 3, 1), 0, 3, mult1[3], "s_10(0,1,3)"),
    ((1, 3, 1), 1, 2, mult1[2], "s_10(r,1,3)"),
    ((2, 3, 1), 2, 1, mult1[1], "s_10(h2,1,3)"),
    ((3, 3, 1), 3, 0, mult1[0], "s_10(h3,1,3)"),
    ((4, 3, 1), 4, -1, mult1[-1], "s_10(h4,1,3)"),
    ((0, 3, 2), 0, 6, mult_L2_by_m[6], "s_10(0,2,3)"),
    ((1, 3, 2), 1, 5, mult_L2_by_m[5], "s_10(r,2,3)"),
    ((2, 3, 2), 2, 4, mult_L2_by_m[4], "s_10(h2,2,3)"),
    ((3, 3, 2), 3, 3, mult_L2_by_m[3], "s_10(h3,2,3)"),
    ((4, 3, 2), 4, 2, mult_L2_by_m[2], "s_10(h4,2,3)"),
]
for label, orb, m, expected, desc in s10_checks:
    got = mult3[(orb, m)]
    assert got == expected, (label, got, expected)
print("All 10 s_10 self-checks PASSED!")

print("\nL = 3 multiplicities table (sorted by m, orb):")
l3_rows = []
for f, m, orb, x, h in sorted(targets3, key=lambda t: (t[1], t[2])):
    val = mult3[(orb, m)]
    l1_v = mult1[m] if m in mult1 else None
    l2_v = mult_L2_by_m[m] if m in mult_L2_by_m else None
    row = {
        "m": m,
        "M2": 2 * m,
        "orb": orb,
        "h_min": h,
        "f": f,
        "rep_x": list(x),
        "c3": str(c3[(orb, m)]),
        "mult_L3": val,
        "mult_L2": l2_v,
        "mult_L1": l1_v,
        "L3_minus_L2": (val - l2_v) if l2_v is not None else None,
        "L3_minus_L1": (val - l1_v) if l1_v is not None else None,
    }
    l3_rows.append(row)
    print(f"  m={m:2d} orb={orb} (h={h}, f={f}): L3={val:8d}  L2={str(l2_v):>8s}  L1={str(l1_v):>8s}  L3-L2={row['L3_minus_L2']}")

# Save results.json
results = {
    "elapsed_seconds": round(time.time() - t_start, 4),
    "part_a": {
        "e18_phi12": e18_phi12,
        "e13_phi8": e13_phi8,
        "charpoly_verified_8_to_26": True,
        "ladder_8_to_40": ladder_table,
        "exact_h_matches_8_to_40": all_node_matches,
    },
    "part_b": {
        "l2_series": {
            "m_range": [-1, m2_max],
            "mult_L1": {str(m): mult1[m] for m in range(-1, m2_max + 1)},
            "mult_L2": {str(m): mult_L2_by_m[m] for m in range(-1, m2_max + 1)},
            "diff_L2_minus_L1": {str(m): mult_L2_by_m[m] - mult1[m] for m in range(-1, m2_max + 1)},
            "phi8_times_diff": [int(x) for x in excess_num],
            "phi8_times_xi2": [int(x) for x in xi2_num],
            "phi16_times_xi2": [int(x) for x in xi2_phi16],
            "phi24_times_xi2": [int(x) for x in xi2_phi24],
            "kmw_identity_verified_up_to_q": deg,
            "serre_killed_L2": {str(m): p8[m + 3] - mult_L2_by_m[m] for m in range(-1, m2_max + 1)},
        },
        "e8_mod3_orbits": {str(k): int(v) for k, v in counts3.items()},
        "e8_mod3_antidominant_reps": {str(k): [list(v[0]), v[1]] for k, v in reps3.items()},
        "l3_rows": l3_rows,
        "s10_checks_passed": True,
    },
}

with open("<local-path>", "w") as fp:
    json.dump(results, fp, indent=2)

print(f"\nDone in {time.time() - t_start:.3f}s. Saved sims/run1511/results.json.")
