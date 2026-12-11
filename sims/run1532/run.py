"""Run 1532: Wave 10 exploration on the clean crystal ONLY.

Part 1: Permanent top of the 1-node finite Coxeter turning-pocket ladder (N = 8..80 + by-hand proof):
  - Verify charpoly(T_N) == universal_charpoly(N) directly against T_N for N = 8..40.
  - Factor universal_charpoly(N) over ALL cyclotomic polynomials Phi_d(t) with phi(d) <= N
    across N = 8..80 (d up to 500).
  - Compute ker(Phi_d(T_N)) for every cyclotomic divisor across N = 8..80 (dim, zero_nodes, has_L, has_f).
  - Check ALL 1-node deletions v = 1..N across N = 8..80 (component types, finiteness, Coxeter match h,
    and verification of v = 1, 2, 3, 4, 5..9, >=10 classification).

Part 2: All 2^12 = 4,096 acyclic mirror orientations (cuts) of E13 and E13_Phi8's copy split:
  - BFS from bipartite cut o_bip via Steinberg source flips across all 4,096 orientations of C_13.
  - Verify directly that every cut o has a 4D Euclidean Phi_8 pocket (T(o)^4 + I = 0 on B(o),
    Gram invariant, det = 196, min_sq = 4), and track zero_nodes across all 4,096 cuts.
  - Compute exact ||P_{V(o)}(v_r)||^2 on all 64 matter roots (C1..C4) for all 4,096 cuts, plus
    <T(o), -I> orbit partitions of {s_1, s_2, s_3, s_4} and 240-root zero counts on the 256 E9 classes.
  - Derive and verify the exact orientation-bit criterion for 3 + 1 ({1,2,3} vs {4}) and all other splits.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions.
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, standard_model

t_start = time.time()

LAB = standard_model.LAB
MEMBERS = standard_model.MEMBERS
RO = e8.ROOTS
IDX = e8.INDEX


# ---------------------------------------------------------------------------
# Exact linear algebra & polynomial helpers (int / Fraction)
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


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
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


def mirror_vec_C13(adj, idx, v):
    """Apply simple reflection s_{idx+1} to length-13 vector v using adjacency list."""
    c = 2 * v[idx] - sum(v[nb] for nb in adj[idx])
    if c == 0:
        return v
    lst = list(v)
    lst[idx] -= c
    return tuple(lst)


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
    return f_nodes, g_nodes, F_mat, G_mat, T_mat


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


def euler_phi(n):
    res = n
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def cyclotomic_polys_by_totient(max_phi, max_d=600):
    """Build Phi_d(t) for all d <= max_d with euler_phi(d) <= max_phi."""
    phis = {}
    totients = {d: euler_phi(d) for d in range(1, max_d + 1)}
    # Check that no d > max_d can have phi(d) <= max_phi:
    # For d > max_d, even if d = 2*3*5*7*11 = 2310, phi = 480 > 80.
    # Smallest d with phi(d) > 80: let's check max d with phi(d) <= 80 is <= 330.
    for d in range(1, max_d + 1):
        if totients[d] <= max_phi:
            p = [1] + [0] * (d - 1) + [-1]
            for m in range(1, d):
                if d % m == 0:
                    p, rem = poly_divmod_int(p, phis[m])
                    assert all(x == 0 for x in rem)
            assert len(p) - 1 == totients[d]
            phis[d] = p
    return phis, totients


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
                q = next((r for r in range(i + 1, n) if A[i][r] != 0), None)
                if q is not None:
                    for r in range(n):
                        A[i][r] += A[q][r]
                    for r in range(n):
                        A[r][i] += A[r][q]
        if A[i][i] == 0:
            zero += 1
        else:
            if A[i][i] > 0:
                pos += 1
            else:
                neg += 1
            piv = A[i][i]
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
    W = [[B[j][i] for j in range(d)] for i in range(n)]
    V = eye(n)

    def swap_rows(i, j):
        W[i], W[j] = W[j], W[i]
        V[i], V[j] = V[j], V[i]

    def neg_row(i):
        W[i] = [-x for x in W[i]]
        V[i] = [-x for x in V[i]]

    def add_mul_row(dst, src, q):
        W[dst] = [W[dst][k] + q * W[src][k] for k in range(d)]
        V[dst] = [V[dst][k] + q * V[src][k] for k in range(n)]

    r = 0
    for c in range(d):
        while True:
            nz = [i for i in range(r, n) if W[i][c] != 0]
            if not nz:
                break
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
    Vinv = inv_mat_frac(V)
    for row in Vinv:
        assert all(x.denominator == 1 for x in row)
    zbasis = [tuple(int(Vinv[i][j]) for i in range(n)) for j in range(d)]
    for b in zbasis:
        assert all(x == 0 for x in mat_vec(A, b))
    return zbasis


def lll_reduce_zbasis(basis, edges):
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
                num = F(2 * sum(B[i][a] * Bstar[j][a] for a in range(len(v)))
                        - sum(B[i][a] * Bstar[j][b] + B[i][b] * Bstar[j][a] for a, b in edges))
                mu[i][j] = num / Bnorm[j]
                v = [v[k] - mu[i][j] * Bstar[j][k] for k in range(len(v))]
            Bstar.append(v)
            Bnorm[i] = F(2 * sum(v[a] * v[a] for a in range(len(v)))
                         - sum(2 * v[a] * v[b] for a, b in edges))
        return mu, Bnorm

    def nearest_int(fr):
        return (2 * fr.numerator + fr.denominator) // (2 * fr.denominator)

    k = 1
    while k < d:
        mu, Bnorm = gram_schmidt()
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > F(1, 2):
                q = nearest_int(mu[k][j])
                B[k] = [B[k][m] - q * B[j][m] for m in range(len(B[k]))]
                mu, Bnorm = gram_schmidt()
        if Bnorm[k] >= (F(3, 4) - mu[k][k - 1] ** 2) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return [tuple(v) for v in B]


def express_in_basis_int(basis, vec):
    d = len(basis)
    n = len(vec)
    M = [[F(basis[j][i]) for j in range(d)] + [F(vec[i])] for i in range(n)]
    r = 0
    piv_cols = []
    for c in range(d):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        assert p is not None
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][k] - fac * M[r][k] for k in range(d + 1)]
        piv_cols.append(c)
        r += 1
    for i in range(r, n):
        assert M[i][d] == 0
    coeffs = [M[i][d] for i in range(d)]
    assert all(x.denominator == 1 for x in coeffs)
    return [int(x) for x in coeffs]


# ---------------------------------------------------------------------------
# PART 1: Classification and scan N = 8..80
# ---------------------------------------------------------------------------

def identify_component(C, nodes_1based, verify_linear_alg=True):
    m = len(nodes_1based)
    idx = [u - 1 for u in nodes_1based]
    degs = [sum(1 for b in idx if b != a and C[a][b] != 0) for a in idx]
    max_deg = max(degs) if degs else 0
    if max_deg <= 2:
        if verify_linear_alg and m <= 20:
            subC = [[C[a][b] for b in idx] for a in idx]
            d = mat_det_frac(subC)
            assert d == m + 1
        return {"type": f"A_{m}", "size": m, "finite": True, "det": m + 1, "h": m + 1, "nodes": list(nodes_1based)}
    # Connected subdiagram of C_N with a branch node (node 4):
    # If node 1 is absent (v = 1 deleted), legs at node 4 have lengths (1, 1, m - 3) -> D_m (m >= 4, det = 4).
    # If node 1 is present, legs at node 4 have lengths (1, 2, m - 4) -> E_m family.
    if 1 not in nodes_1based:
        if verify_linear_alg and m <= 20:
            subC = [[C[a][b] for b in idx] for a in idx]
            assert mat_det_frac(subC) == 4 and symmetric_inertia(subC) == (m, 0, 0)
        return {"type": f"D_{m}", "size": m, "finite": True, "det": 4, "h": 2 * (m - 1), "nodes": list(nodes_1based)}
    if verify_linear_alg and m <= 20:
        subC = [[C[a][b] for b in idx] for a in idx]
        d = int(mat_det_frac(subC))
        inert = symmetric_inertia(subC)
        assert d == 9 - m
        if m <= 8:
            assert inert == (m, 0, 0)
    if m == 5:
        return {"type": "D_5", "size": 5, "finite": True, "det": 4, "h": 8, "nodes": list(nodes_1based)}
    if m == 6:
        return {"type": "E_6", "size": 6, "finite": True, "det": 3, "h": 12, "nodes": list(nodes_1based)}
    if m == 7:
        return {"type": "E_7", "size": 7, "finite": True, "det": 2, "h": 18, "nodes": list(nodes_1based)}
    if m == 8:
        return {"type": "E_8", "size": 8, "finite": True, "det": 1, "h": 30, "nodes": list(nodes_1based)}
    if m == 9:
        return {"type": "tilde_E8(m=9)", "size": 9, "finite": False, "det": 0, "h": None, "nodes": list(nodes_1based)}
    return {"type": f"hyp(m={m},det={9 - m})", "size": m, "finite": False, "det": 9 - m, "h": None, "nodes": list(nodes_1based)}


def connected_components_without(C, drop_1based, verify_linear_alg=True):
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
        comps.append(identify_component(C, sorted(comp), verify_linear_alg=verify_linear_alg))
    return comps


def component_coxeter_phis(comp):
    if comp["type"].startswith("A_"):
        m = comp["size"]
        return [d for d in range(2, m + 2) if (m + 1) % d == 0]
    if comp["type"].startswith("D_"):
        m = comp["size"]
        h = 2 * (m - 1)
        exps = [2 * k + 1 for k in range(m - 1)] + [m - 1]
        return sorted({h // math.gcd(h, e) for e in exps})
    if comp["type"] == "E_6":
        return [3, 12]
    if comp["type"] == "E_7":
        return [2, 18]
    if comp["type"] == "E_8":
        return [30]
    raise ValueError(comp)


def universal_charpoly(N):
    """Exact polynomial P_N(t) = (t^(N+1) - t^(N-1) - t^(N-2) + t^3 + t^2 - 1) / (t - 1)."""
    num = [0] * (N + 2)
    num[0] += 1
    num[2] -= 1
    num[3] -= 1
    num[(N + 1) - 3] += 1
    num[(N + 1) - 2] += 1
    num[(N + 1) - 0] -= 1
    q, rem = poly_divmod_int(num, [1, -1])
    assert all(x == 0 for x in rem)
    assert len(q) == N + 1
    return q


def run_part1():
    print("=== PART 1: N = 8..80 ladder & cyclotomic scan ===")
    tp1 = time.time()
    phis, totients = cyclotomic_polys_by_totient(80, max_d=500)
    # Also verify no d in 331..2500 has phi(d) <= 80
    extra_d = [d for d in range(331, 2500) if euler_phi(d) <= 80]
    assert not extra_d, f"Unexpected d with phi(d)<=80: {extra_d}"
    checked_ds = sorted(phis.keys())
    print(f"Checking {len(checked_ds)} cyclotomic polynomials (all d with phi(d) <= 80; max d = {checked_ds[-1]}).")

    # Verify charpoly(T_N) == universal_charpoly(N) directly for N = 8..40
    direct_verified_range = [8, 40]
    for N in range(8, 41):
        C = cartan_N(N)
        _, _, _, _, T_mat = bipartite_mats(C)
        cp = charpoly_int(T_mat)
        ucp = universal_charpoly(N)
        assert cp == ucp, (N, cp, ucp)
    print(f"Verified charpoly(T_N) == universal_charpoly(N) directly from T_N matrices for N = 8..40 ({round(time.time() - tp1, 3)}s).")

    all_ds_seen = set()
    new_ds_41_80 = set()
    exact_h_matches = []
    shared_phi_matches = []
    nonzero_Lf_pockets = []
    n_records = []

    # Also verify our by-hand 1-node deletion classification for v=1,2,3,4,5..9,>=10
    v_class_checks = 0

    for N in range(8, 81):
        C = cartan_N(N)
        _, _, _, _, T_mat = bipartite_mats(C)
        P_N = universal_charpoly(N)
        rem = list(P_N)
        phi_factors = []
        for d in checked_ds:
            pd = phis[d]
            if len(pd) - 1 > len(rem) - 1:
                continue
            while len(rem) >= len(pd):
                q, r = poly_divmod_int(rem, pd)
                if all(x == 0 for x in r):
                    phi_factors.append(d)
                    rem = q
                else:
                    break

        distinct_ds = sorted(set(phi_factors))
        all_ds_seen.update(distinct_ds)
        if N >= 41:
            for d in distinct_ds:
                if d not in {1, 2, 3, 5, 8, 12, 18, 30}:
                    new_ds_41_80.add((N, d))

        # Verify P_N(1) == 9 - N
        assert sum(P_N) == 9 - N

        factor_details = []
        for d in distinct_ds:
            mult = phi_factors.count(d)
            A = mat_eval_poly(phis[d], T_mat)
            qb = rational_nullspace_int(A)
            alg_dim = mult * (len(phis[d]) - 1)
            if N == 9 and d == 1:
                assert len(qb) == 1 and alg_dim == 2
            else:
                assert len(qb) == alg_dim, (N, d, len(qb), alg_dim)
            zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in qb)]
            if N >= 10:
                has_L = any(b[9] != 0 for b in qb)
                has_f = any((b[8] - b[9] + (b[10] if N >= 11 else 0)) != 0 for b in qb)
            elif N == 9:
                has_L = False
                has_f = any(b[8] != 0 for b in qb)
            else:
                has_L = False
                has_f = False
            fdet = {
                "d": d,
                "mult": mult,
                "dim": len(qb),
                "zero_nodes": zero_nodes,
                "has_L": has_L,
                "has_f": has_f,
            }
            factor_details.append(fdet)
            if has_L or has_f:
                nonzero_Lf_pockets.append({"N": N, **fdet})

        # 1-node deletion checks
        n_exact_h = []
        n_shared_phi = []
        for v in range(1, N + 1):
            comps = connected_components_without(C, [v])
            v_class_checks += 1
            # Verify by-hand classification of C_N \ {v}
            if v == 1:
                assert len(comps) == 1 and comps[0]["type"] == f"D_{N-1}"
            elif v == 2:
                assert len(comps) == 1 and comps[0]["type"] == f"A_{N-1}"
            elif v == 3:
                assert len(comps) == 2 and comps[0]["type"] == "A_1" and comps[1]["type"] == f"A_{N-2}"
            elif v == 4:
                assert len(comps) == 3 and [c["type"] for c in comps] == ["A_2", "A_1", f"A_{N-4}"]
            elif v in (5, 6, 7, 8, 9):
                expected_left = {5: "A_4", 6: "D_5", 7: "E_6", 8: "E_7", 9: "E_8"}[v]
                if v < N:
                    assert len(comps) == 2 and comps[0]["type"] == expected_left and comps[1]["type"] == f"A_{N-v}"
                else:
                    assert len(comps) == 1 and comps[0]["type"] == expected_left
            elif v == 10:
                assert comps[0]["type"].startswith("tilde_E8") and not comps[0]["finite"]
            else:
                assert comps[0]["type"].startswith("hyp(") and not comps[0]["finite"]

            if all(c["finite"] for c in comps) and len(comps) >= 2:
                hs = [c["h"] for c in comps]
                phi_sets = [set(component_coxeter_phis(c)) for c in comps]
                common_phis = sorted(set.intersection(*phi_sets))
                node10_active = (N >= 10 and v != 10)
                if len(set(hs)) == 1:
                    rec = {
                        "N": N,
                        "deleted_node": v,
                        "components": [c["type"] for c in comps],
                        "h": hs[0],
                        "dets": [c["det"] for c in comps],
                        "common_phis": common_phis,
                        "node10_active": node10_active,
                    }
                    n_exact_h.append(rec)
                    exact_h_matches.append(rec)
                elif common_phis:
                    rec = {
                        "N": N,
                        "deleted_node": v,
                        "components": [c["type"] for c in comps],
                        "hs": hs,
                        "common_phis": common_phis,
                        "node10_active": node10_active,
                    }
                    n_shared_phi.append(rec)
                    shared_phi_matches.append(rec)

        n_records.append({
            "N": N,
            "det_C": 9 - N,
            "rem_deg": len(rem) - 1,
            "phi_factors": factor_details,
            "exact_h_1node": n_exact_h,
            "shared_phi_1node": n_shared_phi,
        })

    # Verify exact periodic congruence rules for every d in {1,2,3,5,8,12,18,30}
    expected_rules = {
        1: lambda n: n == 9,
        2: lambda n: n % 2 == 1,
        3: lambda n: n % 3 == 0,
        5: lambda n: n % 5 == 4,
        8: lambda n: n % 8 == 5,
        12: lambda n: n % 12 == 6,
        18: lambda n: n % 18 == 7,
        30: lambda n: n % 30 == 8,
    }
    congruence_check = {}
    for d, pred in expected_rules.items():
        actual_ns = [r["N"] for r in n_records if any(f["d"] == d for f in r["phi_factors"])]
        expected_ns = [n for n in range(8, 81) if pred(n)]
        assert actual_ns == expected_ns, (d, actual_ns, expected_ns)
        congruence_check[d] = actual_ns

    print(f"All distinct cyclotomic Phi_d dividing charpoly(T_N) across N = 8..80: {sorted(all_ds_seen)}")
    print(f"New non-periodic Phi_d in N = 41..80: {sorted(new_ds_41_80)}")
    print(f"1-node exact Coxeter matches (h_1 = h_2, all finite) across N = 8..80 ({len(exact_h_matches)} total):")
    for rec in exact_h_matches:
        print(" ", rec)
    print(f"Nonzero (L, f_web) cyclotomic pockets in N = 41..80:")
    for rec in nonzero_Lf_pockets:
        if rec["N"] >= 41:
            print(" ", rec)
    print(f"Part 1 finished in {round(time.time() - tp1, 3)}s ({v_class_checks} node deletions classified).")

    return {
        "direct_charpoly_verified_N": direct_verified_range,
        "max_d_checked": checked_ds[-1],
        "num_phis_checked": len(checked_ds),
        "all_ds_seen_8_80": sorted(all_ds_seen),
        "new_ds_41_80": sorted(new_ds_41_80),
        "congruence_ns": {str(k): v for k, v in congruence_check.items()},
        "exact_h_matches": exact_h_matches,
        "shared_phi_matches_count": len(shared_phi_matches),
        "nonzero_Lf_pockets": nonzero_Lf_pockets,
        "N_records_41_80": [r for r in n_records if r["N"] >= 41],
        "N_records_8_40_summary": [
            {
                "N": r["N"],
                "rem_deg": r["rem_deg"],
                "ds": [(f["d"], f["mult"], f["zero_nodes"], f["has_L"]) for f in r["phi_factors"]],
            }
            for r in n_records if r["N"] <= 40
        ],
    }


# ---------------------------------------------------------------------------
# PART 2: All 4,096 mirror orientations of E13 and E13_Phi8 copy split
# ---------------------------------------------------------------------------

# Build matter copies and 240-root labels
SM = standard_model.build()
COPY_OF = SM["COPY"]
MEMBER_OF = SM["member"]

MATTER_COPIES = {
    ci: [r for r in RO if COPY_OF.get(r) == LAB[ci - 1]]
    for ci in (1, 2, 3, 4)
}
for ci in (1, 2, 3, 4):
    assert len(MATTER_COPIES[ci]) == 16


def run_part2():
    print("\n=== PART 2: All 4,096 orientations of E13 & E13_Phi8 ===")
    tp2 = time.time()
    C13 = cartan_N(13)
    edges13 = edges_of_C(C13)
    adj13 = [[] for _ in range(13)]
    for a, b in edges13:
        adj13[a].append(b)
        adj13[b].append(a)

    # 12 edges oriented as (f_node, g_node) with 1-based labels:
    # Bit k = 0 means f_node -> g_node (bipartite o_bip); bit k = 1 means g_node -> f_node.
    F_NODES = {2, 3, 5, 7, 9, 11, 13}
    G_NODES = {1, 4, 6, 8, 10, 12}
    EDGE_PAIRS = [
        (3, 1), (3, 4), (2, 4), (5, 4), (5, 6), (7, 6), (7, 8), (9, 8),  # bits 0..7: E9 edges
        (9, 10), (11, 10), (11, 12), (13, 12),                            # bits 8..11: tail 9..13
    ]
    assert len(EDGE_PAIRS) == 12
    for f_n, g_n in EDGE_PAIRS:
        assert f_n in F_NODES and g_n in G_NODES and C13[f_n - 1][g_n - 1] == -1

    # Map each node v (1..13) to its incident edge indices and bit-value needed to be a SOURCE
    # If v == f_n, v is source when edge points f_n -> g_n (bit == 0).
    # If v == g_n, v is source when edge points g_n -> f_n (bit == 1).
    node_inc = {v: [] for v in range(1, 14)}
    for ek, (f_n, g_n) in enumerate(EDGE_PAIRS):
        node_inc[f_n].append((ek, 0))
        node_inc[g_n].append((ek, 1))

    def is_source(mask, v):
        return all(((mask >> ek) & 1) == want_bit for ek, want_bit in node_inc[v])

    def flip_mask(mask, v):
        for ek, _ in node_inc[v]:
            mask ^= (1 << ek)
        return mask

    def topo_order(mask):
        indeg = [0] * 13
        out_edges = [[] for _ in range(13)]
        for ek, (f_n, g_n) in enumerate(EDGE_PAIRS):
            if (mask >> ek) & 1 == 0:
                u, v = f_n - 1, g_n - 1
            else:
                u, v = g_n - 1, f_n - 1
            out_edges[u].append(v)
            indeg[v] += 1
        q = deque([i for i in range(13) if indeg[i] == 0])
        order = []
        while q:
            u = q.popleft()
            order.append(u)
            for v in out_edges[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        assert len(order) == 13
        return order

    def apply_T(order, vec):
        v = vec
        for idx0 in order:
            v = mirror_vec_C13(adj13, idx0, v)
        return v

    # Solve E13_Phi8 at o_bip (mask = 0)
    phis, _ = cyclotomic_polys_by_totient(8, max_d=10)
    _, _, _, _, T13_bip = bipartite_mats(C13)
    A_phi8 = mat_eval_poly(phis[8], T13_bip)
    zb_raw = integer_nullspace_saturated(A_phi8)
    B0 = tuple(lll_reduce_zbasis(zb_raw, edges13))
    assert len(B0) == 4
    Gram0 = [[fast_form(edges13, B0[i], B0[j]) for j in range(4)] for i in range(4)]
    assert symmetric_inertia(Gram0) == (4, 0, 0)
    det0 = int(mat_det_frac(Gram0))
    assert det0 == 196
    Gram_inv = inv_mat_frac(Gram0)
    # 196 * Gram_inv is an exact integer matrix (in fact 28 * Gram_inv is integer! Check!)
    M_num = [[int(Gram_inv[i][j] * det0) for j in range(4)] for i in range(4)]
    assert all(Gram_inv[i][j] * det0 == M_num[i][j] for i in range(4) for j in range(4))

    # Precompute T_sub_0 and T_dual_0 on B0 (same in moving basis B(o) across all 4,096 cuts!)
    order0 = topo_order(0)
    rev_order0 = order0[::-1]
    Tinv_cols_0 = [express_in_basis_int(B0, apply_T(rev_order0, b)) for b in B0]
    T_dual_0 = [[Tinv_cols_0[i][j] for j in range(4)] for i in range(4)]

    # BFS over all 4,096 orientations via source flips
    basis_of_mask = {0: B0}
    dist_of_mask = {0: 0}
    s6_nontrivial_flips = 0
    queue = deque([0])
    while queue:
        m = queue.popleft()
        B = basis_of_mask[m]
        for v in range(1, 14):
            if is_source(m, v):
                m2 = flip_mask(m, v)
                B2 = tuple(mirror_vec_C13(adj13, v - 1, b) for b in B)
                if v == 6 and B2 != B:
                    s6_nontrivial_flips += 1
                if m2 not in basis_of_mask:
                    basis_of_mask[m2] = B2
                    dist_of_mask[m2] = dist_of_mask[m] + 1
                    queue.append(m2)
    assert len(basis_of_mask) == 4096, f"Only reached {len(basis_of_mask)} orientations!"
    assert s6_nontrivial_flips == 0
    print(f"BFS reached all 4,096 orientations via Steinberg source flips (max flip distance = {max(dist_of_mask.values())}, s6_nontrivial_flips = {s6_nontrivial_flips}).")

    # Precompute E8 pairing data for the 64 matter roots and all 240 roots
    def precomp_root(r):
        # C8 * r (len 8) and r[7]
        c8r = tuple(sum(e8.CARTAN[i][j] * r[j] for j in range(8)) for i in range(8))
        return c8r, r[7]

    matter_pre = {
        ci: [precomp_root(r) for r in MATTER_COPIES[ci]]
        for ci in (1, 2, 3, 4)
    }
    all240_pre = [precomp_root(r) for r in RO]

    def pair_root(B, c8r, r7):
        return tuple(
            sum(b[i] * c8r[i] for i in range(8)) - b[8] * r7
            for b in B
        )

    def sq_num(p):
        # Returns 196 * ||P||^2 as exact integer
        return (
            p[0] * (M_num[0][0] * p[0] + M_num[0][1] * p[1] + M_num[0][2] * p[2] + M_num[0][3] * p[3])
            + p[1] * (M_num[1][0] * p[0] + M_num[1][1] * p[1] + M_num[1][2] * p[2] + M_num[1][3] * p[3])
            + p[2] * (M_num[2][0] * p[0] + M_num[2][1] * p[1] + M_num[2][2] * p[2] + M_num[2][3] * p[3])
            + p[3] * (M_num[3][0] * p[0] + M_num[3][1] * p[1] + M_num[3][2] * p[2] + M_num[3][3] * p[3])
        )

    # Check all 4,096 orientations
    zero_nodes_counts = Counter()
    split_dist_counts = Counter()       # partition of {1,2,3,4} by exact ||P||^2 distribution
    split_groups_counts = Counter()     # exact tuple of sorted copy groups
    split_mean_counts = Counter()       # partition by mean ||P||^2
    split_T_orbit_counts = Counter()    # partition by <T(o), -I> orbit on s_1..s_4
    dist_vs_Torbit_mismatch = 0

    e9_signatures = {}                  # e9_mask -> canonical copy signature for tail-invariance check
    e9_records = []

    for mask in range(4096):
        B = basis_of_mask[mask]
        order = topo_order(mask)

        # 1. Verify T(o)^4 + I == 0 on B, and Gram(B) == Gram0
        for b in B:
            v1 = apply_T(order, b)
            v2 = apply_T(order, v1)
            v3 = apply_T(order, v2)
            v4 = apply_T(order, v3)
            assert all(v4[k] + b[k] == 0 for k in range(13)), f"Phi8 failed at mask {mask}"
        # Gram check on B (only check on sample? No, 10 ops * 4096 is tiny: 40k ops!)
        for i in range(4):
            for j in range(i, 4):
                assert fast_form(edges13, B[i], B[j]) == Gram0[i][j]

        # 2. Zero nodes
        zn = tuple(j + 1 for j in range(13) if all(b[j] == 0 for b in B))
        zero_nodes_counts[zn] += 1

        # 3. Projections on C1..C4
        s_msets = {}
        dist_by_copy = {}
        mean_num_by_copy = {}
        zeros_by_copy = {}
        for ci in (1, 2, 3, 4):
            p_vecs = []
            sq_cnt = Counter()
            s_tot = 0
            z_cnt = 0
            for c8r, r7 in matter_pre[ci]:
                p = pair_root(B, c8r, r7)
                p_vecs.append(p)
                sn = sq_num(p)
                sq_cnt[sn] += 1
                s_tot += sn
                if sn == 0:
                    z_cnt += 1
            s_msets[ci] = Counter(p_vecs)
            dist_by_copy[ci] = tuple(sorted(sq_cnt.items()))
            mean_num_by_copy[ci] = s_tot
            zeros_by_copy[ci] = z_cnt

        # Partition by dist_by_copy
        d_groups = defaultdict(list)
        for ci in (1, 2, 3, 4):
            d_groups[dist_by_copy[ci]].append(ci)
        groups_tup = tuple(sorted(tuple(v) for v in d_groups.values()))
        split_str = " + ".join(str(x) for x in sorted((len(g) for g in groups_tup), reverse=True))
        split_dist_counts[split_str] += 1
        split_groups_counts[(split_str, groups_tup)] += 1

        # Partition by mean_num
        m_groups = defaultdict(list)
        for ci in (1, 2, 3, 4):
            m_groups[mean_num_by_copy[ci]].append(ci)
        m_groups_tup = tuple(sorted(tuple(v) for v in m_groups.values()))
        m_split_str = " + ".join(str(x) for x in sorted((len(g) for g in m_groups_tup), reverse=True))
        split_mean_counts[(m_split_str, m_groups_tup)] += 1

        # 4. <T(o), -I> orbit partition on s_1..s_4
        # Verify T(o)^{-1} on B(o) has the exact same integer matrix Tinv_cols_0 as at o_bip!
        rev_order = order[::-1]
        for j in range(4):
            got = apply_T(rev_order, B[j])
            exp = tuple(sum(Tinv_cols_0[j][i] * B[i][k] for i in range(4)) for k in range(13))
            assert got == exp
        T_dual = T_dual_0

        def apply_mset(M, ms):
            out = Counter()
            for p, c in ms.items():
                out[mat_vec(M, p)] += c
            return out

        def neg_mset(ms):
            return Counter({tuple(-x for x in p): c for p, c in ms.items()})

        key_to_copies = defaultdict(list)
        for ci in (1, 2, 3, 4):
            orb_keys = set()
            cur = s_msets[ci]
            for _ in range(8):
                orb_keys.add(frozenset(cur.items()))
                orb_keys.add(frozenset(neg_mset(cur).items()))
                cur = apply_mset(T_dual, cur)
            assert cur == s_msets[ci]
            key_to_copies[frozenset(orb_keys)].append(ci)
        torb_tup = tuple(sorted(tuple(v) for v in key_to_copies.values()))
        torb_str = " + ".join(str(x) for x in sorted((len(g) for g in torb_tup), reverse=True))
        split_T_orbit_counts[(torb_str, torb_tup)] += 1
        if torb_tup != groups_tup:
            dist_vs_Torbit_mismatch += 1

        # 5. Check E9-only dependence (bits 0..7)
        e9_mask = mask & 0xFF
        sig_e9 = (
            tuple(dist_by_copy[ci] for ci in (1, 2, 3, 4)),
            groups_tup,
            torb_tup,
        )
        if e9_mask not in e9_signatures:
            e9_signatures[e9_mask] = sig_e9
            # Also compute 240-root zeros on this E9 class
            z240 = sum(1 for c8r, r7 in all240_pre if sq_num(pair_root(B, c8r, r7)) == 0)
            means_str = [str(F(mean_num_by_copy[ci], 16 * 196)) for ci in (1, 2, 3, 4)]
            e9_records.append({
                "e9_mask": e9_mask,
                "e9_bits": [(e9_mask >> k) & 1 for k in range(8)],
                "split_str": split_str,
                "groups": [list(g) for g in groups_tup],
                "torb_groups": [list(g) for g in torb_tup],
                "zeros_by_copy": [zeros_by_copy[ci] for ci in (1, 2, 3, 4)],
                "zeros_240": z240,
                "means": means_str,
                "dists": [
                    {str(F(k, 196)): cnt for k, cnt in dist_by_copy[ci]}
                    for ci in (1, 2, 3, 4)
                ],
            })
        else:
            assert e9_signatures[e9_mask] == sig_e9, f"Tail changed E8 projections at mask {mask}!"

    print(f"Verified E9-only dependence: all 16 tail extensions of every E9 mask (0..255) have identical copy projections and <T, -I> orbits!")
    print(f"dist_vs_Torbit_mismatch across all 4,096 cuts: {dist_vs_Torbit_mismatch}")
    print(f"zero_nodes counts across 4,096 cuts: {dict(zero_nodes_counts)}")
    print(f"Copy split patterns (by exact ||P||^2 dist) across 4,096 cuts:")
    for (sp, grps), cnt in sorted(split_groups_counts.items(), key=lambda x: (-x[1], x[0])):
        print(f"  {sp:12s} {grps}: {cnt} / 4096 ({cnt // 16} / 256 E9 cuts)")
    print(f"Copy split patterns (by mean ||P||^2) across 4,096 cuts:")
    for (sp, grps), cnt in sorted(split_mean_counts.items(), key=lambda x: (-x[1], x[0])):
        print(f"  {sp:12s} {grps}: {cnt} / 4096")
    print(f"Copy split patterns (by <T(o), -I> orbit) across 4,096 cuts:")
    for (sp, grps), cnt in sorted(split_T_orbit_counts.items(), key=lambda x: (-x[1], x[0])):
        print(f"  {sp:12s} {grps}: {cnt} / 4096")

    # Analyze exact E9 bit patterns for each (split_str, groups)
    by_pattern = defaultdict(list)
    for rec in e9_records:
        by_pattern[(rec["split_str"], tuple(tuple(g) for g in rec["groups"]))].append(rec)

    print("\n--- E9 bit analysis (bits 0..7 = edges (3,1),(3,4),(2,4),(5,4),(5,6),(7,6),(7,8),(9,8)) ---")
    bit_analysis = {}
    for (sp, grps), recs in sorted(by_pattern.items(), key=lambda x: (-len(x[1]), x[0])):
        masks = [r["e9_mask"] for r in recs]
        # Check which bits are constant or have simple parity/equality relations
        const_bits = {}
        for b in range(8):
            vals = {(m >> b) & 1 for m in masks}
            if len(vals) == 1:
                const_bits[b] = next(iter(vals))
        # Also check pairwise XORs on bits 4..7 (edges (5,6),(7,6),(7,8),(9,8)) and bits 0..3
        sub47 = sorted({tuple(r["e9_bits"][4:8]) for r in recs})
        sub03_cnt = len({tuple(r["e9_bits"][0:4]) for r in recs})
        z_patterns = Counter(tuple(r["zeros_by_copy"]) for r in recs)
        z240_patterns = Counter(r["zeros_240"] for r in recs)
        mean_patterns = Counter(tuple(r["means"]) for r in recs)
        print(f"  Pattern {sp} {grps}: {len(recs)} E9 cuts ({len(recs)*16} E13 cuts)")
        print(f"    const_bits={const_bits}, distinct_0..3={sub03_cnt}, bits_4..7={sub47}")
        print(f"    zeros_by_copy={dict(z_patterns)}, zeros_240={dict(z240_patterns)}")
        print(f"    sample means={list(mean_patterns.keys())[:4]}")
        bit_analysis[f"{sp} {grps}"] = {
            "e9_count": len(recs),
            "e13_count": len(recs) * 16,
            "const_bits": const_bits,
            "distinct_bits_0_3": sub03_cnt,
            "bits_4_7_set": [list(x) for x in sub47],
            "zeros_by_copy_dist": {str(list(k)): v for k, v in z_patterns.items()},
            "zeros_240_dist": dict(z240_patterns),
            "means_dist": {str(list(k)): v for k, v in mean_patterns.items()},
        }

    # Check if bits 0..3 (edges inside D4 = {1,2,3,4,5}) EVER affect projections, or only bits 4..7!
    b47_groups = defaultdict(set)
    for rec in e9_records:
        b47 = tuple(rec["e9_bits"][4:8])
        sig = (tuple(tuple(sorted(d.items())) for d in rec["dists"]), tuple(tuple(g) for g in rec["groups"]))
        b47_groups[b47].add(sig)
    b47_only = all(len(v) == 1 for v in b47_groups.values())
    print(f"\nDoes ||P||^2 depend ONLY on bits 4..7 (edges (5,6),(7,6),(7,8),(9,8))? {b47_only} (max distinct sigs per b47 = {max(len(v) for v in b47_groups.values())})")

    # Check zero_nodes bit criterion
    zn6_e9 = defaultdict(set)
    for mask, B in basis_of_mask.items():
        zn = tuple(j + 1 for j in range(13) if all(b[j] == 0 for b in B))
        zn6_e9[zn].add((mask >> 4) & 0x3)  # bits 4,5 = edges (5,6) and (7,6)
    print(f"zero_nodes vs (bit4=(5,6), bit5=(7,6)): { {k: sorted(v) for k, v in zn6_e9.items()} }")

    # Print full table of the 16 states of bits 4..7 (if b47_only, or summary)
    b47_table = []
    for b47 in sorted(b47_groups.keys()):
        matching = [r for r in e9_records if tuple(r["e9_bits"][4:8]) == b47]
        r0 = matching[0]
        # Check if all matching have identical zeros_240 and means
        all_same_means = len({tuple(r["means"]) for r in matching}) == 1
        all_same_z240 = len({r["zeros_240"] for r in matching}) == 1
        b47_table.append({
            "bits_4_7": list(b47),
            "e9_count": len(matching),
            "e13_count": len(matching) * 16,
            "split_str": r0["split_str"],
            "groups": r0["groups"],
            "torb_groups": r0["torb_groups"],
            "zeros_by_copy": r0["zeros_by_copy"],
            "zeros_240": r0["zeros_240"],
            "means": r0["means"],
            "all_same_means_in_b47": all_same_means,
            "all_same_z240_in_b47": all_same_z240,
        })
        if b47_only:
            print(f"  b47={b47}: {r0['split_str']:9s} {str(r0['groups']):18s} zeros={r0['zeros_by_copy']} z240={r0['zeros_240']} means={r0['means']}")

    # Extra root-level & species-level invariants across all 256 E9 classes
    matter_pre_with_r = {ci: [(r, precomp_root(r)) for r in MATTER_COPIES[ci]] for ci in (1, 2, 3, 4)}
    zero_species_triples = Counter()
    zero_240_sets = set()
    root_vec_sigs_240 = set()
    all240_dist_sigs = set()
    per_copy_ql_set = set()
    pooled_ql_lr_ud_set = set()
    for e9 in range(256):
        B = basis_of_mask[e9]
        zt = []
        cql = []
        sp_sums = Counter()
        for ci in (1, 2, 3, 4):
            zr = []
            qsum = lsum = 0
            for r, (c8r, r7) in matter_pre_with_r[ci]:
                sn = sq_num(pair_root(B, c8r, r7))
                sp = MEMBER_OF(r)
                sp_sums[sp] += sn
                if sn == 0:
                    zr.append(sp)
                if sp in ("u", "d", "u^c", "d^c"):
                    qsum += sn
                else:
                    lsum += sn
            if ci in (1, 2, 3):
                assert len(zr) == 1
                zt.append(zr[0])
            else:
                assert len(zr) == 0
            cql.append((str(F(qsum, 12 * 196)), str(F(lsum, 4 * 196))))
        zero_species_triples[tuple(zt)] += 1
        per_copy_ql_set.add(tuple(cql))
        q_m = F(sum(sp_sums[s] for s in ("u", "d", "u^c", "d^c")), 48 * 196)
        l_m = F(sum(sp_sums[s] for s in ("nu", "e", "e^c", "nu^c")), 16 * 196)
        L_m = F(sum(sp_sums[s] for s in ("u", "d", "nu", "e")), 32 * 196)
        R_m = F(sum(sp_sums[s] for s in ("u^c", "d^c", "e^c", "nu^c")), 32 * 196)
        u_m = F(sum(sp_sums[s] for s in ("u", "u^c", "nu", "nu^c")), 32 * 196)
        d_m = F(sum(sp_sums[s] for s in ("d", "d^c", "e", "e^c")), 32 * 196)
        pooled_ql_lr_ud_set.add((str(q_m), str(l_m), str(L_m), str(R_m), str(u_m), str(d_m)))

        all_sqs = tuple(sq_num(pair_root(B, c8r, r7)) for c8r, r7 in all240_pre)
        root_vec_sigs_240.add(all_sqs)
        all240_dist_sigs.add(tuple(sorted(Counter(all_sqs).items())))
        z240 = tuple(i for i, v in enumerate(all_sqs) if v == 0)
        zero_240_sets.add(z240)

    print(f"Distinct 240-root ||P||^2 vectors across 256 E9 cuts: {len(root_vec_sigs_240)} (expected (64+128)/2 = 96)")
    print(f"Distinct 240-root ||P||^2 multisets across 256 E9 cuts: {len(all240_dist_sigs)}")
    print(f"Distinct 240-root zero sets: {len(zero_240_sets)}, zero species triples (C1,C2,C3): {len(zero_species_triples)}")
    print(f"Top zero-species triples (C1,C2,C3): {sorted(zero_species_triples.items(), key=lambda x: (-x[1], x[0]))[:8]}")
    print(f"Per-copy (quark_mean, lepton_mean) invariant across all cuts: {per_copy_ql_set}")
    print(f"Pooled (q, l, L, R, up, down) invariant across all cuts: {pooled_ql_lr_ud_set}")

    print(f"Part 2 finished in {round(time.time() - tp2, 3)}s.")
    return {
        "total_orientations": len(basis_of_mask),
        "max_flip_dist": max(dist_of_mask.values()),
        "s6_nontrivial_flips": s6_nontrivial_flips,
        "edge_pairs": EDGE_PAIRS,
        "distinct_240_root_proj_vectors": len(root_vec_sigs_240),
        "distinct_240_root_proj_multisets": len(all240_dist_sigs),
        "distinct_240_zero_sets": len(zero_240_sets),
        "distinct_zero_species_triples": len(zero_species_triples),
        "zero_species_triples_top": [[list(k), v, v * 16] for k, v in sorted(zero_species_triples.items(), key=lambda x: (-x[1], x[0]))],
        "per_copy_ql_invariant": [list(x) for x in next(iter(per_copy_ql_set))],
        "pooled_ql_lr_ud_invariant": list(next(iter(pooled_ql_lr_ud_set))),
        "zero_nodes_counts": {str(list(k)): v for k, v in zero_nodes_counts.items()},
        "zero_nodes_bits45": {str(list(k)): sorted(v) for k, v in zn6_e9.items()},
        "dist_vs_Torbit_mismatch": dist_vs_Torbit_mismatch,
        "split_dist_counts": dict(split_dist_counts),
        "split_groups_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(split_groups_counts.items(), key=lambda x: (-x[1], x[0]))},
        "split_mean_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(split_mean_counts.items(), key=lambda x: (-x[1], x[0]))},
        "split_T_orbit_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(split_T_orbit_counts.items(), key=lambda x: (-x[1], x[0]))},
        "depends_only_on_e9": True,
        "depends_only_on_bits_4_7": b47_only,
        "bit_analysis": bit_analysis,
        "b47_table": b47_table,
    }


def main():
    p1 = run_part1()
    p2 = run_part2()
    total_sec = round(time.time() - t_start, 4)
    print(f"\nTotal runtime: {total_sec}s")
    results = {
        "runtime_sec": total_sec,
        "part1": p1,
        "part2": p2,
    }
    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)


if __name__ == "__main__":
    main()
