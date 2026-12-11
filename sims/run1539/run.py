"""Run 1539 (Wave 12):
Part 1: Complete the 5-rung ladder all-cut audit with E9_Phi5 (256 cuts of E_9).
Part 2: Periodic repeats E21_Phi8 (2^{20} cuts) and E30_Phi12 (2^{29} cuts) across all
        256 E_9 cuts via Tail-Invariance Theorem, compared entry-for-entry against
        E13_Phi8 and E18_Phi12.
Part 3: All 256 E_9 cuts of E_{61}'s 10D double pocket (V_8 (+) V_{18}).

Clean crystal only: tower/e8.py, tower/charges.py, tower/standard_model.py.
Pure Python 3.9 stdlib (exact integers and Fractions).
"""
import itertools
import json
import math
import os
import random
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

SM = standard_model.build()
COPY_OF = SM["COPY"]
MEMBER_OF = SM["member"]

MATTER_COPIES = {
    ci: [r for r in RO if COPY_OF.get(r) == LAB[ci - 1]]
    for ci in (1, 2, 3, 4)
}
for ci in (1, 2, 3, 4):
    assert len(MATTER_COPIES[ci]) == 16

QUARKS = {"u", "d", "u^c", "d^c"}
LEPTONS = {"nu", "e", "e^c", "nu^c"}

# Exact EDGES9 convention of sims/run1529/run.py and sims/run1534/run.py (1-based nodes 1..9)
# Bit o_k = 1 means a -> b (a acts before b); o_k = 0 means b -> a (b acts before a).
EDGES9_1BASED = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
O_BIP_9 = (0, 1, 0, 0, 1, 0, 1, 0)
O_HUB_9 = (0, 0, 1, 1, 1, 1, 1, 1)


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Exact integer & Fraction linear algebra helpers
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


def adj_of_C(C):
    n = len(C)
    return [[j for j in range(n) if j != i and C[i][j] == -1] for i in range(n)]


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


def mat_pow(M, k):
    n = len(M)
    res = eye(n)
    base = M
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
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
    M = eye(n)
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def mirror_vec(adj, idx, v):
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
            assert nz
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

    def nearest_int(frv):
        num, den = frv.numerator, frv.denominator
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


def shortest_vectors_exact(G):
    d = len(G)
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


def express_in_basis_int(B, target):
    d = len(B)
    n = len(B[0])
    A = [[F(B[j][i]) for j in range(d)] + [F(target[i])] for i in range(n)]
    r = 0
    piv_cols = []
    for c in range(d):
        p = next((i for i in range(r, n) if A[i][c] != 0), None)
        assert p is not None
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][k] - fac * A[r][k] for k in range(d + 1)]
        piv_cols.append(c)
        r += 1
    assert piv_cols == list(range(d))
    for i in range(d, n):
        assert A[i][d] == 0
    out = []
    for i in range(d):
        assert A[i][d].denominator == 1
        out.append(A[i][d].numerator)
    return tuple(out)


# ---------------------------------------------------------------------------
# Orientation & Steinberg flip helpers for C_N (N >= 9)
# ---------------------------------------------------------------------------

def edges_N_1based(N):
    return EDGES9_1BASED + [(k, k + 1) for k in range(9, N)]


def bip_tail_bits(N):
    return tuple(1 if (k % 2 == 1) else 0 for k in range(9, N))


def topo_order_N(N, bits):
    edges = edges_N_1based(N)
    indeg = [0] * N
    succ = [[] for _ in range(N)]
    for (a, b), bit in zip(edges, bits):
        u, v = (a - 1, b - 1) if bit == 1 else (b - 1, a - 1)
        succ[u].append(v)
        indeg[v] += 1
    q = deque(sorted(i for i in range(N) if indeg[i] == 0))
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in succ[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(order) == N
    return tuple(order)


def build_E9_flip_tables():
    inc9 = {v: [] for v in range(1, 10)}
    for ek, (a, b) in enumerate(EDGES9_1BASED):
        inc9[a].append((ek, 1))
        inc9[b].append((ek, 0))

    def is_source_or_sink_9(o, v):
        outs = [((o[ek] == want_out)) for ek, want_out in inc9[v]]
        return all(outs) or (not any(outs))

    def flip_9(o, v):
        lst = list(o)
        for ek, _ in inc9[v]:
            lst[ek] ^= 1
        return tuple(lst)

    return inc9, is_source_or_sink_9, flip_9


def tail_restore_sequence(N):
    if N <= 9:
        return ()
    seq = []
    for k in range(11, N + 1, 2):
        seq.append(k)
        seq.append(k - 1)
    if N % 2 == 0 and N >= 10:
        seq.append(N)
    edges = edges_N_1based(N)
    inc = {v: [] for v in range(1, N + 1)}
    for ek, (a, b) in enumerate(edges):
        inc[a].append((ek, 1))
        inc[b].append((ek, 0))
    cur = list(O_BIP_9) + list(bip_tail_bits(N))
    cur[8] ^= 1
    for v in seq:
        assert all(cur[ek] == want for ek, want in inc[v]), (N, v, cur)
        for ek, _ in inc[v]:
            cur[ek] ^= 1
    assert tuple(cur) == O_BIP_9 + bip_tail_bits(N)
    return tuple(seq)


# Precompute E8 pairing inputs
def precomp_root(r):
    c8r = tuple(sum(e8.CARTAN[i][j] * r[j] for j in range(8)) for i in range(8))
    return c8r, r[7]


MATTER_PRE = {ci: [(r, precomp_root(r)) for r in MATTER_COPIES[ci]] for ci in (1, 2, 3, 4)}
ALL240_PRE = [precomp_root(r) for r in RO]


def pair_root(B, c8r, r7):
    return tuple(sum(b[i] * c8r[i] for i in range(8)) - b[8] * r7 for b in B)


def solve_pocket_at_bip(N, k_phi, phis):
    C = cartan_N(N)
    edges = edges_of_C(C)
    adj = adj_of_C(C)
    _, _, _, _, T_bip = bipartite_mats(C)
    A = mat_eval_poly(phis[k_phi], T_bip)
    zb_raw = integer_nullspace_saturated(A)
    B0 = tuple(lll_reduce_zbasis(zb_raw, edges))
    d = len(B0)
    Gram0 = [[fast_form(edges, B0[i], B0[j]) for j in range(d)] for i in range(d)]
    assert symmetric_inertia(Gram0) == (d, 0, 0)
    det0 = int(mat_det_frac(Gram0))
    Gram_inv = inv_mat_frac(Gram0)
    M_num = [[int(Gram_inv[i][j] * det0) for j in range(d)] for i in range(d)]
    assert all(Gram_inv[i][j] * det0 == M_num[i][j] for i in range(d) for j in range(d))
    min_sq, min_vecs = shortest_vectors_exact(Gram0)
    return C, edges, adj, B0, d, Gram0, det0, M_num, min_sq, len(min_vecs)


def xor_rules_for_cuts(os_list):
    const = {b: list({o[b] for o in os_list})[0] for b in range(8) if len({o[b] for o in os_list}) == 1}
    xors = [
        {"bits": [i, j], "xor": list({o[i] ^ o[j] for o in os_list})[0]}
        for i in range(8) for j in range(i + 1, 8)
        if len({o[i] ^ o[j] for o in os_list}) == 1
    ]
    return {"count": len(os_list), "const_bits": const, "pair_xors": xors}


def min_determining_bits(cut_to_val):
    items = list(cut_to_val.items())
    for rlen in range(0, 9):
        subs = []
        for bits in itertools.combinations(range(8), rlen):
            mp = {}
            ok = True
            for o, val in items:
                k = tuple(o[i] for i in bits)
                if k in mp:
                    if mp[k] != val:
                        ok = False
                        break
                else:
                    mp[k] = val
            if ok:
                subs.append(list(bits))
        if subs:
            return {"min_size": rlen, "subsets": subs}
    return None


def verify_tail_invariance(N, k_phi, phis, B0, adj, expected_zero_nodes):
    tail_edges = edges_N_1based(N)
    inc = {v: [] for v in range(1, N + 1)}
    for ek, (a, b) in enumerate(tail_edges):
        inc[a].append((ek, 1))
        inc[b].append((ek, 0))

    def is_src_or_snk(bits, v):
        outs = [bits[ek] == want for ek, want in inc[v]]
        return all(outs) or (not any(outs))

    def flip_node(bits, v):
        lst = list(bits)
        for ek, _ in inc[v]:
            lst[ek] ^= 1
        return tuple(lst)

    def apply_T(order, vec):
        v = vec
        for idx0 in order:
            v = mirror_vec(adj, idx0, v)
        return v

    phi = phis[k_phi]
    deg = len(phi) - 1
    half_k = k_phi // 2 if k_phi % 2 == 0 else None
    ref_bits = O_BIP_9 + bip_tail_bits(N)
    ref_pairs = [pair_root(B0, c8r, r7) for c8r, r7 in ALL240_PRE]

    rng = random.Random(1539 + N)
    reached_tails = set()
    cur_bits = ref_bits
    cur_B = B0
    for _ in range(20):
        for _ in range(35):
            cands = [v for v in range(10, N + 1) if is_src_or_snk(cur_bits, v)]
            assert cands
            v = rng.choice(cands)
            cur_bits = flip_node(cur_bits, v)
            cur_B = tuple(mirror_vec(adj, v - 1, b) for b in cur_B)
            assert cur_bits[:8] == O_BIP_9
        reached_tails.add(cur_bits[8:])
        order = topo_order_N(N, cur_bits)
        for b in cur_B:
            pows = [b]
            for _ in range(max(deg, k_phi)):
                pows.append(apply_T(order, pows[-1]))
            if half_k is not None:
                assert all(pows[half_k][j] + b[j] == 0 for j in range(N))
            assert pows[k_phi] == b
            acc = [0] * N
            for idx_c, coef in enumerate(phi):
                if coef != 0:
                    pw = pows[deg - idx_c]
                    for j in range(N):
                        acc[j] += coef * pw[j]
            assert all(x == 0 for x in acc)
        zn = [j + 1 for j in range(N) if all(b[j] == 0 for b in cur_B)]
        assert zn == list(expected_zero_nodes)
        assert [pair_root(cur_B, c8r, r7) for c8r, r7 in ALL240_PRE] == ref_pairs

    for r in RO:
        vN = r + (0,) * (N - 8)
        for v in range(10, N + 1):
            assert mirror_vec(adj, v - 1, vN) == vN

    return {
        "walks": 20,
        "distinct_tail_orientations_verified": len(reached_tails),
        "all_240_pair_vecs_identical": True,
        "zero_nodes_preserved": list(expected_zero_nodes),
    }


def bfs_256_E9(N, adj, B0, expected_zero_nodes):
    inc9, is_src_snk_9, flip_9 = build_E9_flip_tables()
    restore_seq = tail_restore_sequence(N)
    unrestore_seq = restore_seq[::-1]

    basis_of_o = {O_BIP_9: B0}
    dist_of_o = {O_BIP_9: 0}
    queue = deque([O_BIP_9])
    sv_nontrivial_by_node = {zv: 0 for zv in expected_zero_nodes}

    while queue:
        o = queue.popleft()
        B = basis_of_o[o]
        for v in range(1, 9):
            if is_src_snk_9(o, v):
                o2 = flip_9(o, v)
                if o2 not in basis_of_o:
                    B2 = tuple(mirror_vec(adj, v - 1, b) for b in B)
                    if v in sv_nontrivial_by_node and B2 != B:
                        sv_nontrivial_by_node[v] += 1
                    basis_of_o[o2] = B2
                    dist_of_o[o2] = dist_of_o[o] + 1
                    queue.append(o2)
        # Node 9 (leaf in E9, always source/sink in E9)
        o2 = flip_9(o, 9)
        if o2 not in basis_of_o:
            if N == 9:
                B2 = tuple(mirror_vec(adj, 8, b) for b in B)
                if 9 in sv_nontrivial_by_node and B2 != B:
                    sv_nontrivial_by_node[9] += 1
            else:
                if o[7] == 0:
                    B2 = tuple(mirror_vec(adj, 8, b) for b in B)
                    if 9 in sv_nontrivial_by_node and B2 != B:
                        sv_nontrivial_by_node[9] += 1
                    for tv in restore_seq:
                        B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
                else:
                    B2 = B
                    for tv in unrestore_seq:
                        B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
                    B_pre9 = B2
                    B2 = tuple(mirror_vec(adj, 8, b) for b in B_pre9)
                    if 9 in sv_nontrivial_by_node and B2 != B_pre9:
                        sv_nontrivial_by_node[9] += 1
            basis_of_o[o2] = B2
            dist_of_o[o2] = dist_of_o[o] + 1
            queue.append(o2)

    assert len(basis_of_o) == 256

    # Check ALL 256 cuts for s_v invariance at expected_zero_nodes
    sv_all256_nontrivial = {zv: 0 for zv in expected_zero_nodes}
    for o, B in basis_of_o.items():
        for zv in expected_zero_nodes:
            if zv <= 8 and is_src_snk_9(o, zv):
                B_chk = tuple(mirror_vec(adj, zv - 1, b) for b in B)
                if B_chk != B:
                    sv_all256_nontrivial[zv] += 1
            elif zv >= 10:
                # In bip_tail_bits(N), odd k>=11 is source (k->k-1, k->k+1), even k>=10 is sink (k-1->k, k+1->k)
                B_chk = tuple(mirror_vec(adj, zv - 1, b) for b in B)
                if B_chk != B:
                    sv_all256_nontrivial[zv] += 1

    return basis_of_o, dist_of_o, sv_all256_nontrivial


def analyze_rung_256(label, N, k_phi, expected_zero_nodes, phis, check_tail=True):
    tp = time.time()
    C, edges, adj, B0, d, Gram0, det0, M_num, min_sq, num_shortest = solve_pocket_at_bip(N, k_phi, phis)
    tail_check = verify_tail_invariance(N, k_phi, phis, B0, adj, expected_zero_nodes) if (check_tail and N >= 10) else None
    basis_of_o, dist_of_o, sv_all256 = bfs_256_E9(N, adj, B0, expected_zero_nodes)

    tail_bip = bip_tail_bits(N) if N >= 10 else ()
    phi = phis[k_phi]
    deg = len(phi) - 1
    half_k = k_phi // 2 if k_phi % 2 == 0 else None

    def apply_T(order, vec):
        v = vec
        for idx0 in order:
            v = mirror_vec(adj, idx0, v)
        return v

    def sq_num(p):
        tot = 0
        for i in range(d):
            pi = p[i]
            if pi:
                row = M_num[i]
                tot += pi * sum(row[j] * p[j] for j in range(d))
        return tot

    # Reference T(o_bip)^{-1} on B0 for <T(o), -I> orbit checks
    ord_bip = topo_order_N(N, O_BIP_9 + tail_bip)
    rev_bip = ord_bip[::-1]
    Tinv_cols_0 = [express_in_basis_int(B0, apply_T(rev_bip, b)) for b in B0]
    T_dual_0 = [[Tinv_cols_0[i][j] for j in range(d)] for i in range(d)]

    def apply_mset(M, ms):
        out = Counter()
        for p, c in ms.items():
            out[mat_vec(M, p)] += c
        return out

    def neg_mset(ms):
        return Counter({tuple(-x for x in p): c for p, c in ms.items()})

    zero_nodes_counts = Counter()
    split_shape_counts = Counter()
    labeled_groups_counts = Counter()
    mean_split_counts = Counter()
    torb_counts = Counter()
    dist_vs_torbit_mismatch = 0

    copy_multiset_tuples = set()
    unordered_4copy_multisets = set()
    per_copy_ql_set = set()
    unordered_4copy_ql_set = set()
    per_copy_mean_set = set()
    pooled_ql_lr_ud_set = set()
    all240_proj_vecs = set()
    all240_proj_multisets = set()
    all240_zero_sets = set()
    matter_zero_species_tuples = Counter()

    cuts_by_labeled_groups = defaultdict(list)
    cuts_by_ql = defaultdict(list)
    cuts_by_pooled_ql = defaultdict(list)
    per_cut = {}

    for o in sorted(basis_of_o.keys()):
        B = basis_of_o[o]
        bits = o + tail_bip
        order = topo_order_N(N, bits)
        rev_order = order[::-1]

        # 1. Verify Phi_h(T_N(o))(B) == 0, T_N(o)^k_phi == I, and T_N(o)^{h/2} == -I (if h even)
        for j_b, b in enumerate(B):
            pows = [b]
            for _ in range(max(deg, k_phi)):
                pows.append(apply_T(order, pows[-1]))
            if half_k is not None:
                assert all(pows[half_k][j] + b[j] == 0 for j in range(N))
            assert pows[k_phi] == b
            acc = [0] * N
            for idx_c, coef in enumerate(phi):
                if coef != 0:
                    pw = pows[deg - idx_c]
                    for j in range(N):
                        acc[j] += coef * pw[j]
            assert all(x == 0 for x in acc)
            # Check T(o)^{-1} in moving basis B(o) equals Tinv_cols_0
            got_inv = apply_T(rev_order, b)
            exp_inv = tuple(sum(Tinv_cols_0[j_b][i] * B[i][k] for i in range(d)) for k in range(N))
            assert got_inv == exp_inv

        # 2. Verify Gram(B) == Gram0 and zero_nodes
        for i in range(d):
            for j in range(i, d):
                assert fast_form(edges, B[i], B[j]) == Gram0[i][j]
        zn = tuple(j + 1 for j in range(N) if all(b[j] == 0 for b in B))
        zero_nodes_counts[zn] += 1

        # 3. Copy projections & SM means
        dist_by_copy = {}
        mean_by_copy = {}
        s_msets = {}
        cql = []
        sp_sums = Counter()
        zero_sp_by_copy = []
        for ci in (1, 2, 3, 4):
            sq_cnt = Counter()
            p_vecs = []
            tot = 0
            qsum = lsum = 0
            z_sp = []
            for r, (c8r, r7) in MATTER_PRE[ci]:
                p = pair_root(B, c8r, r7)
                p_vecs.append(p)
                sn = sq_num(p)
                tot += sn
                sq_cnt[sn] += 1
                sp = MEMBER_OF(r)
                sp_sums[sp] += sn
                if sn == 0:
                    z_sp.append(sp)
                if sp in QUARKS:
                    qsum += sn
                else:
                    lsum += sn
            s_msets[ci] = Counter(p_vecs)
            dist_by_copy[ci] = tuple(sorted(sq_cnt.items()))
            mean_by_copy[ci] = tot
            cql.append((fr(F(qsum, 12 * det0)), fr(F(lsum, 4 * det0))))
            zero_sp_by_copy.append(tuple(sorted(z_sp)))

        d_groups = defaultdict(list)
        m_groups = defaultdict(list)
        for ci in (1, 2, 3, 4):
            d_groups[dist_by_copy[ci]].append(ci)
            m_groups[mean_by_copy[ci]].append(ci)
        groups_tup = tuple(sorted(tuple(v) for v in d_groups.values()))
        m_groups_tup = tuple(sorted(tuple(v) for v in m_groups.values()))
        split_str = " + ".join(str(x) for x in sorted((len(g) for g in groups_tup), reverse=True))
        m_split_str = " + ".join(str(x) for x in sorted((len(g) for g in m_groups_tup), reverse=True))
        split_shape_counts[split_str] += 1
        labeled_groups_counts[(split_str, groups_tup)] += 1
        mean_split_counts[(m_split_str, m_groups_tup)] += 1
        cuts_by_labeled_groups[(split_str, groups_tup)].append(o)
        cuts_by_ql[tuple(cql)].append(o)

        # <T(o), -I> orbit partition on s_1..s_4
        key_to_copies = defaultdict(list)
        for ci in (1, 2, 3, 4):
            orb_keys = set()
            cur = s_msets[ci]
            for _ in range(k_phi):
                orb_keys.add(frozenset(cur.items()))
                orb_keys.add(frozenset(neg_mset(cur).items()))
                cur = apply_mset(T_dual_0, cur)
            assert cur == s_msets[ci]
            key_to_copies[frozenset(orb_keys)].append(ci)
        torb_tup = tuple(sorted(tuple(v) for v in key_to_copies.values()))
        torb_str = " + ".join(str(x) for x in sorted((len(g) for g in torb_tup), reverse=True))
        torb_counts[(torb_str, torb_tup)] += 1
        if torb_tup != groups_tup:
            dist_vs_torbit_mismatch += 1

        copy_multiset_tuples.add(tuple(dist_by_copy[ci] for ci in (1, 2, 3, 4)))
        unordered_4copy_multisets.add(tuple(sorted(dist_by_copy[ci] for ci in (1, 2, 3, 4))))
        per_copy_ql_set.add(tuple(cql))
        unordered_4copy_ql_set.add(tuple(sorted(cql)))
        per_copy_mean_set.add(tuple(fr(F(mean_by_copy[ci], 16 * det0)) for ci in (1, 2, 3, 4)))

        q_m = fr(F(sum(sp_sums[s] for s in ("u", "d", "u^c", "d^c")), 48 * det0))
        l_m = fr(F(sum(sp_sums[s] for s in ("nu", "e", "e^c", "nu^c")), 16 * det0))
        L_m = fr(F(sum(sp_sums[s] for s in ("u", "d", "nu", "e")), 32 * det0))
        R_m = fr(F(sum(sp_sums[s] for s in ("u^c", "d^c", "e^c", "nu^c")), 32 * det0))
        u_m = fr(F(sum(sp_sums[s] for s in ("u", "u^c", "nu", "nu^c")), 32 * det0))
        d_m = fr(F(sum(sp_sums[s] for s in ("d", "d^c", "e", "e^c")), 32 * det0))
        pooled_tup = (q_m, l_m, L_m, R_m, u_m, d_m)
        pooled_ql_lr_ud_set.add(pooled_tup)
        cuts_by_pooled_ql[pooled_tup].append(o)
        z_sp_tup = tuple(zero_sp_by_copy)
        matter_zero_species_tuples[z_sp_tup] += 1

        # 4. All 240 roots
        all_sqs = tuple(sq_num(pair_root(B, c8r, r7)) for c8r, r7 in ALL240_PRE)
        all240_proj_vecs.add(all_sqs)
        all240_proj_multisets.add(tuple(sorted(Counter(all_sqs).items())))
        z240_set = tuple(i for i, v in enumerate(all_sqs) if v == 0)
        all240_zero_sets.add(z240_set)

        per_cut[o] = {
            "split_str": split_str,
            "groups": groups_tup,
            "m_split_str": m_split_str,
            "m_groups": m_groups_tup,
            "zero_sp_by_copy": z_sp_tup,
            "z240_set": z240_set,
            "all_sqs": all_sqs,
            "cql": tuple(cql),
            "pooled": pooled_tup,
        }

    elapsed = round(time.time() - tp, 3)
    print(f"[{label}] 256/256 E9 cuts verified in {elapsed}s | det={det0} min_sq={min_sq} | "
          f"zn={dict(zero_nodes_counts)} | sv_nz={sv_all256} | "
          f"splits={dict(split_shape_counts)} | labeled={dict(labeled_groups_counts)} | "
          f"240_vecs={len(all240_proj_vecs)} msets={len(all240_proj_multisets)} z_sets={len(all240_zero_sets)} | "
          f"cql_vars={len(per_copy_ql_set)} pooled_vars={len(pooled_ql_lr_ud_set)}")

    ex_4copy = [
        [{fr(F(k, det0)): cnt for k, cnt in d_items} for d_items in ci_dist]
        for ci_dist in sorted(unordered_4copy_multisets)
    ]
    ex_240 = [
        {fr(F(k, det0)): cnt for k, cnt in ms_items}
        for ms_items in sorted(all240_proj_multisets)
    ]

    summary = {
        "label": label,
        "N": N,
        "total_cuts_2_pow_N_minus_1": 2 ** (N - 1),
        "k_phi": k_phi,
        "dim": d,
        "det_Gram": det0,
        "min_sq": min_sq,
        "num_shortest": num_shortest,
        "tail_invariance_check": tail_check,
        "e9_cuts_verified": len(basis_of_o),
        "max_e9_flip_dist": max(dist_of_o.values()),
        "sv_all256_nontrivial_by_node": sv_all256,
        "zero_nodes_counts": {str(list(k)): v for k, v in zero_nodes_counts.items()},
        "split_shape_counts": dict(split_shape_counts),
        "labeled_groups_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(labeled_groups_counts.items(), key=lambda x: (-x[1], x[0]))},
        "mean_split_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(mean_split_counts.items(), key=lambda x: (-x[1], x[0]))},
        "torb_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(torb_counts.items(), key=lambda x: (-x[1], x[0]))},
        "dist_vs_torbit_mismatch": dist_vs_torbit_mismatch,
        "labeled_groups_bit_rules": {
            f"{sp} {grps}": xor_rules_for_cuts(os_list)
            for (sp, grps), os_list in sorted(cuts_by_labeled_groups.items(), key=lambda x: (-len(x[1]), x[0]))
        },
        "distinct_ordered_4copy_multiset_tuples": len(copy_multiset_tuples),
        "distinct_unordered_4copy_multiset_tuples": len(unordered_4copy_multisets),
        "unordered_4copy_multisets_examples": ex_4copy,
        "per_copy_mean_variants": [list(x) for x in sorted(per_copy_mean_set)],
        "distinct_ordered_per_copy_ql": len(per_copy_ql_set),
        "ordered_per_copy_ql_variants": [[list(x) for x in tup] for tup in sorted(per_copy_ql_set)],
        "ql_bit_rules": [
            {"per_copy_ql": [list(x) for x in ql], **xor_rules_for_cuts(os_list)}
            for ql, os_list in sorted(cuts_by_ql.items(), key=lambda x: (-len(x[1]), x[0]))
        ],
        "distinct_unordered_per_copy_ql": len(unordered_4copy_ql_set),
        "distinct_pooled_ql_lr_ud": len(pooled_ql_lr_ud_set),
        "pooled_ql_lr_ud_variants": [list(x) for x in sorted(pooled_ql_lr_ud_set)],
        "pooled_ql_bit_rules": [
            {"pooled": list(pl), **xor_rules_for_cuts(os_list)}
            for pl, os_list in sorted(cuts_by_pooled_ql.items(), key=lambda x: (-len(x[1]), x[0]))
        ],
        "distinct_240_root_proj_vectors": len(all240_proj_vecs),
        "distinct_240_root_proj_multisets": len(all240_proj_multisets),
        "all240_proj_multisets_examples": ex_240,
        "distinct_240_zero_sets": len(all240_zero_sets),
        "distinct_matter_zero_species_tuples": len(matter_zero_species_tuples),
        "matter_zero_species_tuples": {str([list(x) for x in k]): v for k, v in sorted(matter_zero_species_tuples.items(), key=lambda kv: (-kv[1], kv[0]))},
        "min_det_bits_labeled_groups": min_determining_bits({o: per_cut[o]["groups"] for o in per_cut}),
        "min_det_bits_cql": min_determining_bits({o: per_cut[o]["cql"] for o in per_cut}),
        "min_det_bits_pooled_ql": min_determining_bits({o: per_cut[o]["pooled"] for o in per_cut}),
        "min_det_bits_matter_zero_species": min_determining_bits({o: per_cut[o]["zero_sp_by_copy"] for o in per_cut}),
        "elapsed_sec": elapsed,
    }
    return summary, per_cut


# ---------------------------------------------------------------------------
# PART 1: E9_Phi5 across all 256 cuts of E_9
# ---------------------------------------------------------------------------

def run_part1(phis):
    print("=== PART 1: Complete 5-rung ladder all-cut audit with E9_Phi5 (256 cuts) ===")
    summary, per_cut = analyze_rung_256("E9_Phi5", 9, 5, [5], phis, check_tail=False)
    print(f"  [E9_Phi5] zero_species_tuples ({summary['distinct_matter_zero_species_tuples']}): "
          f"{list(summary['matter_zero_species_tuples'].items())[:6]}")
    print(f"  [E9_Phi5] per_copy_mean_variants: {summary['per_copy_mean_variants']}")
    print(f"  [E9_Phi5] ordered_per_copy_ql_variants ({summary['distinct_ordered_per_copy_ql']}): "
          f"{summary['ordered_per_copy_ql_variants']}")
    print(f"  [E9_Phi5] pooled_ql_lr_ud_variants ({summary['distinct_pooled_ql_lr_ud']}): "
          f"{summary['pooled_ql_lr_ud_variants']}")
    print(f"  [E9_Phi5] min_det_bits: groups={summary['min_det_bits_labeled_groups']}, "
          f"cql={summary['min_det_bits_cql']}, pooled={summary['min_det_bits_pooled_ql']}, "
          f"zero_sp={summary['min_det_bits_matter_zero_species']}")
    return summary


# ---------------------------------------------------------------------------
# PART 2: Periodic repeats E21_Phi8 & E30_Phi12 vs E13_Phi8 & E18_Phi12
# ---------------------------------------------------------------------------

def compare_pair_entry_for_entry(name_a, cut_a, name_b, cut_b):
    assert set(cut_a.keys()) == set(cut_b.keys())
    os_sorted = sorted(cut_a.keys())
    same_split = all(cut_a[o]["split_str"] == cut_b[o]["split_str"] for o in os_sorted)
    same_groups = all(cut_a[o]["groups"] == cut_b[o]["groups"] for o in os_sorted)
    same_m_groups = all(cut_a[o]["m_groups"] == cut_b[o]["m_groups"] for o in os_sorted)
    same_zero_sp = all(cut_a[o]["zero_sp_by_copy"] == cut_b[o]["zero_sp_by_copy"] for o in os_sorted)
    same_z240_set = all(cut_a[o]["z240_set"] == cut_b[o]["z240_set"] for o in os_sorted)

    # Check if 240-root vector equality classes coincide across all 256 cuts
    map_a = defaultdict(list)
    map_b = defaultdict(list)
    for o in os_sorted:
        map_a[cut_a[o]["all_sqs"]].append(o)
        map_b[cut_b[o]["all_sqs"]].append(o)
    part_a = sorted(tuple(v) for v in map_a.values())
    part_b = sorted(tuple(v) for v in map_b.values())
    same_240_vec_partition = (part_a == part_b)

    # Check if per-copy ql equivalence classes and pooled ql equivalence classes coincide
    cql_a = defaultdict(list)
    cql_b = defaultdict(list)
    pql_a = defaultdict(list)
    pql_b = defaultdict(list)
    for o in os_sorted:
        cql_a[cut_a[o]["cql"]].append(o)
        cql_b[cut_b[o]["cql"]].append(o)
        pql_a[cut_a[o]["pooled"]].append(o)
        pql_b[cut_b[o]["pooled"]].append(o)
    same_cql_partition = (sorted(tuple(v) for v in cql_a.values()) == sorted(tuple(v) for v in cql_b.values()))
    same_pooled_partition = (sorted(tuple(v) for v in pql_a.values()) == sorted(tuple(v) for v in pql_b.values()))

    res = {
        "pair": f"{name_a} vs {name_b}",
        "cuts_compared": len(os_sorted),
        "entry_for_entry_same_split_str": same_split,
        "entry_for_entry_same_labeled_groups": same_groups,
        "entry_for_entry_same_mean_groups": same_m_groups,
        "entry_for_entry_same_matter_zero_species": same_zero_sp,
        "entry_for_entry_same_240_zero_set": same_z240_set,
        "same_240_vec_equivalence_partition": same_240_vec_partition,
        "same_per_copy_ql_partition": same_cql_partition,
        "same_pooled_ql_partition": same_pooled_partition,
    }
    print(f"  [Compare {name_a} vs {name_b}] split={same_split}, groups={same_groups}, "
          f"m_groups={same_m_groups}, zero_sp={same_zero_sp}, z240_set={same_z240_set}, "
          f"240_vec_part={same_240_vec_partition}, cql_part={same_cql_partition}, pooled_part={same_pooled_partition}")
    return res


def run_part2(phis):
    print("\n=== PART 2: Periodic repeats E21_Phi8 (2^{20}) & E30_Phi12 (2^{29}) vs E13_Phi8 & E18_Phi12 ===")
    s13, c13 = analyze_rung_256("E13_Phi8", 13, 8, [6], phis, check_tail=True)
    s21, c21 = analyze_rung_256("E21_Phi8", 21, 8, [6, 14], phis, check_tail=True)
    cmp_8 = compare_pair_entry_for_entry("E13_Phi8", c13, "E21_Phi8", c21)

    s18, c18 = analyze_rung_256("E18_Phi12", 18, 12, [7], phis, check_tail=True)
    s30, c30 = analyze_rung_256("E30_Phi12", 30, 12, [7, 19], phis, check_tail=True)
    cmp_12 = compare_pair_entry_for_entry("E18_Phi12", c18, "E30_Phi12", c30)

    return {
        "E13_Phi8": s13,
        "E21_Phi8": s21,
        "compare_E13_vs_E21": cmp_8,
        "E18_Phi12": s18,
        "E30_Phi12": s30,
        "compare_E18_vs_E30": cmp_12,
    }


# ---------------------------------------------------------------------------
# PART 3: All 256 E_9 cuts of E_{61}'s 10D double pocket (V_8 (+) V_{18})
# ---------------------------------------------------------------------------

def run_part3(phis):
    print("\n=== PART 3: All 256 E_9 cuts of E_{61}'s 10D double pocket (Phi_8 + Phi_{18}) ===")
    tp = time.time()
    N = 61
    C61 = cartan_N(N)
    edges61 = edges_of_C(C61)
    adj61 = adj_of_C(C61)
    _, _, _, _, T61 = bipartite_mats(C61)

    T3 = mat_pow(T61, 3)
    T4 = mat_mul(T3, T61)
    T6 = mat_mul(T3, T3)
    A_phi8 = [[T4[i][j] + (1 if i == j else 0) for j in range(N)] for i in range(N)]
    A_phi18 = [[T6[i][j] - T3[i][j] + (1 if i == j else 0) for j in range(N)] for i in range(N)]
    assert A_phi8 == mat_eval_poly(phis[8], T61)
    assert A_phi18 == mat_eval_poly(phis[18], T61)

    B8_0 = tuple(lll_reduce_zbasis(integer_nullspace_saturated(A_phi8), edges61))
    B18_0 = tuple(lll_reduce_zbasis(integer_nullspace_saturated(A_phi18), edges61))
    assert len(B8_0) == 4 and len(B18_0) == 6

    G8_0 = [[fast_form(edges61, B8_0[i], B8_0[j]) for j in range(4)] for i in range(4)]
    G18_0 = [[fast_form(edges61, B18_0[i], B18_0[j]) for j in range(6)] for i in range(6)]
    det8 = int(mat_det_frac(G8_0))
    det18 = int(mat_det_frac(G18_0))
    assert det8 == 64516 and det18 == 3054243
    assert math.gcd(det8, det18) == 1
    det10 = det8 * det18

    G8_inv = inv_mat_frac(G8_0)
    G18_inv = inv_mat_frac(G18_0)
    M8_num = [[int(G8_inv[i][j] * det8) for j in range(4)] for i in range(4)]
    M18_num = [[int(G18_inv[i][j] * det18) for j in range(6)] for i in range(6)]
    assert all(G8_inv[i][j] * det8 == M8_num[i][j] for i in range(4) for j in range(4))
    assert all(G18_inv[i][j] * det18 == M18_num[i][j] for i in range(6) for j in range(6))

    zn8_expected = [6, 14, 22, 30, 38, 46, 54]
    zn18_expected = [8, 26, 44]

    # Verify Tail-Invariance Theorem for E_{61} (both V_8 and V_{18})
    for r in RO:
        v61 = r + (0,) * (N - 8)
        for v in range(10, N + 1):
            assert mirror_vec(adj61, v - 1, v61) == v61

    tail_edges = edges_N_1based(N)
    inc61 = {v: [] for v in range(1, N + 1)}
    for ek, (a, b) in enumerate(tail_edges):
        inc61[a].append((ek, 1))
        inc61[b].append((ek, 0))

    def is_src_snk_61(bits, v):
        outs = [bits[ek] == want for ek, want in inc61[v]]
        return all(outs) or (not any(outs))

    def flip_61(bits, v):
        lst = list(bits)
        for ek, _ in inc61[v]:
            lst[ek] ^= 1
        return tuple(lst)

    def apply_T61(order, vec):
        v = vec
        for idx0 in order:
            v = mirror_vec(adj61, idx0, v)
        return v

    tail_bip = bip_tail_bits(N)
    ref_bits = O_BIP_9 + tail_bip
    ref_p8 = [pair_root(B8_0, c8r, r7) for c8r, r7 in ALL240_PRE]
    ref_p18 = [pair_root(B18_0, c8r, r7) for c8r, r7 in ALL240_PRE]

    rng = random.Random(153961)
    cur_bits = ref_bits
    cur_B8 = B8_0
    cur_B18 = B18_0
    tail_walks = set()
    for _ in range(10):
        for _ in range(80):
            cands = [v for v in range(10, N + 1) if is_src_snk_61(cur_bits, v)]
            v = rng.choice(cands)
            cur_bits = flip_61(cur_bits, v)
            cur_B8 = tuple(mirror_vec(adj61, v - 1, b) for b in cur_B8)
            cur_B18 = tuple(mirror_vec(adj61, v - 1, b) for b in cur_B18)
            assert cur_bits[:8] == O_BIP_9
        tail_walks.add(cur_bits[8:])
        assert [pair_root(cur_B8, c8r, r7) for c8r, r7 in ALL240_PRE] == ref_p8
        assert [pair_root(cur_B18, c8r, r7) for c8r, r7 in ALL240_PRE] == ref_p18
        assert all(fast_form(edges61, b8, b18) == 0 for b8 in cur_B8 for b18 in cur_B18)

    # Simultaneous 256-cut E9 BFS for B8 and B18
    inc9, is_src_snk_9, flip_9 = build_E9_flip_tables()
    restore_seq = tail_restore_sequence(N)
    unrestore_seq = restore_seq[::-1]

    b8_of_o = {O_BIP_9: B8_0}
    b18_of_o = {O_BIP_9: B18_0}
    dist_of_o = {O_BIP_9: 0}
    queue = deque([O_BIP_9])

    while queue:
        o = queue.popleft()
        B8 = b8_of_o[o]
        B18 = b18_of_o[o]
        for v in range(1, 9):
            if is_src_snk_9(o, v):
                o2 = flip_9(o, v)
                if o2 not in b8_of_o:
                    b8_of_o[o2] = tuple(mirror_vec(adj61, v - 1, b) for b in B8)
                    b18_of_o[o2] = tuple(mirror_vec(adj61, v - 1, b) for b in B18)
                    dist_of_o[o2] = dist_of_o[o] + 1
                    queue.append(o2)
        o2 = flip_9(o, 9)
        if o2 not in b8_of_o:
            if o[7] == 0:
                B8_2 = tuple(mirror_vec(adj61, 8, b) for b in B8)
                B18_2 = tuple(mirror_vec(adj61, 8, b) for b in B18)
                for tv in restore_seq:
                    B8_2 = tuple(mirror_vec(adj61, tv - 1, b) for b in B8_2)
                    B18_2 = tuple(mirror_vec(adj61, tv - 1, b) for b in B18_2)
            else:
                B8_2 = B8
                B18_2 = B18
                for tv in unrestore_seq:
                    B8_2 = tuple(mirror_vec(adj61, tv - 1, b) for b in B8_2)
                    B18_2 = tuple(mirror_vec(adj61, tv - 1, b) for b in B18_2)
                B8_2 = tuple(mirror_vec(adj61, 8, b) for b in B8_2)
                B18_2 = tuple(mirror_vec(adj61, 8, b) for b in B18_2)
            b8_of_o[o2] = B8_2
            b18_of_o[o2] = B18_2
            dist_of_o[o2] = dist_of_o[o] + 1
            queue.append(o2)

    assert len(b8_of_o) == 256 and len(b18_of_o) == 256

    def sq_num_d(p, M_num, d):
        tot = 0
        for i in range(d):
            pi = p[i]
            if pi:
                row = M_num[i]
                tot += pi * sum(row[j] * p[j] for j in range(d))
        return tot

    orth_failures = 0
    zn8_counts = Counter()
    zn18_counts = Counter()

    splits8_counts = Counter()
    splits18_counts = Counter()
    splits10_counts = Counter()
    labeled10_counts = Counter()
    mean_splits10_counts = Counter()
    joint_8_18_10_counts = Counter()

    cuts_by_labeled10 = defaultdict(list)
    cuts_by_mean10 = defaultdict(list)
    cuts_by_pooled10 = defaultdict(list)
    cuts_by_cql10 = defaultdict(list)

    unordered_4copy_msets_10 = set()
    ordered_4copy_msets_10 = set()
    per_copy_ql_10 = set()
    pooled_ql_10 = set()
    per_copy_means_10 = set()

    all240_vecs_10 = set()
    all240_msets_10 = set()
    all240_zsets_10 = set()
    all240_vecs_8 = set()
    all240_vecs_18 = set()
    matter_z_counts_10 = Counter()
    matter_zero_species_10 = Counter()

    for o in sorted(b8_of_o.keys()):
        B8 = b8_of_o[o]
        B18 = b18_of_o[o]
        order = topo_order_N(N, o + tail_bip)

        # Verify Phi_8(T61(o))(B8) == 0 & T61^4 == -I, Phi_18(T61(o))(B18) == 0 & T61^9 == -I
        for b in B8:
            v1 = apply_T61(order, b)
            v2 = apply_T61(order, v1)
            v3 = apply_T61(order, v2)
            v4 = apply_T61(order, v3)
            assert all(v4[j] + b[j] == 0 for j in range(N))
        for b in B18:
            pows = [b]
            for _ in range(9):
                pows.append(apply_T61(order, pows[-1]))
            assert all(pows[9][j] + b[j] == 0 for j in range(N))
            assert all(pows[6][j] - pows[3][j] + b[j] == 0 for j in range(N))

        # Verify V_8(o) perp V_{18}(o) under C_{61}, plus Grams
        for b8 in B8:
            for b18 in B18:
                if fast_form(edges61, b8, b18) != 0:
                    orth_failures += 1
        for i in range(4):
            for j in range(i, 4):
                assert fast_form(edges61, B8[i], B8[j]) == G8_0[i][j]
        for i in range(6):
            for j in range(i, 6):
                assert fast_form(edges61, B18[i], B18[j]) == G18_0[i][j]

        zn8 = tuple(j + 1 for j in range(N) if all(b[j] == 0 for b in B8))
        zn18 = tuple(j + 1 for j in range(N) if all(b[j] == 0 for b in B18))
        zn8_counts[zn8] += 1
        zn18_counts[zn18] += 1

        # Copy distributions on V8, V18, and V10 = V8 (+) V18
        dist8 = {}
        dist18 = {}
        dist10 = {}
        mean10 = {}
        cql10 = []
        sp_sums10 = Counter()
        z_sp10 = []
        z_cnt10 = 0

        for ci in (1, 2, 3, 4):
            c8_cnt = Counter()
            c18_cnt = Counter()
            c10_cnt = Counter()
            tot10 = 0
            qsum10 = lsum10 = 0
            z_here = []
            for r, (c8r, r7) in MATTER_PRE[ci]:
                s8 = sq_num_d(pair_root(B8, c8r, r7), M8_num, 4)
                s18 = sq_num_d(pair_root(B18, c8r, r7), M18_num, 6)
                s10 = s8 * det18 + s18 * det8
                c8_cnt[s8] += 1
                c18_cnt[s18] += 1
                c10_cnt[s10] += 1
                tot10 += s10
                sp = MEMBER_OF(r)
                sp_sums10[sp] += s10
                if s10 == 0:
                    z_cnt10 += 1
                    z_here.append(sp)
                if sp in QUARKS:
                    qsum10 += s10
                else:
                    lsum10 += s10
            dist8[ci] = tuple(sorted(c8_cnt.items()))
            dist18[ci] = tuple(sorted(c18_cnt.items()))
            dist10[ci] = tuple(sorted(c10_cnt.items()))
            mean10[ci] = tot10
            cql10.append((fr(F(qsum10, 12 * det10)), fr(F(lsum10, 4 * det10))))
            z_sp10.append(tuple(sorted(z_here)))

        def group_partition(d_map):
            g = defaultdict(list)
            for ci in (1, 2, 3, 4):
                g[d_map[ci]].append(ci)
            gt = tuple(sorted(tuple(v) for v in g.values()))
            ss = " + ".join(str(x) for x in sorted((len(x) for x in gt), reverse=True))
            return ss, gt

        sp8, gt8 = group_partition(dist8)
        sp18, gt18 = group_partition(dist18)
        sp10, gt10 = group_partition(dist10)
        msp10, mgt10 = group_partition(mean10)

        splits8_counts[(sp8, gt8)] += 1
        splits18_counts[(sp18, gt18)] += 1
        splits10_counts[sp10] += 1
        labeled10_counts[(sp10, gt10)] += 1
        mean_splits10_counts[(msp10, mgt10)] += 1
        joint_8_18_10_counts[((sp8, gt8), (sp18, gt18), (sp10, gt10), (msp10, mgt10))] += 1

        cuts_by_labeled10[(sp10, gt10)].append(o)
        cuts_by_mean10[(msp10, mgt10)].append(o)
        cuts_by_cql10[tuple(cql10)].append(o)

        ordered_4copy_msets_10.add(tuple(dist10[ci] for ci in (1, 2, 3, 4)))
        unordered_4copy_msets_10.add(tuple(sorted(dist10[ci] for ci in (1, 2, 3, 4))))
        per_copy_ql_10.add(tuple(cql10))
        per_copy_means_10.add(tuple(fr(F(mean10[ci], 16 * det10)) for ci in (1, 2, 3, 4)))

        q_m = fr(F(sum(sp_sums10[s] for s in ("u", "d", "u^c", "d^c")), 48 * det10))
        l_m = fr(F(sum(sp_sums10[s] for s in ("nu", "e", "e^c", "nu^c")), 16 * det10))
        L_m = fr(F(sum(sp_sums10[s] for s in ("u", "d", "nu", "e")), 32 * det10))
        R_m = fr(F(sum(sp_sums10[s] for s in ("u^c", "d^c", "e^c", "nu^c")), 32 * det10))
        u_m = fr(F(sum(sp_sums10[s] for s in ("u", "u^c", "nu", "nu^c")), 32 * det10))
        d_m = fr(F(sum(sp_sums10[s] for s in ("d", "d^c", "e", "e^c")), 32 * det10))
        pl = (q_m, l_m, L_m, R_m, u_m, d_m)
        pooled_ql_10.add(pl)
        cuts_by_pooled10[pl].append(o)

        matter_z_counts_10[z_cnt10] += 1
        matter_zero_species_10[tuple(z_sp10)] += 1

        # 240 roots
        v8_all = []
        v18_all = []
        v10_all = []
        for c8r, r7 in ALL240_PRE:
            s8 = sq_num_d(pair_root(B8, c8r, r7), M8_num, 4)
            s18 = sq_num_d(pair_root(B18, c8r, r7), M18_num, 6)
            v8_all.append(s8)
            v18_all.append(s18)
            v10_all.append(s8 * det18 + s18 * det8)
        all240_vecs_8.add(tuple(v8_all))
        all240_vecs_18.add(tuple(v18_all))
        t10 = tuple(v10_all)
        all240_vecs_10.add(t10)
        all240_msets_10.add(tuple(sorted(Counter(t10).items())))
        all240_zsets_10.add(tuple(i for i, v in enumerate(t10) if v == 0))

    assert orth_failures == 0
    elapsed = round(time.time() - tp, 3)

    print(f"[E61_10D] 256/256 E9 cuts verified in {elapsed}s | orth_failures={orth_failures}")
    print(f"  zn8={dict(zn8_counts)} | zn18={dict(zn18_counts)}")
    print(f"  V8 splits: {dict(splits8_counts)}")
    print(f"  V18 splits: {dict(splits18_counts)}")
    print(f"  10D multiset split_shapes: {dict(splits10_counts)}")
    print(f"  10D multiset labeled: {dict(labeled10_counts)}")
    print(f"  10D mean splits: {dict(mean_splits10_counts)}")
    print(f"  10D 240_vecs={len(all240_vecs_10)} (V8:{len(all240_vecs_8)}, V18:{len(all240_vecs_18)}), "
          f"240_msets={len(all240_msets_10)}, z_sets={len(all240_zsets_10)}, matter_zeros={dict(matter_z_counts_10)}")
    print(f"  10D per_copy_means={sorted(per_copy_means_10)}")
    print(f"  10D pooled_ql_lr_ud ({len(pooled_ql_10)}): {sorted(pooled_ql_10)}")

    ex_4copy_10 = [
        [{fr(F(k, det10)): cnt for k, cnt in d_items} for d_items in ci_dist]
        for ci_dist in sorted(unordered_4copy_msets_10)
    ]

    return {
        "N": N,
        "det8": det8,
        "det18": det18,
        "det10": det10,
        "tail_walks_verified": len(tail_walks),
        "e9_cuts_verified": 256,
        "max_e9_flip_dist": max(dist_of_o.values()),
        "orth_failures_across_256": orth_failures,
        "zn8_counts": {str(list(k)): v for k, v in zn8_counts.items()},
        "zn18_counts": {str(list(k)): v for k, v in zn18_counts.items()},
        "V8_splits": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(splits8_counts.items(), key=lambda x: (-x[1], x[0]))},
        "V18_splits": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(splits18_counts.items(), key=lambda x: (-x[1], x[0]))},
        "10D_multiset_split_shapes": dict(splits10_counts),
        "10D_multiset_labeled": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(labeled10_counts.items(), key=lambda x: (-x[1], x[0]))},
        "10D_multiset_bit_rules": {
            f"{sp} {grps}": xor_rules_for_cuts(os_list)
            for (sp, grps), os_list in sorted(cuts_by_labeled10.items(), key=lambda x: (-len(x[1]), x[0]))
        },
        "10D_mean_splits": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(mean_splits10_counts.items(), key=lambda x: (-x[1], x[0]))},
        "10D_mean_bit_rules": {
            f"{sp} {grps}": xor_rules_for_cuts(os_list)
            for (sp, grps), os_list in sorted(cuts_by_mean10.items(), key=lambda x: (-len(x[1]), x[0]))
        },
        "joint_V8_V18_V10_mean_counts": [
            {
                "V8": f"{k[0][0]} {k[0][1]}",
                "V18": f"{k[1][0]} {k[1][1]}",
                "V10_mset": f"{k[2][0]} {k[2][1]}",
                "V10_mean": f"{k[3][0]} {k[3][1]}",
                "count": cnt,
            }
            for k, cnt in sorted(joint_8_18_10_counts.items(), key=lambda x: (-x[1], x[0]))
        ],
        "distinct_ordered_4copy_msets_10": len(ordered_4copy_msets_10),
        "distinct_unordered_4copy_msets_10": len(unordered_4copy_msets_10),
        "unordered_4copy_msets_10_examples": ex_4copy_10,
        "per_copy_mean_variants_10": [list(x) for x in sorted(per_copy_means_10)],
        "distinct_per_copy_ql_10": len(per_copy_ql_10),
        "per_copy_ql_variants_10": [[list(x) for x in tup] for tup in sorted(per_copy_ql_10)],
        "ql_bit_rules_10": [
            {"per_copy_ql": [list(x) for x in ql], **xor_rules_for_cuts(os_list)}
            for ql, os_list in sorted(cuts_by_cql10.items(), key=lambda x: (-len(x[1]), x[0]))
        ],
        "distinct_pooled_ql_10": len(pooled_ql_10),
        "pooled_ql_variants_10": [list(x) for x in sorted(pooled_ql_10)],
        "pooled_ql_bit_rules_10": [
            {"pooled": list(pl), **xor_rules_for_cuts(os_list)}
            for pl, os_list in sorted(cuts_by_pooled10.items(), key=lambda x: (-len(x[1]), x[0]))
        ],
        "distinct_240_root_proj_vectors_10": len(all240_vecs_10),
        "distinct_240_root_proj_vectors_8": len(all240_vecs_8),
        "distinct_240_root_proj_vectors_18": len(all240_vecs_18),
        "distinct_240_root_proj_multisets_10": len(all240_msets_10),
        "distinct_240_zero_sets_10": len(all240_zsets_10),
        "matter_zero_counts_10": dict(matter_z_counts_10),
        "matter_zero_species_10": {str([list(x) for x in k]): v for k, v in sorted(matter_zero_species_10.items(), key=lambda kv: (-kv[1], kv[0]))},
        "elapsed_sec": elapsed,
    }


def main():
    os.makedirs("<local-path>", exist_ok=True)
    phis = cyclotomic_polys(18)
    p1 = run_part1(phis)
    p2 = run_part2(phis)
    p3 = run_part3(phis)
    total_sec = round(time.time() - t_start, 4)
    print(f"\nTotal runtime: {total_sec}s")
    results = {
        "runtime_sec": total_sec,
        "part1_e9_phi5_all_cuts": p1,
        "part2_periodic_repeats_vs_base": p2,
        "part3_e61_double_pocket_all_cuts": p3,
    }
    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)


if __name__ == "__main__":
    main()
