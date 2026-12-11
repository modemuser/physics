"""Run 1534 (Wave 11):
Part 1: Exact all-cut invariance across ALL 2^{N-1} cuts of E18_Phi12 (131,072),
        E25_Phi18 (16,777,216), and E38_Phi30 (137,438,953,472) via Tail-Invariance
        Theorem + 256-cut Steinberg source/sink BFS on E_9.
Part 2: Correlation of E13_Phi8's 20 zero-projection species triples with the 256-cut
        Z_GUT (o_2 == o_3) and half-day weakpair (a, b, c) invariants (EDGES9 bits).
Part 3: First double pocket E_{61} (Phi_8 4D + Phi_{18} 6D = 10D): mutual orthogonality,
        Gram determinants, saturation index, and exact projections on 240 roots & C_1..C_4.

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

# Exact EDGES9 convention of sims/run1529/run.py (1-based nodes 1..9)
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
    """Exact Z-basis of ker(A) intersect Z^n via rational RREF + pure-int unimodular saturation."""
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


def sublattice_index_in_Z(vecs):
    """Given d linearly independent integer vectors in Z^n, return the index [sat(span(vecs)) : Z*vecs]
    via upper-triangular Hermite-like integer column reduction on the n x d matrix."""
    d = len(vecs)
    n = len(vecs[0])
    W = [[vecs[j][i] for j in range(d)] for i in range(n)]
    r = 0
    piv_prod = 1
    for c in range(d):
        while True:
            nz = [i for i in range(r, n) if W[i][c] != 0]
            assert nz
            p = min(nz, key=lambda i: abs(W[i][c]))
            if p != r:
                W[r], W[p] = W[p], W[r]
            if W[r][c] < 0:
                W[r] = [-x for x in W[r]]
            piv = W[r][c]
            for i in range(r + 1, n):
                if W[i][c] != 0:
                    q = W[i][c] // piv
                    if q != 0:
                        for k in range(d):
                            W[i][k] -= q * W[r][k]
            if all(W[i][c] == 0 for i in range(r + 1, n)):
                piv_prod *= piv
                r += 1
                break
    return piv_prod


# ---------------------------------------------------------------------------
# Orientation & Steinberg flip helpers for C_N (N >= 9)
# ---------------------------------------------------------------------------

def edges_N_1based(N):
    return EDGES9_1BASED + [(k, k + 1) for k in range(9, N)]


def bip_tail_bits(N):
    """For edge (k, k+1) with k >= 9: k odd (in F) -> bit 1 (k -> k+1); k even (in G) -> bit 0 (k+1 -> k)."""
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
    """Precompute incidence for nodes 1..9 inside E9 (EDGES9_1BASED)."""
    inc9 = {v: [] for v in range(1, 10)}
    for ek, (a, b) in enumerate(EDGES9_1BASED):
        # a -> b when bit == 1, b -> a when bit == 0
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
    """Valid sequence of source flips in {10..N} mapping (10->9, bip_{10..N}) -> (9->10, bip_{10..N})."""
    seq = []
    for k in range(11, N + 1, 2):
        seq.append(k)
        seq.append(k - 1)
    if N % 2 == 0 and N >= 10:
        seq.append(N)
    # Verify on actual C_N edge orientation
    edges = edges_N_1based(N)
    inc = {v: [] for v in range(1, N + 1)}
    for ek, (a, b) in enumerate(edges):
        inc[a].append((ek, 1))
        inc[b].append((ek, 0))
    cur = list(O_BIP_9) + list(bip_tail_bits(N))
    # Flip (9, 10) from 1 (9->10) to 0 (10->9)
    cur[8] ^= 1
    for v in seq:
        # Must be a source before flipping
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


# ---------------------------------------------------------------------------
# PART 1: Tail-Invariance Theorem + 256-cut BFS on E18_Phi12, E25_Phi18, E38_Phi30
# ---------------------------------------------------------------------------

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
    return C, edges, adj, B0, d, Gram0, det0, M_num


def run_tail_invariance_checks(N, k_phi, phis, B0, adj, edges, expected_zero_node):
    """Verify Tail-Invariance Theorem on constructive bit-by-bit toggles and 20 random tail paths."""
    d = len(B0)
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

    def apply_T_order(order, vec):
        v = vec
        for idx0 in order:
            v = mirror_vec(adj, idx0, v)
        return v

    def check_cut_basis(bits, B, ref_pairs):
        order = topo_order_N(N, bits)
        phi = phis[k_phi]
        half_k = k_phi // 2
        for b in B:
            # Verify T^k(b) for k=0..half_k and Phi_h(T)(b) == 0
            pows = [b]
            for _ in range(max(len(phi) - 1, half_k)):
                pows.append(apply_T_order(order, pows[-1]))
            assert all(pows[half_k][j] + b[j] == 0 for j in range(N))
            # Evaluate Phi_h(T)(b)
            acc = [0] * N
            deg = len(phi) - 1
            for idx_c, coef in enumerate(phi):
                if coef != 0:
                    pw = pows[deg - idx_c]
                    for j in range(N):
                        acc[j] += coef * pw[j]
            assert all(x == 0 for x in acc)
        zn = [j + 1 for j in range(N) if all(b[j] == 0 for b in B)]
        assert zn == [expected_zero_node]
        cur_pairs = [pair_root(B, c8r, r7) for c8r, r7 in ALL240_PRE]
        assert cur_pairs == ref_pairs

    ref_bits = O_BIP_9 + bip_tail_bits(N)
    ref_pairs = [pair_root(B0, c8r, r7) for c8r, r7 in ALL240_PRE]

    # 1. Constructive inductive toggle of every single tail edge ek in 8..N-2 (edges (9,10)..(N-1,N))
    #    using ONLY flips in {10..N}: flip nodes k..N to match, flip k, etc.
    #    Actually, let's do 20 random walks of length 40 using ONLY source/sink flips in {10..N}.
    rng = random.Random(1534 + N)
    reached_tails = set()
    cur_bits = ref_bits
    cur_B = B0
    for walk in range(20):
        for _ in range(35):
            cands = [v for v in range(10, N + 1) if is_src_or_snk(cur_bits, v)]
            assert cands
            v = rng.choice(cands)
            cur_bits = flip_node(cur_bits, v)
            cur_B = tuple(mirror_vec(adj, v - 1, b) for b in cur_B)
            assert cur_bits[:8] == O_BIP_9
        reached_tails.add(cur_bits[8:])
        check_cut_basis(cur_bits, cur_B, ref_pairs)

    # 2. Also verify s_{10..N}(v_r) == v_r for all 240 roots
    for r in RO:
        vN = r + (0,) * (N - 8)
        for v in range(10, N + 1):
            assert mirror_vec(adj, v - 1, vN) == vN

    return {
        "walks": 20,
        "distinct_tail_orientations_verified": len(reached_tails),
        "all_240_pair_vecs_identical": True,
        "zero_node_preserved": expected_zero_node,
    }


def analyze_256_cuts_for_rung(label, N, k_phi, expected_zero_node, phis):
    tp = time.time()
    C, edges, adj, B0, d, Gram0, det0, M_num = solve_pocket_at_bip(N, k_phi, phis)
    tail_check = run_tail_invariance_checks(N, k_phi, phis, B0, adj, edges, expected_zero_node)

    tail_bip = bip_tail_bits(N)
    restore_seq = tail_restore_sequence(N)
    unrestore_seq = restore_seq[::-1]
    inc9, is_src_snk_9, flip_9 = build_E9_flip_tables()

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

    # BFS over all 256 E9 orientations (keeping tail fixed at bip_tail_bits(N))
    basis_of_o = {O_BIP_9: B0}
    dist_of_o = {O_BIP_9: 0}
    queue = deque([O_BIP_9])
    sv_nontrivial_count = 0

    while queue:
        o = queue.popleft()
        B = basis_of_o[o]
        # Flips at nodes 1..8 (no tail change)
        for v in range(1, 9):
            if is_src_snk_9(o, v):
                o2 = flip_9(o, v)
                if o2 not in basis_of_o:
                    B2 = tuple(mirror_vec(adj, v - 1, b) for b in B)
                    if v == expected_zero_node and B2 != B:
                        sv_nontrivial_count += 1
                    basis_of_o[o2] = B2
                    dist_of_o[o2] = dist_of_o[o] + 1
                    queue.append(o2)
        # Flip at node 9 (leaf in E9, always source or sink in E9)
        o2 = flip_9(o, 9)
        if o2 not in basis_of_o:
            if o[7] == 0:
                # 9 -> 8 and 9 -> 10: node 9 is source in C_N; flip 9, then restore tail
                B2 = tuple(mirror_vec(adj, 8, b) for b in B)
                if expected_zero_node == 9 and B2 != B:
                    sv_nontrivial_count += 1
                for tv in restore_seq:
                    B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
            else:
                # 8 -> 9 and 9 -> 10: unrestore tail to 10 -> 9, then flip 9
                B2 = B
                for tv in unrestore_seq:
                    B2 = tuple(mirror_vec(adj, tv - 1, b) for b in B2)
                B_pre9 = B2
                B2 = tuple(mirror_vec(adj, 8, b) for b in B_pre9)
                if expected_zero_node == 9 and B2 != B_pre9:
                    sv_nontrivial_count += 1
            basis_of_o[o2] = B2
            dist_of_o[o2] = dist_of_o[o] + 1
            queue.append(o2)

    assert len(basis_of_o) == 256, f"{label}: reached {len(basis_of_o)}/256"

    # Also check sv_nontrivial_count whenever expected_zero_node is source/sink across ALL 256 cuts
    for o, B in basis_of_o.items():
        if expected_zero_node <= 8 and is_src_snk_9(o, expected_zero_node):
            B_chk = tuple(mirror_vec(adj, expected_zero_node - 1, b) for b in B)
            if B_chk != B:
                sv_nontrivial_count += 1
    assert sv_nontrivial_count == 0

    phi = phis[k_phi]
    deg = len(phi) - 1
    half_k = k_phi // 2

    zero_nodes_counts = Counter()
    split_shape_counts = Counter()
    labeled_groups_counts = Counter()
    copy_multiset_tuples = set()
    unordered_4copy_multisets = set()
    per_copy_ql_set = set()
    unordered_4copy_ql_set = set()
    pooled_ql_lr_ud_set = set()
    all240_proj_vecs = set()
    all240_proj_multisets = set()
    all240_zero_sets = set()
    matter_zero_species_tuples = Counter()
    cuts_by_labeled_groups = defaultdict(list)
    cuts_by_ql = defaultdict(list)

    for o in sorted(basis_of_o.keys()):
        B = basis_of_o[o]
        bits = o + tail_bip
        order = topo_order_N(N, bits)

        # 1. Verify Phi_h(T_N(o))(B) == 0 and T_N(o)^{h/2}(B) == -B
        for b in B:
            pows = [b]
            for _ in range(max(deg, half_k)):
                pows.append(apply_T(order, pows[-1]))
            assert all(pows[half_k][j] + b[j] == 0 for j in range(N))
            acc = [0] * N
            for idx_c, coef in enumerate(phi):
                if coef != 0:
                    pw = pows[deg - idx_c]
                    for j in range(N):
                        acc[j] += coef * pw[j]
            assert all(x == 0 for x in acc)

        # 2. Verify Gram(B) == Gram0 and zero_nodes
        for i in range(d):
            for j in range(i, d):
                assert fast_form(edges, B[i], B[j]) == Gram0[i][j]
        zn = tuple(j + 1 for j in range(N) if all(b[j] == 0 for b in B))
        zero_nodes_counts[zn] += 1

        # 3. Copy projections & SM means
        dist_by_copy = {}
        cql = []
        sp_sums = Counter()
        zero_sp_by_copy = []
        for ci in (1, 2, 3, 4):
            sq_cnt = Counter()
            qsum = lsum = 0
            z_sp = []
            for r, (c8r, r7) in MATTER_PRE[ci]:
                sn = sq_num(pair_root(B, c8r, r7))
                sq_cnt[sn] += 1
                sp = MEMBER_OF(r)
                sp_sums[sp] += sn
                if sn == 0:
                    z_sp.append(sp)
                if sp in QUARKS:
                    qsum += sn
                else:
                    lsum += sn
            dist_by_copy[ci] = tuple(sorted(sq_cnt.items()))
            cql.append((fr(F(qsum, 12 * det0)), fr(F(lsum, 4 * det0))))
            zero_sp_by_copy.append(tuple(sorted(z_sp)))

        d_groups = defaultdict(list)
        for ci in (1, 2, 3, 4):
            d_groups[dist_by_copy[ci]].append(ci)
        groups_tup = tuple(sorted(tuple(v) for v in d_groups.values()))
        split_str = " + ".join(str(x) for x in sorted((len(g) for g in groups_tup), reverse=True))
        split_shape_counts[split_str] += 1
        labeled_groups_counts[(split_str, groups_tup)] += 1
        cuts_by_labeled_groups[(split_str, groups_tup)].append(o)
        cuts_by_ql[tuple(cql)].append(o)

        copy_multiset_tuples.add(tuple(dist_by_copy[ci] for ci in (1, 2, 3, 4)))
        unordered_4copy_multisets.add(tuple(sorted(dist_by_copy[ci] for ci in (1, 2, 3, 4))))
        per_copy_ql_set.add(tuple(cql))
        unordered_4copy_ql_set.add(tuple(sorted(cql)))

        q_m = fr(F(sum(sp_sums[s] for s in ("u", "d", "u^c", "d^c")), 48 * det0))
        l_m = fr(F(sum(sp_sums[s] for s in ("nu", "e", "e^c", "nu^c")), 16 * det0))
        L_m = fr(F(sum(sp_sums[s] for s in ("u", "d", "nu", "e")), 32 * det0))
        R_m = fr(F(sum(sp_sums[s] for s in ("u^c", "d^c", "e^c", "nu^c")), 32 * det0))
        u_m = fr(F(sum(sp_sums[s] for s in ("u", "u^c", "nu", "nu^c")), 32 * det0))
        d_m = fr(F(sum(sp_sums[s] for s in ("d", "d^c", "e", "e^c")), 32 * det0))
        pooled_ql_lr_ud_set.add((q_m, l_m, L_m, R_m, u_m, d_m))
        matter_zero_species_tuples[tuple(zero_sp_by_copy)] += 1

        # 4. All 240 roots
        all_sqs = tuple(sq_num(pair_root(B, c8r, r7)) for c8r, r7 in ALL240_PRE)
        all240_proj_vecs.add(all_sqs)
        all240_proj_multisets.add(tuple(sorted(Counter(all_sqs).items())))
        all240_zero_sets.add(tuple(i for i, v in enumerate(all_sqs) if v == 0))

    elapsed = round(time.time() - tp, 3)
    print(f"[{label}] 256/256 E9 cuts verified in {elapsed}s | zero_nodes={dict(zero_nodes_counts)} | "
          f"split_shapes={dict(split_shape_counts)} | labeled={dict(labeled_groups_counts)} | "
          f"240_vecs={len(all240_proj_vecs)}, 240_msets={len(all240_proj_multisets)}, z_sets={len(all240_zero_sets)}")

    # Format summary nicely for JSON
    def xor_rules_for_cuts(os_list):
        const = {b: list({o[b] for o in os_list})[0] for b in range(8) if len({o[b] for o in os_list}) == 1}
        xors = [
            {"bits": [i, j], "xor": list({o[i] ^ o[j] for o in os_list})[0]}
            for i in range(8) for j in range(i + 1, 8)
            if len({o[i] ^ o[j] for o in os_list}) == 1
        ]
        return {"count": len(os_list), "const_bits": const, "pair_xors": xors}

    labeled_groups_bit_rules = {
        f"{sp} {grps}": xor_rules_for_cuts(os_list)
        for (sp, grps), os_list in sorted(cuts_by_labeled_groups.items(), key=lambda x: (-len(x[1]), x[0]))
    }
    ql_bit_rules = [
        {"per_copy_ql": [list(x) for x in ql], **xor_rules_for_cuts(os_list)}
        for ql, os_list in sorted(cuts_by_ql.items(), key=lambda x: (-len(x[1]), x[0]))
    ]

    ex_4copy = []
    for ci_dist in sorted(unordered_4copy_multisets):
        ex_4copy.append([{fr(F(k, det0)): cnt for k, cnt in d_items} for d_items in ci_dist])

    return {
        "label": label,
        "N": N,
        "total_cuts_2_pow_N_minus_1": 2 ** (N - 1),
        "k_phi": k_phi,
        "dim": d,
        "det_Gram": det0,
        "tail_invariance_check": tail_check,
        "e9_cuts_verified": len(basis_of_o),
        "max_e9_flip_dist": max(dist_of_o.values()),
        "sv_nontrivial_count": sv_nontrivial_count,
        "zero_nodes_counts": {str(list(k)): v for k, v in zero_nodes_counts.items()},
        "split_shape_counts": dict(split_shape_counts),
        "labeled_groups_counts": {f"{sp} {grps}": cnt for (sp, grps), cnt in sorted(labeled_groups_counts.items(), key=lambda x: (-x[1], x[0]))},
        "labeled_groups_bit_rules": labeled_groups_bit_rules,
        "distinct_ordered_4copy_multiset_tuples": len(copy_multiset_tuples),
        "distinct_unordered_4copy_multiset_tuples": len(unordered_4copy_multisets),
        "unordered_4copy_multisets_examples": ex_4copy,
        "distinct_ordered_per_copy_ql": len(per_copy_ql_set),
        "ordered_per_copy_ql_variants": [[list(x) for x in tup] for tup in sorted(per_copy_ql_set)],
        "ql_bit_rules": ql_bit_rules,
        "distinct_unordered_per_copy_ql": len(unordered_4copy_ql_set),
        "unordered_per_copy_ql_variants": [[list(x) for x in tup] for tup in sorted(unordered_4copy_ql_set)],
        "distinct_pooled_ql_lr_ud": len(pooled_ql_lr_ud_set),
        "pooled_ql_lr_ud_variants": [list(x) for x in sorted(pooled_ql_lr_ud_set)],
        "distinct_240_root_proj_vectors": len(all240_proj_vecs),
        "distinct_240_root_proj_multisets": len(all240_proj_multisets),
        "distinct_240_zero_sets": len(all240_zero_sets),
        "matter_zero_species_tuples": {str([list(x) for x in k]): v for k, v in sorted(matter_zero_species_tuples.items(), key=lambda kv: (-kv[1], kv[0]))},
        "elapsed_sec": elapsed,
    }


def run_part1(phis):
    print("=== PART 1: Tail-Invariance & 256-cut BFS for E18_Phi12, E25_Phi18, E38_Phi30 ===")
    specs = [
        ("E18_Phi12", 18, 12, 7),
        ("E25_Phi18", 25, 18, 8),
        ("E38_Phi30", 38, 30, 9),
    ]
    out = {}
    for label, N, k_phi, zv in specs:
        out[label] = analyze_256_cuts_for_rung(label, N, k_phi, zv, phis)
    return out


# ---------------------------------------------------------------------------
# PART 2: E13_Phi8 20 Species Triples vs Z_GUT (o_2 == o_3) & Half-Day (a, b, c)
# ---------------------------------------------------------------------------

def run_part2(phis):
    print("\n=== PART 2: E13_Phi8 20 Species Triples vs Z_GUT / Half-Day Bits ===")
    tp2 = time.time()

    # 1. Half-day W_9(o)^{15} = s_{r(o)} on E8 across all 256 EDGES9 orientations
    POS_ROOTS = [r for r in RO if e8.height(r) > 0]
    refl_to_pos = {}
    for r in POS_ROOTS:
        Mr = e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))
        refl_to_pos[tuple(tuple(row) for row in Mr)] = r

    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]

    def reflect9_affine(j, v):
        if j <= 8:
            return e8.mirror_node(j - 1, v)
        return e8.add(e8.mirror_root(e8.THETA, v), e8.THETA)

    # 2. E13_Phi8 BFS across all 256 E9 orientations (bipartite tail 9..13)
    N = 13
    C13, edges13, adj13, B0, d, Gram0, det0, M_num = solve_pocket_at_bip(N, 8, phis)
    assert d == 4 and det0 == 196
    tail_bip = bip_tail_bits(N)
    restore_seq = tail_restore_sequence(N)
    unrestore_seq = restore_seq[::-1]
    inc9, is_src_snk_9, flip_9 = build_E9_flip_tables()

    basis_of_o = {O_BIP_9: B0}
    q = deque([O_BIP_9])
    while q:
        o = q.popleft()
        B = basis_of_o[o]
        for v in range(1, 9):
            if is_src_snk_9(o, v):
                o2 = flip_9(o, v)
                if o2 not in basis_of_o:
                    basis_of_o[o2] = tuple(mirror_vec(adj13, v - 1, b) for b in B)
                    q.append(o2)
        o2 = flip_9(o, 9)
        if o2 not in basis_of_o:
            if o[7] == 0:
                B2 = tuple(mirror_vec(adj13, 8, b) for b in B)
                for tv in restore_seq:
                    B2 = tuple(mirror_vec(adj13, tv - 1, b) for b in B2)
            else:
                B2 = B
                for tv in unrestore_seq:
                    B2 = tuple(mirror_vec(adj13, tv - 1, b) for b in B2)
                B2 = tuple(mirror_vec(adj13, 8, b) for b in B2)
            basis_of_o[o2] = B2
            q.append(o2)
    assert len(basis_of_o) == 256

    def sq_num(p):
        return sum(p[i] * sum(M_num[i][j] * p[j] for j in range(4)) for i in range(4))

    # Build full 256-cut table joining half-day invariants and E13_Phi8 species triples
    records = []
    triple_counts = Counter()
    by_triple = defaultdict(list)

    for o in itertools.product((0, 1), repeat=8):
        # E9 topological order
        ord9 = [x + 1 for x in topo_order_N(9, o)]
        W9 = eye(8)
        for j in ord9:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow(W9, 15)
        r_pos = refl_to_pos[tuple(tuple(row) for row in W9_15)]
        a_bit = r_pos[1] - 1
        b_bit = r_pos[4] - 2
        c_bit = r_pos[6] - 1
        assert r_pos == (1, 1 + a_bit, 2, 3, 2 + b_bit, 2, 1 + c_bit, 1)

        # Affine dayVec
        v = (0,) * 8
        for _ in range(30):
            for j in ord9:
                v = reflect9_affine(j, v)
        day_vec = v
        z_gut_day = (5 * charges.weak(day_vec) - 3 * charges.hyper_A(day_vec)) / 8
        q_r = charges.electric(r_pos)
        y_r = charges.hyper_A(r_pos)
        t3_r = charges.weak(r_pos)

        o2_eq_o3 = (o[2] == o[3])
        o0_eq_o1 = (o[0] == o[1])
        assert (q_r == 0) == o2_eq_o3 == (z_gut_day == 0)
        assert a_bit == (1 ^ o[2] ^ o[3] ^ o[4] ^ o[5] ^ o[6] ^ o[7])
        assert b_bit == (o[4] ^ o[5] ^ o[6] ^ o[7])

        # E13_Phi8 zero-projection species triple (z1, z2, z3)
        B = basis_of_o[o]
        zt = []
        for ci in (1, 2, 3):
            zs = [MEMBER_OF(r) for r, (c8r, r7) in MATTER_PRE[ci] if sq_num(pair_root(B, c8r, r7)) == 0]
            assert len(zs) == 1
            zt.append(zs[0])
        zt = tuple(zt)
        z_c4 = [MEMBER_OF(r) for r, (c8r, r7) in MATTER_PRE[4] if sq_num(pair_root(B, c8r, r7)) == 0]
        assert not z_c4

        rec = {
            "o": o,
            "a": a_bit,
            "b": b_bit,
            "c": c_bit,
            "o2_eq_o3": o2_eq_o3,
            "o0_eq_o1": o0_eq_o1,
            "Q_r": int(q_r),
            "Y_r": fr(y_r),
            "T3_r": fr(t3_r),
            "triple": zt,
        }
        records.append(rec)
        triple_counts[zt] += 1
        by_triple[zt].append(rec)

    assert len(triple_counts) == 20

    # Find minimal determining bit subsets of o_0..o_7 for triple (z1, z2, z3)
    det_subsets = {}
    for rlen in range(1, 9):
        subs = []
        for bits in itertools.combinations(range(8), rlen):
            mp = defaultdict(set)
            ok = True
            for rec in records:
                k = tuple(rec["o"][i] for i in bits)
                mp[k].add(rec["triple"])
                if len(mp[k]) > 1:
                    ok = False
                    break
            if ok:
                subs.append(list(bits))
        if subs:
            det_subsets = {"min_size": rlen, "subsets": subs}
            break

    # Cross-tabulate all 20 triples against o2_eq_o3, o0_eq_o1, a, b, c
    cross_tab = []
    for zt, recs in sorted(by_triple.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        cnt_z_gut = Counter(r["o2_eq_o3"] for r in recs)
        cnt_col = Counter(r["o0_eq_o1"] for r in recs)
        cnt_a = Counter(r["a"] for r in recs)
        cnt_b = Counter(r["b"] for r in recs)
        cnt_c = Counter(r["c"] for r in recs)
        cnt_bc = Counter((r["b"], r["c"]) for r in recs)
        # Check which bits of o_0..o_7 are constant on this triple
        const_bits = {i: list({r["o"][i] for r in recs})[0] for i in range(8) if len({r["o"][i] for r in recs}) == 1}
        cross_tab.append({
            "triple": list(zt),
            "e9_count": len(recs),
            "e13_count": len(recs) * 16,
            "o2_eq_o3_T_F": [cnt_z_gut[True], cnt_z_gut[False]],
            "o0_eq_o1_T_F": [cnt_col[True], cnt_col[False]],
            "a_0_1": [cnt_a[0], cnt_a[1]],
            "b_0_1": [cnt_b[0], cnt_b[1]],
            "c_0_1": [cnt_c[0], cnt_c[1]],
            "bc_counts": {f"({b},{c})": cnt for (b, c), cnt in sorted(cnt_bc.items())},
            "const_e9_bits": const_bits,
            "bits_4567_set": sorted({list(r["o"][4:8]) for r in recs} if False else {r["o"][4:8] for r in recs}),
        })

    # Convert tuples in bits_4567_set to lists
    for row in cross_tab:
        row["bits_4567_set"] = [list(x) for x in row["bits_4567_set"]]

    # Also build the exact 16-row table for (o_4, o_5, o_6, o_7) -> triple, b, c
    b47_map = defaultdict(list)
    for rec in records:
        b47_map[rec["o"][4:8]].append(rec)
    b47_table = []
    for b47 in sorted(b47_map.keys()):
        rs = b47_map[b47]
        triples_here = sorted({r["triple"] for r in rs})
        b_here = sorted({r["b"] for r in rs})
        c_here = sorted({r["c"] for r in rs})
        b47_table.append({
            "bits_4_7": list(b47),
            "triples": [list(t) for t in triples_here],
            "b": b_here,
            "c": c_here,
            "o2_eq_o3_T_F": [sum(1 for r in rs if r["o2_eq_o3"]), sum(1 for r in rs if not r["o2_eq_o3"])],
        })

    # Wait: check if (o_4, o_5, o_6, o_7) alone determines the triple, OR if o_3 is involved!
    # Also compute marginal correlation summary: how many triples have pure b, pure c, pure o2==o3, pure o0==o1
    pure_z_gut = sum(1 for row in cross_tab if 0 in row["o2_eq_o3_T_F"])
    pure_col = sum(1 for row in cross_tab if 0 in row["o0_eq_o1_T_F"])
    pure_a = sum(1 for row in cross_tab if 0 in row["a_0_1"])
    pure_b = sum(1 for row in cross_tab if 0 in row["b_0_1"])
    pure_c = sum(1 for row in cross_tab if 0 in row["c_0_1"])

    print(f"20 triples minimal determining bit subsets: {det_subsets}")
    print(f"Pure splits among 20 triples: o2==o3 -> {pure_z_gut}/20, o0==o1 -> {pure_col}/20, "
          f"a -> {pure_a}/20, b -> {pure_b}/20, c -> {pure_c}/20")
    for row in cross_tab:
        print(f"  {str(row['triple']):24s} n={row['e9_count']:2d} | o2=o3:{row['o2_eq_o3_T_F']} "
              f"o0=o1:{row['o0_eq_o1_T_F']} | a:{row['a_0_1']} b:{row['b_0_1']} c:{row['c_0_1']} const={row['const_e9_bits']}")

    print(f"Part 2 finished in {round(time.time() - tp2, 3)}s.")
    return {
        "edges9_1based": EDGES9_1BASED,
        "o_bip": list(O_BIP_9),
        "o_hub": list(O_HUB_9),
        "distinct_triples_count": len(triple_counts),
        "min_determining_bit_subsets": det_subsets,
        "pure_split_counts_out_of_20": {
            "o2_eq_o3_Z_GUT": pure_z_gut,
            "o0_eq_o1_colour": pure_col,
            "a_T3r": pure_a,
            "b_Yr": pure_b,
            "c_copy_pair": pure_c,
        },
        "cross_tab_20_triples": cross_tab,
        "bits_4_7_table": b47_table,
    }


# ---------------------------------------------------------------------------
# PART 3: First Double Pocket E_{61} (Phi_8 4D + Phi_{18} 6D = 10D)
# ---------------------------------------------------------------------------

def run_part3(phis):
    print("\n=== PART 3: Double Pocket E_{61} (Phi_8 4D + Phi_{18} 6D = 10D) ===")
    tp3 = time.time()

    N = 61
    C61 = cartan_N(N)
    edges61 = edges_of_C(C61)
    adj61 = adj_of_C(C61)
    _, _, F61, G61, T61 = bipartite_mats(C61)

    # Evaluate Phi_8(T61) = T61^4 + I and Phi_{18}(T61) = T61^6 - T61^3 + I
    T3 = mat_pow(T61, 3)
    T4 = mat_mul(T3, T61)
    T6 = mat_mul(T3, T3)
    T9 = mat_mul(T6, T3)

    A_phi8 = [[T4[i][j] + (1 if i == j else 0) for j in range(N)] for i in range(N)]
    A_phi18 = [[T6[i][j] - T3[i][j] + (1 if i == j else 0) for j in range(N)] for i in range(N)]
    assert A_phi8 == mat_eval_poly(phis[8], T61)
    assert A_phi18 == mat_eval_poly(phis[18], T61)

    B8 = tuple(lll_reduce_zbasis(integer_nullspace_saturated(A_phi8), edges61))
    B18 = tuple(lll_reduce_zbasis(integer_nullspace_saturated(A_phi18), edges61))
    assert len(B8) == 4 and len(B18) == 6

    zn8 = [j + 1 for j in range(N) if all(b[j] == 0 for b in B8)]
    zn18 = [j + 1 for j in range(N) if all(b[j] == 0 for b in B18)]
    assert zn8 == [6, 14, 22, 30, 38, 46, 54]
    assert zn18 == [8, 26, 44]

    # Verify T61^4 = -I on V_8 and T61^9 = -I on V_{18}
    for b in B8:
        t4b = mat_vec(T4, b)
        assert all(t4b[j] + b[j] == 0 for j in range(N))
    for b in B18:
        t9b = mat_vec(T9, b)
        assert all(t9b[j] + b[j] == 0 for j in range(N))

    # Mutual orthogonality B_61(V_8, V_{18}) == 0
    cross_gram = [[fast_form(edges61, b8, b18) for b18 in B18] for b8 in B8]
    is_orthogonal = all(x == 0 for row in cross_gram for x in row)
    assert is_orthogonal

    G8 = [[fast_form(edges61, B8[i], B8[j]) for j in range(4)] for i in range(4)]
    G18 = [[fast_form(edges61, B18[i], B18[j]) for j in range(6)] for i in range(6)]
    assert symmetric_inertia(G8) == (4, 0, 0)
    assert symmetric_inertia(G18) == (6, 0, 0)
    det8 = int(mat_det_frac(G8))
    det18 = int(mat_det_frac(G18))

    min_sq_8, min_vecs_8 = shortest_vectors_exact(G8)
    min_sq_18, min_vecs_18 = shortest_vectors_exact(G18)

    # Joint 10D basis B_8 + B_18 and saturation index in Z^{61}
    B10_sum = B8 + B18
    G10 = [[fast_form(edges61, B10_sum[i], B10_sum[j]) for j in range(10)] for i in range(10)]
    assert symmetric_inertia(G10) == (10, 0, 0)
    det10_sum = int(mat_det_frac(G10))
    assert det10_sum == det8 * det18

    sat_index = sublattice_index_in_Z(B10_sum)
    # Also compute actual saturated Z-basis of ker(Phi_8(T61)*Phi_18(T61)) intersect Z^{61}
    A_prod = mat_mul(A_phi8, A_phi18)
    B10_sat = tuple(lll_reduce_zbasis(integer_nullspace_saturated(A_prod), edges61))
    assert len(B10_sat) == 10
    G10_sat = [[fast_form(edges61, B10_sat[i], B10_sat[j]) for j in range(10)] for i in range(10)]
    det10_sat = int(mat_det_frac(G10_sat))
    assert det10_sum == det10_sat * (sat_index ** 2)
    min_sq_10_sat, min_vecs_10_sat = shortest_vectors_exact(G10_sat)

    # Exact projections ||P_8||^2, ||P_{18}||^2, and ||P_{10}||^2 on all 240 roots and 4 matter copies
    G8_inv = inv_mat_frac(G8)
    G18_inv = inv_mat_frac(G18)
    G10_sat_inv = inv_mat_frac(G10_sat)

    def proj_sq(B, G_inv, c8r, r7):
        p = pair_root(B, c8r, r7)
        k = len(B)
        return sum(F(p[i]) * G_inv[i][j] * F(p[j]) for i in range(k) for j in range(k))

    def analyze_subspace(sub_name, B, G_inv):
        all240 = Counter()
        for c8r, r7 in ALL240_PRE:
            all240[proj_sq(B, G_inv, c8r, r7)] += 1

        copies = {}
        d_groups = defaultdict(list)
        sp_all = Counter()
        for ci in (1, 2, 3, 4):
            sq_cnt = Counter()
            tot = F(0)
            qsum = lsum = F(0)
            zeros = []
            sp_cnt = defaultdict(Counter)
            for r, (c8r, r7) in MATTER_PRE[ci]:
                sq = proj_sq(B, G_inv, c8r, r7)
                sq_cnt[sq] += 1
                tot += sq
                sp = MEMBER_OF(r)
                sp_cnt[sp][fr(sq)] += 1
                sp_all[(ci, sp)] += sq
                if sq == 0:
                    zeros.append((IDX[r], sp))
                if sp in QUARKS:
                    qsum += sq
                else:
                    lsum += sq
            dist_key = tuple(sorted(sq_cnt.items()))
            d_groups[dist_key].append(ci)
            copies[ci] = {
                "mean": fr(tot / 16),
                "quark_mean": fr(qsum / 12),
                "lepton_mean": fr(lsum / 4),
                "zero_count": len(zeros),
                "zeros": zeros,
                "proj_sq_dist": {fr(k): v for k, v in sorted(sq_cnt.items())},
                "species_proj_sq": {sp: dict(sorted(sp_cnt[sp].items())) for sp in MEMBERS},
            }
        groups = sorted(d_groups.values())
        split_str = " + ".join(str(x) for x in sorted((len(g) for g in groups), reverse=True))
        return {
            "name": sub_name,
            "all240_zero_count": all240.get(F(0), 0),
            "all240_proj_sq_dist": {fr(k): v for k, v in sorted(all240.items())},
            "copy_split": split_str,
            "copy_groups": groups,
            "copies": copies,
        }

    # Verify ||P_10_sat(v_r)||^2 == ||P_8(v_r)||^2 + ||P_{18}(v_r)||^2 on all 240 roots
    for c8r, r7 in ALL240_PRE:
        sq8 = proj_sq(B8, G8_inv, c8r, r7)
        sq18 = proj_sq(B18, G18_inv, c8r, r7)
        sq10 = proj_sq(B10_sat, G10_sat_inv, c8r, r7)
        assert sq10 == sq8 + sq18

    proj_8 = analyze_subspace("E61_Phi8", B8, G8_inv)
    proj_18 = analyze_subspace("E61_Phi18", B18, G18_inv)
    proj_10 = analyze_subspace("E61_Phi8_plus_Phi18", B10_sat, G10_sat_inv)

    # Pooled matter SM means on E61_Phi8+Phi18
    def pooled_means(B, G_inv):
        sums = defaultdict(F)
        cnts = Counter()
        for ci in (1, 2, 3, 4):
            for r, (c8r, r7) in MATTER_PRE[ci]:
                sq = proj_sq(B, G_inv, c8r, r7)
                sp = MEMBER_OF(r)
                sums["q" if sp in QUARKS else "l"] += sq
                cnts["q" if sp in QUARKS else "l"] += 1
                sums["L" if sp in ("u", "d", "nu", "e") else "R"] += sq
                cnts["L" if sp in ("u", "d", "nu", "e") else "R"] += 1
                sums["up" if sp in ("u", "u^c", "nu", "nu^c") else "down"] += sq
                cnts["up" if sp in ("u", "u^c", "nu", "nu^c") else "down"] += 1
        return {k: fr(sums[k] / cnts[k]) for k in ("q", "l", "L", "R", "up", "down")}

    pooled_10 = pooled_means(B10_sat, G10_sat_inv)

    # T_61, F_61, G_61 actions on copy pairing multisets in V_8, V_{18}, and V_8 (+) V_{18}
    Tinv61 = mat_mul(F61, G61)

    def mat_on_basis(M, B_sub, G_inv_sub):
        k = len(B_sub)
        cols = []
        for b in B_sub:
            mb = mat_vec(M, b)
            rhs = [F(fast_form(edges61, bk, mb)) for bk in B_sub]
            col = [int(sum(G_inv_sub[i][j] * rhs[j] for j in range(k))) for i in range(k)]
            cols.append(col)
        return [[cols[j][i] for j in range(k)] for i in range(k)]

    def transpose_mat(M):
        return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]

    def apply_mset(M, ms):
        out = Counter()
        for p, c in ms.items():
            out[mat_vec(M, p)] += c
        return out

    def neg_mset(ms):
        return Counter({tuple(-x for x in p): c for p, c in ms.items()})

    def copy_orbit_info(B_sub, G_inv_sub, period_T):
        F_dual = transpose_mat(mat_on_basis(F61, B_sub, G_inv_sub))
        G_dual = transpose_mat(mat_on_basis(G61, B_sub, G_inv_sub))
        T_dual = transpose_mat(mat_on_basis(Tinv61, B_sub, G_inv_sub))
        ms = {ci: Counter(pair_root(B_sub, c8r, r7) for _, (c8r, r7) in MATTER_PRE[ci]) for ci in (1, 2, 3, 4)}
        t_hits = {}
        f_hits = {}
        g_hits = {}
        for ci in (1, 2, 3, 4):
            f_im = apply_mset(F_dual, ms[ci])
            g_im = apply_mset(G_dual, ms[ci])
            f_hits[f"C{ci}"] = [cj for cj in (1, 2, 3, 4) if f_im == ms[cj]] + [-cj for cj in (1, 2, 3, 4) if f_im == neg_mset(ms[cj])]
            g_hits[f"C{ci}"] = [cj for cj in (1, 2, 3, 4) if g_im == ms[cj]] + [-cj for cj in (1, 2, 3, 4) if g_im == neg_mset(ms[cj])]
            cur = ms[ci]
            hits = []
            for k in range(period_T):
                for cj in (1, 2, 3, 4):
                    if cur == ms[cj]:
                        hits.append([k, cj])
                    if cur == neg_mset(ms[cj]):
                        hits.append([k, -cj])
                cur = apply_mset(T_dual, cur)
            assert cur == ms[ci]
            t_hits[f"C{ci}"] = hits
        return {"F_hits": f_hits, "G_hits": g_hits, "T_hits": t_hits}

    orb_8 = copy_orbit_info(B8, G8_inv, 8)
    orb_18 = copy_orbit_info(B18, G18_inv, 18)
    orb_10 = copy_orbit_info(B10_sum, inv_mat_frac(G10), 72)

    print(f"E61 Phi8:  zero_nodes={zn8}, det={det8}, min_sq={min_sq_8} (#={len(min_vecs_8)}), split={proj_8['copy_split']} {proj_8['copy_groups']}, 240_zeros={proj_8['all240_zero_count']}")
    print(f"E61 Phi18: zero_nodes={zn18}, det={det18}, min_sq={min_sq_18} (#={len(min_vecs_18)}), split={proj_18['copy_split']} {proj_18['copy_groups']}, 240_zeros={proj_18['all240_zero_count']}")
    print(f"Orthogonal? {is_orthogonal} | sat_index={sat_index} | det(B8+B18)={det10_sum}, det(sat)={det10_sat}, min_sq(sat)={min_sq_10_sat} (#={len(min_vecs_10_sat)})")
    print(f"E61 10D:   split={proj_10['copy_split']} {proj_10['copy_groups']}, 240_zeros={proj_10['all240_zero_count']}, pooled={pooled_10}")
    for ci in (1, 2, 3, 4):
        c10 = proj_10["copies"][ci]
        print(f"  C{ci}: mean={c10['mean']} q_mean={c10['quark_mean']} l_mean={c10['lepton_mean']} zeros={c10['zero_count']}")

    print(f"Part 3 finished in {round(time.time() - tp3, 3)}s.")
    return {
        "N": N,
        "Phi_8": {
            "dim": 4,
            "zero_nodes": zn8,
            "det_Gram": det8,
            "min_sq": min_sq_8,
            "num_shortest": len(min_vecs_8),
            "Gram": G8,
            "copy_orbits": orb_8,
            "projections": proj_8,
        },
        "Phi_18": {
            "dim": 6,
            "zero_nodes": zn18,
            "det_Gram": det18,
            "min_sq": min_sq_18,
            "num_shortest": len(min_vecs_18),
            "Gram": G18,
            "copy_orbits": orb_18,
            "projections": proj_18,
        },
        "double_pocket_10D": {
            "dim": 10,
            "mutually_orthogonal_under_C61": is_orthogonal,
            "det_B8_plus_B18": det10_sum,
            "saturation_index_in_Z61": sat_index,
            "det_saturated_10D": det10_sat,
            "min_sq_saturated_10D": min_sq_10_sat,
            "num_shortest_saturated_10D": len(min_vecs_10_sat),
            "Gram_saturated_10D": G10_sat,
            "projections_add_exact": True,
            "copy_orbits": orb_10,
            "projections": proj_10,
            "pooled_ql_lr_ud": pooled_10,
        },
    }


def main():
    os.makedirs("<local-path>", exist_ok=True)
    phis = cyclotomic_polys(30)
    p1 = run_part1(phis)
    p2 = run_part2(phis)
    p3 = run_part3(phis)
    total_sec = round(time.time() - t_start, 4)
    print(f"\nTotal runtime: {total_sec}s")
    results = {
        "runtime_sec": total_sec,
        "part1_higher_pockets_all_cuts": p1,
        "part2_e13_species_triples_vs_zgut": p2,
        "part3_e61_double_pocket": p3,
    }
    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)


if __name__ == "__main__":
    main()
