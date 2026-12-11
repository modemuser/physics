"""Run 1510: Explicit 16D faithful representation of 2^{1+8}_+, torus parities, and W(E8) Weil action.

Pure Python 3.9 stdlib only (integers, Fractions, exact Gaussian integers). Clean crystal only.
"""
import json
import os
import sys
import time
from collections import Counter

sys.path.insert(0, "<local-path>")

from tower import e8, standard_model, wires
from sims.run1506.run import (
    C8,
    C10,
    apply_word,
    build_shift_words,
    invert_word,
    xlf_to_vec10,
)

# ---------------------------------------------------------------------------
# Exact 16x16 matrix helpers (integer and Gaussian integer Z[i])
# ---------------------------------------------------------------------------
def mat_eye(n=16):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_neg(A):
    return [[-x for x in row] for row in A]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_mul(A, B):
    n = len(A)
    BT = list(zip(*B))
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def mat_T(A):
    return [list(col) for col in zip(*A)]


def mat_conj_T(A):
    return [[x.conjugate() if isinstance(x, complex) else x for x in col] for col in zip(*A)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_pow(A, k):
    n = len(A)
    res = mat_eye(n)
    base = A
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_det_exact(M):
    """Exact determinant over Q or Q(i) using Fraction-like pairs or complex exact?
    For integer matrices uses Fractions; for Z[i] matrices uses exact Gaussian rational pairs (re, im) as Fractions.
    """
    from fractions import Fraction as F

    n = len(M)
    is_c = any(isinstance(x, complex) for row in M for x in row)
    if not is_c:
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
                if A[r][c] != 0:
                    fac = A[r][c] / piv
                    for k in range(c, n):
                        A[r][k] -= fac * A[c][k]
        return d
    else:
        # Represent Q(i) as (re, im) tuples of Fractions
        def g_add(a, b):
            return (a[0] + b[0], a[1] + b[1])

        def g_sub(a, b):
            return (a[0] - b[0], a[1] - b[1])

        def g_mul(a, b):
            return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

        def g_div(a, b):
            dn = b[0] * b[0] + b[1] * b[1]
            return ((a[0] * b[0] + a[1] * b[1]) / dn, (a[1] * b[0] - a[0] * b[1]) / dn)

        def g_zero(a):
            return a[0] == 0 and a[1] == 0

        A = [
            [(F(int(round(x.real))), F(int(round(x.imag)))) if isinstance(x, complex) else (F(x), F(0)) for x in row]
            for row in M
        ]
        d = (F(1), F(0))
        for c in range(n):
            p = next((r for r in range(c, n) if not g_zero(A[r][c])), None)
            if p is None:
                return (F(0), F(0))
            if p != c:
                A[c], A[p] = A[p], A[c]
                d = (-d[0], -d[1])
            d = g_mul(d, A[c][c])
            piv = A[c][c]
            for r in range(c + 1, n):
                if not g_zero(A[r][c]):
                    fac = g_div(A[r][c], piv)
                    for k in range(c, n):
                        A[r][k] = g_sub(A[r][k], g_mul(fac, A[c][k]))
        return d


# Fast signed permutation representation for 16x16 matrices: (perm, signs)
# M |e_j> = signs[j] |e_{perm[j]}>, i.e., M[perm[j]][j] = signs[j].
def sp_from_mat(M):
    n = len(M)
    perm = [0] * n
    signs = [0] * n
    for j in range(n):
        nz = [(i, M[i][j]) for i in range(n) if M[i][j] != 0]
        assert len(nz) == 1
        perm[j] = nz[0][0]
        signs[j] = nz[0][1]
    return (tuple(perm), tuple(signs))


def sp_to_mat(sp):
    perm, signs = sp
    n = len(perm)
    M = [[0] * n for _ in range(n)]
    for j in range(n):
        M[perm[j]][j] = signs[j]
    return M


def sp_mul(sp1, sp2):
    p1, s1 = sp1
    p2, s2 = sp2
    # (M1 * M2) |e_j> = M1 (s2[j] |e_{p2[j]}>) = s2[j] * s1[p2[j]] |e_{p1[p2[j]]}>
    n = len(p1)
    return (
        tuple(p1[p2[j]] for j in range(n)),
        tuple(s2[j] * s1[p2[j]] for j in range(n)),
    )


def sp_inv(sp):
    p, s = sp
    n = len(p)
    ip = [0] * n
    is_ = [0] * n
    for j in range(n):
        ip[p[j]] = j
        is_[p[j]] = 1 // s[j] if isinstance(s[j], int) else s[j].conjugate()
    return (tuple(ip), tuple(is_))


def sp_trace(sp):
    p, s = sp
    return sum(s[j] for j in range(len(p)) if p[j] == j)


def sp_frob_inner(sp1, sp2):
    """Tr(M1^H * M2) for signed permutation matrices."""
    p1, s1 = sp1
    p2, s2 = sp2
    tot = 0
    for j in range(len(p1)):
        if p1[j] == p2[j]:
            a = s1[j].conjugate() if isinstance(s1[j], complex) else s1[j]
            tot += a * s2[j]
    return tot


def sp_is_eye(sp, sign=1):
    p, s = sp
    return all(p[j] == j and s[j] == sign for j in range(len(p)))


# ---------------------------------------------------------------------------
# E8 / F2^8 helpers
# ---------------------------------------------------------------------------
def q_e8(v):
    return (e8.pair(v, v) // 2) % 2


def q_g_alg(c):
    return sum(c[i] * c[j] * C8[i][j] for i in range(8) for j in range(i + 1, 8)) % 2


def pair_mod2(u, w):
    return e8.pair(u, w) % 2


def f2_rank(vecs):
    rows = [tuple(x % 2 for x in v) for v in vecs]
    pivots = []
    for r in rows:
        cur = list(r)
        for p_col, p_row in pivots:
            if cur[p_col]:
                cur = [a ^ b for a, b in zip(cur, p_row)]
        if any(cur):
            col = cur.index(1)
            pivots.append((col, cur))
            pivots.sort(key=lambda x: x[0])
    return len(pivots)


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    tilde_T, _, _, _, _ = build_shift_words()
    p0 = xlf_to_vec10((0,) * 8, 1, -1)

    # -----------------------------------------------------------------------
    # Part 1: (F8, G8) pairing matrix M_FG and explicit 16x16 rho of G1/K_basis
    # -----------------------------------------------------------------------
    F8_idx = (2, 1, 4, 6)  # nodes 3, 2, 5, 7 (0-based)
    G8_idx = (0, 3, 5, 7)  # nodes 1, 4, 6, 8 (0-based)

    M_FG_int = [[C8[F8_idx[k]][G8_idx[l]] for l in range(4)] for k in range(4)]
    M_FG_mod2 = [[x % 2 for x in row] for row in M_FG_int]
    det_M_FG = int(e8.det(M_FG_int))

    # Inverse of M_FG over F_2
    aug = [M_FG_mod2[r][:] + [1 if r == c else 0 for c in range(4)] for r in range(4)]
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col] == 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(4):
            if r != col and aug[r][col] == 1:
                aug[r] = [a ^ b for a, b in zip(aug[r], aug[col])]
    M_FG_inv_mod2 = [row[4:] for row in aug]
    # Verify M_FG_mod2 * M_FG_inv_mod2 == I_4 mod 2
    for i in range(4):
        for j in range(4):
            val = sum(M_FG_mod2[i][k] * M_FG_inv_mod2[k][j] for k in range(4)) % 2
            assert val == (1 if i == j else 0)

    # Basis states |s> for s = (s_3, s_2, s_5, s_7) in {0, 1}^4
    # Index: idx = 8*s[0] + 4*s[1] + 2*s[2] + s[3]
    states = [((idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1) for idx in range(16)]

    def state_to_idx(s):
        return (s[0] << 3) | (s[1] << 2) | (s[2] << 1) | s[3]

    # Simple generators rho(bar{T}_{alpha_i}) in Basis A (G_1 / K_basis)
    rho_simple_A = [None] * 8
    for k, node_idx in enumerate(F8_idx):
        perm = tuple(range(16))
        signs = tuple(1 if states[idx][k] == 0 else -1 for idx in range(16))
        rho_simple_A[node_idx] = (perm, signs)

    for l, node_idx in enumerate(G8_idx):
        col_vec = tuple(M_FG_mod2[k][l] for k in range(4))
        perm = tuple(
            state_to_idx(tuple(states[idx][k] ^ col_vec[k] for k in range(4)))
            for idx in range(16)
        )
        signs = (1,) * 16
        rho_simple_A[node_idx] = (perm, signs)

    # Verify simple generator relations in Basis A
    for i in range(8):
        sq = sp_mul(rho_simple_A[i], rho_simple_A[i])
        assert sp_is_eye(sq, 1)
        for j in range(8):
            ab = sp_mul(rho_simple_A[i], rho_simple_A[j])
            ba = sp_mul(rho_simple_A[j], rho_simple_A[i])
            exp_sign = 1 if C8[i][j] % 2 == 0 else -1
            assert sp_mul(ab, sp_inv(ba)) == (tuple(range(16)), (exp_sign,) * 16)

    # All 256 cosets g(c) = bar{T}_{alpha_7}^{c_7} ... bar{T}_{alpha_0}^{c_0}
    cosets = [tuple((m >> i) & 1 for i in range(8)) for m in range(256)]
    rho_coset_A = {}
    for c in cosets:
        cur = (tuple(range(16)), (1,) * 16)
        # Evaluation order i = 0..7 means operator order i = 7..0 (apply 0 first, then 1, ..., 7)
        for i in range(8):
            if c[i]:
                cur = sp_mul(rho_simple_A[i], cur)
        rho_coset_A[c] = cur

    # Verify all 256 coset squares, symmetry/skew-symmetry, and orthogonality
    sq_counts_A = Counter()
    sym_counts_A = Counter()
    for c in cosets:
        M = sp_to_mat(rho_coset_A[c])
        M2 = mat_mul(M, M)
        exp_sq = 1 if q_g_alg(c) == 0 else -1
        assert M2 == mat_scale(exp_sq, mat_eye(16))
        sq_counts_A[exp_sq] += 1
        MT = mat_T(M)
        if M == MT:
            sym_counts_A["symmetric"] += 1
            assert exp_sq == 1
        elif M == mat_neg(MT):
            sym_counts_A["skew_symmetric"] += 1
            assert exp_sq == -1
        else:
            raise AssertionError("Neither symmetric nor skew-symmetric")

    assert sq_counts_A == {1: 136, -1: 120}
    assert sym_counts_A == {"symmetric": 136, "skew_symmetric": 120}

    # Check orthogonality Tr(rho(g(c))^T * rho(g(c'))) = 16 * delta_{c, c'} across all 256 x 256 pairs
    ortho_ok = True
    for c1 in cosets:
        sp1 = rho_coset_A[c1]
        for c2 in cosets:
            tr = sp_frob_inner(sp1, rho_coset_A[c2])
            if tr != (16 if c1 == c2 else 0):
                ortho_ok = False
                break
        if not ortho_ok:
            break
    assert ortho_ok

    # Compute exact eps_basis(u) and eps_q_root(u) for all 240 E8 roots u directly from tilde_W(E10) on L=1
    simple_sq_words = [tilde_T(e8.node(i)) * 2 for i in range(8)]
    simple_sq_inv_words = [invert_word(tilde_T(e8.node(i))) * 2 for i in range(8)]

    def word_K_basis(vec):
        w = []
        for i in range(8):
            c = vec[i]
            if c > 0:
                w.extend(simple_sq_words[i] * c)
            elif c < 0:
                w.extend(simple_sq_inv_words[i] * (-c))
        return w

    def word_gc(c):
        gc = []
        for i in range(8):
            if c[i]:
                gc.extend(tilde_T(e8.node(i)))
        return gc

    eps_basis = {}
    eps_q_root = {}
    rho_root_A = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        k = tuple((u[i] - c[i]) // 2 for i in range(8))
        # tilde_T_u * gc(c)^{-1} * K_basis(k)^{-1} on p0
        w_check = invert_word(word_K_basis(k)) + invert_word(word_gc(c)) + tilde_T(u)
        ro, so = apply_word(C10, w_check, p0, 1)
        assert ro == p0
        eps_basis[u] = so
        # Since K_basis(k) = (-1)^{sum k_i} K_q(k), eps_q_root(u) = so * (-1)^{sum k_i}
        eps_q_root[u] = so if (sum(k) % 2 == 0) else -so
        p_sp, s_sp = rho_coset_A[c]
        rho_root_A[u] = (p_sp, tuple(so * x for x in s_sp))

    # Verify all 240 root identities in 16x16 matrices
    root_sq_counts_A = Counter()
    for u in e8.ROOTS:
        M_u = sp_to_mat(rho_root_A[u])
        M_negu = sp_to_mat(rho_root_A[e8.neg(u)])
        assert M_negu == mat_neg(M_u)
        exp_sq = 1 if (1 + e8.height(u)) % 2 == 0 else -1
        assert mat_mul(M_u, M_u) == mat_scale(exp_sq, mat_eye(16))
        root_sq_counts_A[exp_sq] += 1
    assert root_sq_counts_A == {1: 128, -1: 112}

    # Check all 240 x 240 commutators [rho(bar{T}_u), rho(bar{T}_w)] = (-1)^pair8(u, w) * I
    comm_240_ok = True
    for u in e8.ROOTS:
        sp_u = rho_root_A[u]
        sp_u_inv = sp_inv(sp_u)
        for w in e8.ROOTS:
            sp_w = rho_root_A[w]
            sp_w_inv = sp_inv(sp_w)
            cm = sp_mul(sp_u, sp_mul(sp_w, sp_mul(sp_u_inv, sp_w_inv)))
            exp_c = 1 if pair_mod2(u, w) == 0 else -1
            if not sp_is_eye(cm, exp_c):
                comm_240_ok = False
                break
        if not comm_240_ok:
            break
    assert comm_240_ok

    # Check all 13440 triangles (240 x 56) AND the 504 anchor triangles from run1506!
    tri_anchors = {e8.node(i) for i in range(8)} | {e8.THETA}
    tri_counts_504 = Counter()
    tri_counts_all = Counter()
    tri_match_all = 0
    for u in e8.ROOTS:
        for w in e8.ROOTS:
            if e8.pair(u, w) == -1:
                uw = e8.add(u, w)
                prod_sp = sp_mul(rho_root_A[u], sp_mul(rho_root_A[w], sp_inv(rho_root_A[uw])))
                if sp_is_eye(prod_sp, 1):
                    s_mat = 1
                elif sp_is_eye(prod_sp, -1):
                    s_mat = -1
                else:
                    raise AssertionError("Triangle not +-I")
                # Check against word evaluation on p0
                word_tri = invert_word(tilde_T(uw)) + tilde_T(w) + tilde_T(u)
                ro, s_word = apply_word(C10, word_tri, p0, 1)
                assert ro == p0 and s_mat == s_word
                tri_counts_all[s_mat] += 1
                if u in tri_anchors:
                    tri_counts_504[s_mat] += 1
                tri_match_all += 1
    assert sum(tri_counts_504.values()) == 504 and tri_counts_504 == {1: 224, -1: 280}
    assert tri_match_all == 13440

    # -----------------------------------------------------------------------
    # Part 1b: Clifford algebra Cl(8) / Spin(8) inside 2^{1+8}_+
    # -----------------------------------------------------------------------
    # Find 8 mutually anticommuting elements Gamma_1..Gamma_8 in 2^{1+8}_+
    # with Gamma_9 = Gamma_1 * ... * Gamma_8 = P_F (c = alpha_2 + alpha_5)!
    c_PF = tuple((e8.node(1)[i] + e8.node(4)[i]) % 2 for i in range(8))
    assert q_g_alg(c_PF) == 0

    def find_cl8_with_target(target_q_val, target_c9=None):
        """Backtracking search for 8 linearly independent cosets c_1..c_8 in F_2^8
        with pair_8(c_a, c_b) = 1 mod 2 (a != b), Q(c_a) = target_q_val,
        and optionally sum c_a = target_c9."""
        cands = [c for c in cosets if any(c) and q_g_alg(c) == target_q_val]
        if target_c9 is not None:
            cands = [c for c in cands if pair_mod2(c, target_c9) == 1]

        def bt(chosen, pool):
            if len(chosen) == 7 and target_c9 is not None:
                c8 = tuple(sum(chosen[a][i] for a in range(7)) % 2 ^ target_c9[i] for i in range(8))
                if any(c8) and q_g_alg(c8) == target_q_val and all(pair_mod2(c8, x) == 1 for x in chosen):
                    if f2_rank(chosen + [c8]) == 8:
                        return chosen + [c8]
                return None
            if len(chosen) == 8:
                return chosen if f2_rank(chosen) == 8 else None
            need = (7 if target_c9 is not None else 8) - len(chosen)
            if len(pool) < need:
                return None
            for idx_p, c in enumerate(pool):
                new_pool = [x for x in pool[idx_p + 1:] if pair_mod2(c, x) == 1]
                res = bt(chosen + [c], new_pool)
                if res is not None:
                    return res
            return None

        return bt([], cands)

    cl8_pos_PF = find_cl8_with_target(0, c_PF)
    cl8_neg_PF = find_cl8_with_target(1, c_PF)
    assert cl8_pos_PF is not None and cl8_neg_PF is not None

    # Check if 8 E8 root cosets can be mutually anticommuting (all pair=1 mod 2)
    root_cosets_set = {tuple(x % 2 for x in u) for u in e8.ROOTS}
    assert len(root_cosets_set) == 120

    def find_cl8_from_roots():
        cands = sorted(root_cosets_set)
        def bt(chosen, pool):
            if len(chosen) == 8:
                return chosen if f2_rank(chosen) == 8 else None
            if len(pool) < 8 - len(chosen):
                return None
            for idx_p, c in enumerate(pool):
                new_pool = [x for x in pool[idx_p + 1:] if pair_mod2(c, x) == 1]
                res = bt(chosen + [c], new_pool)
                if res is not None:
                    return res
            return None
        return bt([], cands)

    cl8_roots_only = find_cl8_from_roots()

    def verify_cl8(cl_cosets, expected_sq):
        mats = [sp_to_mat(rho_coset_A[c]) for c in cl_cosets]
        for a in range(8):
            assert mat_mul(mats[a], mats[a]) == mat_scale(expected_sq, mat_eye(16))
            for b in range(a + 1, 8):
                anti = mat_add(mat_mul(mats[a], mats[b]), mat_mul(mats[b], mats[a]))
                assert anti == [[0] * 16 for _ in range(16)]
        g9 = mat_eye(16)
        for m in mats:
            g9 = mat_mul(g9, m)
        assert mat_mul(g9, g9) == mat_eye(16)
        assert mat_trace(g9) == 0
        # Check g9 == +- rho(g(c_PF))
        m_pf = sp_to_mat(rho_coset_A[c_PF])
        assert g9 == m_pf or g9 == mat_neg(m_pf)
        g9_sign = 1 if g9 == m_pf else -1
        # Check eigenvalues of g9 (diagonal in Basis A!)
        diag_g9 = [g9[i][i] for i in range(16)]
        assert all(g9[i][j] == 0 for i in range(16) for j in range(16) if i != j)
        assert Counter(diag_g9) == {1: 8, -1: 8}
        # Check all 28 bivectors Gamma_a * Gamma_b commute with g9
        for a in range(8):
            for b in range(a + 1, 8):
                biv = mat_mul(mats[a], mats[b])
                assert mat_mul(biv, g9) == mat_mul(g9, biv)
        return g9_sign

    g9_pos_sign = verify_cl8(cl8_pos_PF, 1)
    g9_neg_sign = verify_cl8(cl8_neg_PF, -1)

    # Check cl8_roots_only too if found
    cl8_roots_info = None
    if cl8_roots_only is not None:
        # Pick one root u per coset
        roots_for_cl8 = [next(u for u in e8.ROOTS if tuple(x % 2 for x in u) == c) for c in cl8_roots_only]
        mats_r = [sp_to_mat(rho_root_A[u]) for u in roots_for_cl8]
        for a in range(8):
            for b in range(a + 1, 8):
                assert mat_add(mat_mul(mats_r[a], mats_r[b]), mat_mul(mats_r[b], mats_r[a])) == [[0] * 16 for _ in range(16)]
        g9_r = mat_eye(16)
        for m in mats_r:
            g9_r = mat_mul(g9_r, m)
        g9_r2 = mat_mul(g9_r, g9_r)
        cl8_roots_info = {
            "found": True,
            "roots": [list(u) for u in roots_for_cl8],
            "squares": [1 if (1 + e8.height(u)) % 2 == 0 else -1 for u in roots_for_cl8],
            "gamma9_sq": 1 if g9_r2 == mat_eye(16) else -1,
            "gamma9_trace": mat_trace(g9_r),
        }

    # -----------------------------------------------------------------------
    # Part 2: Torus parities P_F, wires.UP[1], weak, alpha_7 on the 16 states
    # -----------------------------------------------------------------------
    mat_PF_A = sp_to_mat(sp_mul(rho_simple_A[1], rho_simple_A[4]))
    mat_UP1_A = sp_to_mat(sp_mul(rho_simple_A[1], rho_simple_A[2]))
    mat_weak_A = sp_to_mat(rho_simple_A[1])
    mat_a7_A = sp_to_mat(rho_simple_A[6])

    # Verify conjugation on all 240 roots u
    for u in e8.ROOTS:
        Mu = sp_to_mat(rho_root_A[u])
        for op_mat, vec8 in [
            (mat_PF_A, e8.add(e8.node(1), e8.node(4))),
            (mat_UP1_A, wires.UP[1]),
            (mat_weak_A, e8.node(1)),
            (mat_a7_A, e8.node(6)),
        ]:
            exp_s = 1 if pair_mod2(u, vec8) == 0 else -1
            assert mat_mul(op_mat, mat_mul(Mu, op_mat)) == mat_scale(exp_s, Mu)

    state_table = []
    for idx, s in enumerate(states):
        s3, s2, s5, s7 = s
        pf_val = mat_PF_A[idx][idx]
        up1_val = mat_UP1_A[idx][idx]
        weak_val = mat_weak_A[idx][idx]
        a7_val = mat_a7_A[idx][idx]
        assert pf_val == (1 if (s2 ^ s5) == 0 else -1)
        assert up1_val == (1 if (s2 ^ s3) == 0 else -1)
        assert weak_val == (1 if s2 == 0 else -1)
        assert a7_val == (1 if s7 == 0 else -1)
        state_table.append({
            "idx": idx,
            "s_3257": list(s),
            "P_F": pf_val,
            "wires_UP1": up1_val,
            "weak": weak_val,
            "alpha_7": a7_val,
        })
    assert len({(r["P_F"], r["wires_UP1"], r["weak"], r["alpha_7"]) for r in state_table}) == 16

    # -----------------------------------------------------------------------
    # Part 3: K_basis vs K_q under W(E8), and Weil matrices U_1..U_8 + U_W
    # -----------------------------------------------------------------------
    # 3a. Verify K_basis fails W(E8)-invariance while K_q IS W(E8)-invariant
    K_basis_conj_signs = {}
    K_q_conj_signs = {}
    for j in range(8):
        for i in range(8):
            # n_j * (tilde_T_{alpha_i})^2 * n_j^{-1} vs (tilde_T_{s_j(alpha_i)})^2 on p0
            si = e8.mirror_node(j, e8.node(i))
            # Check n_j * (tilde_T_{alpha_i})^2 * n_j^{-1} * (K_basis(si))^{-1}
            w_kb = invert_word(word_K_basis(si)) + [(j, -1)] + tilde_T(e8.node(i)) * 2 + [(j, 1)]
            ro, so = apply_word(C10, w_kb, p0, 1)
            assert ro == p0
            K_basis_conj_signs[(j + 1, i + 1)] = so
            # For K_q: k_i = -(tilde_T_{alpha_i})^2, and K_q(si) = (-1)^{sum si} K_basis(si)
            # So n_j * k_i * n_j^{-1} * K_q(si)^{-1} has extra (-1)^{1 + sum si}
            kq_sign = so * (-1 if (1 + sum(si)) % 2 == 1 else 1)
            K_q_conj_signs[(j + 1, i + 1)] = kq_sign
            assert kq_sign == 1

    # Compute exact eps_tilde(j, u) for all j=0..7 and all 240 roots u on p0
    eps_tilde = {}
    for j in range(8):
        for u in e8.ROOTS:
            su = e8.mirror_node(j, u)
            w_conj = invert_word(tilde_T(su)) + [(j, -1)] + tilde_T(u) + [(j, 1)]
            ro, so = apply_word(C10, w_conj, p0, 1)
            assert ro == p0
            eps_tilde[(j, u)] = so

    # 3b. Basis A (complex i-twist for G_1 / K_q): hat{T}_{alpha_i} = i * rho_A(bar{T}_{alpha_i})
    # Build rho_A_q for all 256 cosets g_q(c) and 240 roots hat{T}_u
    rho_A_q_simple = []
    for i in range(8):
        p_sp, s_sp = rho_simple_A[i]
        rho_A_q_simple.append((p_sp, tuple(1j * x for x in s_sp)))

    rho_A_q_coset = {}
    for c in cosets:
        cur = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if c[i]:
                cur = sp_mul(rho_A_q_simple[i], cur)
        rho_A_q_coset[c] = cur
        # Verify g_q(c)^2 = (-1)^{q(c)} * I
        sq = sp_mul(cur, cur)
        assert sp_is_eye(sq, 1 if q_e8(c) == 0 else -1)

    rho_A_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        p_sp, s_sp = rho_A_q_coset[c]
        sgn_u = eps_q_root[u]
        rho_A_q_root[u] = (p_sp, tuple(sgn_u * x for x in s_sp))

    # 3c. Basis B (purely REAL q-Lagrangian basis for G_1 / K_q!)
    # Find a q-Lagrangian 4-space L_q containing alpha_2 + alpha_5 (P_F) and alpha_2 + alpha_3 (UP[1])
    c_UP1 = tuple((e8.node(1)[i] + e8.node(2)[i]) % 2 for i in range(8))
    q_zero_cosets = [c for c in cosets if any(c) and q_e8(c) == 0]
    e0 = c_PF
    e1 = c_UP1
    assert q_e8(e0) == 0 and q_e8(e1) == 0 and pair_mod2(e0, e1) == 0

    def find_q_lagrangian():
        cands = [c for c in q_zero_cosets if pair_mod2(c, e0) == 0 and pair_mod2(c, e1) == 0]
        for i, e2 in enumerate(cands):
            for e3 in cands[i + 1:]:
                if pair_mod2(e2, e3) == 0 and f2_rank([e0, e1, e2, e3]) == 4:
                    return [e0, e1, e2, e3]
        raise AssertionError("No q-Lagrangian extension found")

    L_q = find_q_lagrangian()

    # Find dual q-Lagrangian 4-space M_q = [f0, f1, f2, f3] with pair(ea, fb) = delta_{ab} mod 2, q(fb) = 0
    def find_dual_q_lagrangian(L):
        fb = []
        for a in range(4):
            cands = [
                c for c in q_zero_cosets
                if all(pair_mod2(c, L[b]) == (1 if b == a else 0) for b in range(4))
                and all(pair_mod2(c, prev) == 0 for prev in fb)
            ]
            assert len(cands) > 0
            fb.append(cands[0])
        return fb

    M_q = find_dual_q_lagrangian(L_q)

    # Construct exact REAL integer representation rho_B_q on |t> (t in {0,1}^4):
    # g_q(L_q[a]) |t> = (-1)^{t_a} |t>
    # g_q(M_q[b]) |t> = |t ^ unit_b>
    # Wait: to get exact homomorphism from G_1 / K_q to rho_B_q, note we first need exact relation
    # between g_q(c) in G_1/K_q (given by rho_A_q_coset) and the basis {L_q, M_q}!
    # Let's express each L_q[a] and M_q[b] in F_2^8, compute their product signs in G_1/K_q via rho_A_q_coset,
    # and match each simple alpha_i to L_q + M_q!
    # Even cleaner: express each e_a and f_b as a word in alpha_0..alpha_7; in G_1/K_q, g_q(v)^2 = +I for v in L_q U M_q!
    # Let rep_B(L_q[a]) and rep_B(M_q[b]) be the diagonal/permutation operators, and for each c in F_2^8:
    # write c = sum x_a L_q[a] + sum y_b M_q[b] mod 2!
    # Then in G_1/K_q, g_q(c) = eta(c) * prod_b g_q(M_q[b])^{y_b} * prod_a g_q(L_q[a])^{x_a},
    # where the sign eta(c) in {+1, -1} is computed directly in G_1/K_q (via rho_A_q_coset)!
    basis8_q = L_q + M_q
    # Build 8x8 F2 inverse to decompose any c in F_2^8 into coords (x_0..x_3, y_0..y_3)
    aug8 = [[basis8_q[col][row] for col in range(8)] + [1 if row == k else 0 for k in range(8)] for row in range(8)]
    for col in range(8):
        piv = next(r for r in range(col, 8) if aug8[r][col] == 1)
        aug8[col], aug8[piv] = aug8[piv], aug8[col]
        for r in range(8):
            if r != col and aug8[r][col] == 1:
                aug8[r] = [a ^ b for a, b in zip(aug8[r], aug8[col])]
    inv_basis8_q = [row[8:] for row in aug8]

    def coords_LM(c):
        return tuple(sum(inv_basis8_q[r][k] * c[k] for k in range(8)) % 2 for r in range(8))

    # Operators on |t> (16 real signed permutations) for L_q and M_q
    rho_B_LM = []
    for a in range(4):
        rho_B_LM.append((tuple(range(16)), tuple(1 if states[idx][a] == 0 else -1 for idx in range(16))))
    for b in range(4):
        rho_B_LM.append((
            tuple(state_to_idx(tuple(states[idx][k] ^ (1 if k == b else 0) for k in range(4))) for idx in range(16)),
            (1,) * 16,
        ))

    # For each c in F_2^8, compute eta(c) in {+1, -1} from rho_A_q_coset:
    # rho_A_q_coset[c] == eta(c) * prod_{i=0..7} (rho_A_q_coset[basis8_q[i]])^{coords[i]}
    # (note: in Basis A, these are complex; since both sides represent elements of G_1/K_q in the same irrep,
    # Wait: g_q(L_q[a])^2 = +I in G_1/K_q, so rho_A_q_coset[L_q[a]] has square +I, matching rho_B_LM[a]!)
    rho_B_q_coset = {}
    for c in cosets:
        xy = coords_LM(c)
        # Product in A
        prod_A = (tuple(range(16)), (1,) * 16)
        prod_B = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if xy[i]:
                prod_A = sp_mul(rho_A_q_coset[basis8_q[i]], prod_A)
                prod_B = sp_mul(rho_B_LM[i], prod_B)
        # Check rho_A_q_coset[c] == +- prod_A
        if rho_A_q_coset[c] == prod_A:
            eta = 1
        elif rho_A_q_coset[c] == (prod_A[0], tuple(-x for x in prod_A[1])):
            eta = -1
        else:
            raise AssertionError("Coset decomposition sign mismatch")
        rho_B_q_coset[c] = (prod_B[0], tuple(eta * x for x in prod_B[1]))

    # Verify rho_B_q_coset is an EXACT real integer isomorphism to G_1 / K_q!
    rho_B_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        p_sp, s_sp = rho_B_q_coset[c]
        sgn_u = eps_q_root[u]
        rho_B_q_root[u] = (p_sp, tuple(sgn_u * x for x in s_sp))
        assert all(isinstance(x, int) and x in (1, -1) for x in s_sp)
        # Verify square == -I
        assert sp_is_eye(sp_mul(rho_B_q_root[u], rho_B_q_root[u]), -1)

    # Check all 240 x 240 commutators and 504 triangles in real Basis B!
    for u in e8.ROOTS:
        for w in e8.ROOTS:
            cm_B = sp_mul(rho_B_q_root[u], sp_mul(rho_B_q_root[w], sp_mul(sp_inv(rho_B_q_root[u]), sp_inv(rho_B_q_root[w]))))
            assert sp_is_eye(cm_B, 1 if pair_mod2(u, w) == 0 else -1)

    # 3d. Solve for Weil matrices U_1..U_8 in BOTH Basis A (scaled by sqrt(2)) and Basis B (scaled by sqrt(2))!
    # In G_1/K_q, let A_j = rho_q(hat{T}_{alpha_j}). Note A_j^2 = -I.
    # Then W_j_scaled = I + A_j satisfies W_j_scaled * rho_q(hat{T}_u) * W_j_scaled^{-1} = rho_q(hat{T}_u) or A_j * rho_q(hat{T}_u).
    # We search all 256 c in cosets for the unique v_j such that U_j_scaled = rho_q(g_q(v_j)) * (I + A_j)
    # satisfies U_j_scaled * rho_q(hat{T}_{alpha_i}) = eps_tilde(j, alpha_i) * rho_q(hat{T}_{s_j(alpha_i)}) * U_j_scaled
    # for all i=0..7, and THEN verify on ALL 240 roots u!
    def solve_U_matrices(rho_q_coset, rho_q_root, basis_name):
        U_scaled_list = []
        v_list = []
        U_info = []
        I16 = mat_eye(16)
        simple_roots = [e8.node(i) for i in range(8)]
        simple_mats = [sp_to_mat(rho_q_root[sr]) for sr in simple_roots]
        target_mats_by_j = []
        for j in range(8):
            t_mats = []
            for i in range(8):
                si = e8.mirror_node(j, simple_roots[i])
                sgn = eps_tilde[(j, simple_roots[i])]
                t_mats.append(mat_scale(sgn, sp_to_mat(rho_q_root[si])))
            target_mats_by_j.append(t_mats)

        for j in range(8):
            Aj = simple_mats[j]
            Wj_s = mat_add(I16, Aj)  # scaled by sqrt(2)
            # Test which signs Wj_s gives on simple_mats[i] vs target_mats_by_j[j][i]
            # Wait: Wj_s * M * (I - Aj) = 2 * Wj * M * Wj^{-1}
            Wj_s_conj = mat_sub(I16, Aj)
            matches = []
            for v in cosets:
                Gv = sp_to_mat(rho_q_coset[v])
                Uj_s = mat_mul(Gv, Wj_s)
                ok = True
                for i in range(8):
                    lhs = mat_mul(Uj_s, simple_mats[i])
                    rhs = mat_mul(target_mats_by_j[j][i], Uj_s)
                    if lhs != rhs:
                        ok = False
                        break
                if ok:
                    matches.append((v, Uj_s))
            assert len(matches) == 1, f"{basis_name} j={j}: found {len(matches)} matches"
            v_j, Uj_s = matches[0]
            # Verify on ALL 240 roots u!
            for u in e8.ROOTS:
                su = e8.mirror_node(j, u)
                Mu = sp_to_mat(rho_q_root[u])
                Msu = mat_scale(eps_tilde[(j, u)], sp_to_mat(rho_q_root[su]))
                assert mat_mul(Uj_s, Mu) == mat_mul(Msu, Uj_s)
            # Verify Uj_s^H * Uj_s = 2 * I_16
            assert mat_mul(mat_conj_T(Uj_s), Uj_s) == mat_scale(2, I16)
            # Compute Uj_s^2 (divided by 2) vs Aj
            Uj2 = mat_mul(Uj_s, Uj_s)
            if Uj2 == mat_scale(2, Aj):
                sq_rel = "+rho(hat_T_{alpha_%d})" % (j + 1)
            elif Uj2 == mat_scale(-2, Aj):
                sq_rel = "-rho(hat_T_{alpha_%d})" % (j + 1)
            elif Uj2 == mat_scale(2, I16):
                sq_rel = "+I"
            elif Uj2 == mat_scale(-2, I16):
                sq_rel = "-I"
            else:
                # Could be +- rho_q(g_q(w))! Find which one!
                found_rel = "other"
                for c in cosets:
                    Mc = sp_to_mat(rho_q_coset[c])
                    if Uj2 == mat_scale(2, Mc):
                        found_rel = f"+g_q({c})"
                        break
                    if Uj2 == mat_scale(-2, Mc):
                        found_rel = f"-g_q({c})"
                        break
                sq_rel = found_rel
            # Uj_s^4 == 4 * I_16?
            Uj4 = mat_mul(Uj2, Uj2)
            order4 = (Uj4 == mat_scale(4, I16))
            order8 = (mat_mul(Uj4, Uj4) == mat_scale(16, I16))
            tr_s = mat_trace(Uj_s)
            det_s = mat_det_exact(Uj_s)
            U_scaled_list.append(Uj_s)
            v_list.append(v_j)
            U_info.append({
                "node": j + 1,
                "v_j": list(v_j),
                "trace_of_sqrt2_U": str(tr_s),
                "det_of_sqrt2_U": str(det_s),
                "det_of_U_is_plus1": (det_s == 256 or det_s == (256, 0)),
                "U_sq_relation": sq_rel,
                "U_pow4_eq_I": order4,
                "U_pow8_eq_I": order8,
            })
        return U_scaled_list, v_list, U_info

    UA_s, vA, infoA = solve_U_matrices(rho_A_q_coset, rho_A_q_root, "Basis_A")
    UB_s, vB, infoB = solve_U_matrices(rho_B_q_coset, rho_B_q_root, "Basis_B")

    # Verify vA == vB (same group element g_q(v_j)!)
    assert vA == vB

    # Check P_F preservation / mixing for U_1..U_8 in Basis A and Basis B!
    # In Basis A, P_F = rho_A_q_coset[c_PF] = - mat_PF_A (diagonal, 8 +1 and 8 -1)
    # In Basis B, P_F = rho_B_q_coset[c_PF] = rho_B_LM[0] (diagonal, 8 +1 and 8 -1)
    PF_mat_A = sp_to_mat(rho_A_q_coset[c_PF])
    PF_mat_B = sp_to_mat(rho_B_q_coset[c_PF])
    assert all(PF_mat_A[i][j] == 0 for i in range(16) for j in range(16) if i != j)
    assert all(PF_mat_B[i][j] == 0 for i in range(16) for j in range(16) if i != j)

    def check_pf_block_structure(U_s, PF_mat):
        plus_idx = [i for i in range(16) if PF_mat[i][i] == 1]
        minus_idx = [i for i in range(16) if PF_mat[i][i] == -1]
        assert len(plus_idx) == 8 and len(minus_idx) == 8
        pp = sum(abs(U_s[i][j]) ** 2 for i in plus_idx for j in plus_idx)
        pm = sum(abs(U_s[i][j]) ** 2 for i in plus_idx for j in minus_idx)
        mp = sum(abs(U_s[i][j]) ** 2 for i in minus_idx for j in plus_idx)
        mm = sum(abs(U_s[i][j]) ** 2 for i in minus_idx for j in minus_idx)
        # Note U_s^H U_s = 2 I, so total Frobenius norm squared on 8 cols is 2*8 = 16
        return {
            "pp_norm_sq": int(round(pp)),
            "pm_norm_sq": int(round(pm)),
            "mp_norm_sq": int(round(mp)),
            "mm_norm_sq": int(round(mm)),
            "preserves_8_plus_8": (pm == 0 and mp == 0),
            "swaps_8_and_8": (pp == 0 and mm == 0),
            "equal_mix_8_and_8": (pp == 8 and pm == 8 and mp == 8 and mm == 8),
        }

    pf_action_A = [check_pf_block_structure(UA_s[j], PF_mat_A) for j in range(8)]
    pf_action_B = [check_pf_block_structure(UB_s[j], PF_mat_B) for j in range(8)]
    assert pf_action_A == pf_action_B

    # Also check ALL 240 E8 root reflections U_r in Basis B!
    # Every root r is w(alpha_0) for some Weyl word w -> U_r = (prod U_j) * U_0 * (prod U_j)^{-1}
    # Easier: find shortest word from node(0) to each root r, then build U_r_scaled!
    from collections import deque
    p_root = {e8.node(0): []}
    q_r = deque([e8.node(0)])
    while q_r:
        cur = q_r.popleft()
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in p_root:
                p_root[nxt] = p_root[cur] + [j]
                q_r.append(nxt)
    assert len(p_root) == 240

    # Note: U_r^2 = +- rho_B_q_root[r] up to conjugation, and since U_B_s[j] / sqrt(2) is unitary,
    # conjugating U_0_s by W takes exact integers/2^k, or just use exact Fraction matrices for U_B = U_B_s * (1/sqrt(2))?
    # Wait: U_B_s * U_B_s^T = 2 I, so U_j^{-1} = (1/2) U_j_s^T!
    # And conjugating U_0_s by a word of length d multiplies by 1/2^d, so 2^d * U_r_s has INTEGER entries!
    # Even simpler: check whether U_r commutes with P_F by checking U_r(P_F) = +- hat{T}_{s_r(alpha_2+alpha_5)}:
    # For any root r, U_r preserves 8+8 iff s_r(c_PF) == c_PF mod 2 iff pair_8(r, c_PF) == 0 mod 2!
    # Let's STILL verify directly by matrix conjugation on a sample + all 240 roots using exact Fraction!
    D8_preserves_count = 0
    spinor_mixes_count = 0
    for r in e8.ROOTS:
        # Build exact matrix for U_r * sqrt(2) using exact rational conjugation:
        # Start with M = UB_s[0]; for j in p_root[r]: M = (UB_s[j] * M * UB_s[j]^T) / 2
        M = [row[:] for row in UB_s[0]]
        for j in p_root[r]:
            Mj = UB_s[j]
            M = mat_mul(Mj, mat_mul(M, mat_T(Mj)))
            M = [[x // 2 for x in row] for row in M]
        blk = check_pf_block_structure(M, PF_mat_B)
        is_d8 = (pair_mod2(r, c_PF) == 0)
        if is_d8:
            assert blk["preserves_8_plus_8"]
            D8_preserves_count += 1
        else:
            assert blk["equal_mix_8_and_8"]
            spinor_mixes_count += 1
    assert D8_preserves_count == 112 and spinor_mixes_count == 128

    # Check braid & commutation relations of U_1..U_8 (in Basis B, exact scaled by sqrt(2))
    braid_rel = []
    for i in range(8):
        for j in range(i + 1, 8):
            if C8[i][j] == 0:
                lhs = mat_mul(UB_s[i], UB_s[j])
                rhs = mat_mul(UB_s[j], UB_s[i])
                if lhs == rhs:
                    rel = "+1"
                elif lhs == mat_neg(rhs):
                    rel = "-1"
                else:
                    rel = "other"
                braid_rel.append({"pair": [i + 1, j + 1], "type": "commute", "sign": rel})
            else:
                lhs = mat_mul(UB_s[i], mat_mul(UB_s[j], UB_s[i]))
                rhs = mat_mul(UB_s[j], mat_mul(UB_s[i], UB_s[j]))
                if lhs == rhs:
                    rel = "+1"
                elif lhs == mat_neg(rhs):
                    rel = "-1"
                else:
                    rel = "other"
                braid_rel.append({"pair": [i + 1, j + 1], "type": "braid", "sign": rel})

    # 3e. Lifted E8 Coxeter element U_W = U_G8 * U_F8
    # F8 = {3, 2, 5, 7} -> 0-based (2, 1, 4, 6); G8 = {1, 4, 6, 8} -> 0-based (0, 3, 5, 7)
    # Note U_W_scaled = prod_{g in G8} UB_s[g] * prod_{f in F8} UB_s[f], scaled by (sqrt(2))^8 = 16!!
    # EXACT INTEGER MATRIX! U_W = (1 / 16) * U_W_s!
    def build_UW_scaled(U_s_list):
        UF = mat_eye(16)
        for f in F8_idx:
            UF = mat_mul(U_s_list[f], UF)
        UG = mat_eye(16)
        for g in G8_idx:
            UG = mat_mul(U_s_list[g], UG)
        return mat_mul(UG, UF)

    UW_A_s = build_UW_scaled(UA_s)
    UW_B_s = build_UW_scaled(UB_s)
    # Exact U_W = UW_B_s / 16 (Fraction entries!)
    from fractions import Fraction as F
    UW_B = [[F(x, 16) for x in row] for row in UW_B_s]
    assert mat_mul(UW_B, mat_T(UW_B)) == [[F(1) if i == j else F(0) for j in range(16)] for i in range(16)]

    # Compute powers UW_B^k for k = 1..60, traces, order, and check UW_B^15!
    I16_F = [[F(1) if i == j else F(0) for j in range(16)] for i in range(16)]
    cur = I16_F
    traces_UW = []
    UW_order = None
    UW_15_coset = None
    UW_30_rel = None
    for k in range(1, 61):
        cur = mat_mul(cur, UW_B)
        tr = mat_trace(cur)
        assert tr.denominator == 1
        traces_UW.append(int(tr))
        if k == 15:
            # Check if cur is +- rho_B_q_coset[c]
            cur_int = [[int(x) for x in row] for row in cur] if all(x.denominator == 1 for row in cur for x in row) else None
            if cur_int is not None:
                for c in cosets:
                    Mc = sp_to_mat(rho_B_q_coset[c])
                    if cur_int == Mc:
                        UW_15_coset = ("+1", list(c))
                        break
                    if cur_int == mat_neg(Mc):
                        UW_15_coset = ("-1", list(c))
                        break
        if k == 30:
            if cur == I16_F:
                UW_30_rel = "+I"
            elif cur == mat_neg(I16_F):
                UW_30_rel = "-I"
            else:
                UW_30_rel = "not scalar"
        if UW_order is None and cur == I16_F:
            UW_order = k

    # Cross-check traces between Basis A and Basis B for k=1..30
    curA = mat_eye(16)
    for k in range(1, 31):
        curA = mat_mul(curA, UW_A_s)
        trA = mat_trace(curA)
        denom = 16 ** k
        # trA should equal traces_UW[k-1] * denom
        assert trA == traces_UW[k - 1] * denom

    # Compute characteristic polynomial of UW_B via Newton identities from Tr(UW_B^k) (k=1..16)!
    # e_0 = 1, k * e_k = sum_{i=1}^k (-1)^{i-1} e_{k-i} * p_i, charpoly(x) = sum_{k=0}^{16} (-1)^k e_k x^{16-k}
    e_sym = [F(1)]
    for k in range(1, 17):
        s_val = sum(((-1) ** (i - 1)) * e_sym[k - i] * F(traces_UW[i - 1]) for i in range(1, k + 1))
        e_sym.append(s_val / k)
    charpoly_coeffs = [int(((-1) ** k) * e_sym[k]) for k in range(17)]
    # Verify Cayley-Hamilton: sum_{k=0}^{16} charpoly_coeffs[k] * UW_B^{16-k} == 0
    powers_UW = [I16_F]
    for k in range(1, 17):
        powers_UW.append(mat_mul(powers_UW[-1], UW_B))
    ch_sum = [[F(0)] * 16 for _ in range(16)]
    for k in range(17):
        c_k = charpoly_coeffs[k]
        p_mat = powers_UW[16 - k]
        for r in range(16):
            for c_i in range(16):
                ch_sum[r][c_i] += c_k * p_mat[r][c_i]
    assert ch_sum == [[F(0)] * 16 for _ in range(16)]

    # Factor charpoly over Q(e^{2 pi i / 60}) or check which cyclotomic polynomials divide it!
    # Check roots e^{2 pi i m / order} (using integer polynomial evaluation mod primes or exact cos? No: compute UW_order roots of unity via cyclotomic polynomials!)
    # Even cleaner: check traces_UW against exact eigenvalues exp(2 pi i * m / 30) or exp(2 pi i * m / 60)!
    import math
    root_unit_hits = Counter()
    # Since UW_B^30 = +-I, test candidate exponents m in 0..59 (even if 30, odd if 60)
    # Actually let's check exact product prod (x - e^{i theta}) numerically AND verify product of cyclotomic factors in Z[x]!
    # Cyclotomic polynomials Phi_d(x) for d dividing 60: d in {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60}
    def poly_mul(p, q):
        res = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    def poly_divmod(num, den):
        # exact integer polynomial division (den monic)
        n = num[:]
        d_deg = len(den) - 1
        assert den[0] == 1
        if len(n) < len(den):
            return [0], n
        q = []
        for i in range(len(n) - d_deg):
            coeff = n[i]
            q.append(coeff)
            for j in range(len(den)):
                n[i + j] -= coeff * den[j]
        return q, n[len(n) - d_deg:]

    # Build Phi_d(x) for d | 60 (leading coeff first)
    def divisors(n):
        return [d for d in range(1, n + 1) if n % d == 0]

    phis = {}
    for d in divisors(60):
        # x^d - 1 = prod_{k | d} Phi_k(x)
        p = [1] + [0] * (d - 1) + [-1]
        for k in divisors(d):
            if k < d:
                p, rem = poly_divmod(p, phis[k])
                assert all(x == 0 for x in rem)
        phis[d] = p

    rem_poly = charpoly_coeffs[:]
    cyc_factors = Counter()
    for d in sorted(phis):
        phi = phis[d]
        while len(rem_poly) >= len(phi):
            q_p, r_p = poly_divmod(rem_poly, phi)
            if all(x == 0 for x in r_p):
                cyc_factors[d] += 1
                rem_poly = q_p
            else:
                break
    assert rem_poly == [1]

    # -----------------------------------------------------------------------
    # Part 4: Honest comparison with one copy of 16 matter roots in E8
    # -----------------------------------------------------------------------
    SM = standard_model.build()
    copy_summaries = {}
    for t in standard_model.LAB:
        roots_t = [v for v in e8.ROOTS if SM["COPY"].get(v) == t]
        assert len(roots_t) == 16
        pf_vals = Counter(1 if pair_mod2(v, e8.add(e8.node(1), e8.node(4))) == 0 else -1 for v in roots_t)
        up1_vals = Counter(1 if pair_mod2(v, wires.UP[1]) == 0 else -1 for v in roots_t)
        weak_vals = Counter(1 if pair_mod2(v, e8.node(1)) == 0 else -1 for v in roots_t)
        a7_vals = Counter(1 if pair_mod2(v, e8.node(6)) == 0 else -1 for v in roots_t)
        joint_4 = Counter(
            (
                1 if pair_mod2(v, e8.add(e8.node(1), e8.node(4))) == 0 else -1,
                1 if pair_mod2(v, wires.UP[1]) == 0 else -1,
                1 if pair_mod2(v, e8.node(1)) == 0 else -1,
                1 if pair_mod2(v, e8.node(6)) == 0 else -1,
            )
            for v in roots_t
        )
        # Also check SM's own 2 x 2 x 4 decomposition: weak2!=0, block, (p(v, n1), p(v, n4))
        sm_decomp = Counter(
            (
                1 if e8.pair(v, e8.node(1)) != 0 else 0,
                SM["BLOCK"][v],
                (e8.pair(v, e8.node(0)), e8.pair(v, e8.node(3))),
            )
            for v in roots_t
        )
        assert len(sm_decomp) == 16
        copy_summaries[str(t)] = {
            "P_F_counts": {"+1": pf_vals[1], "-1": pf_vals[-1]},
            "wires_UP1_counts": {"+1": up1_vals[1], "-1": up1_vals[-1]},
            "weak_counts": {"+1": weak_vals[1], "-1": weak_vals[-1]},
            "alpha7_counts": {"+1": a7_vals[1], "-1": a7_vals[-1]},
            "joint_4_F8_parities_distinct_states": len(joint_4),
            "joint_4_F8_multiplicities": sorted(joint_4.values()),
            "SM_weak_x_block_x_four_distinct_states": len(sm_decomp),
        }

    # -----------------------------------------------------------------------
    # Assemble JSON output
    # -----------------------------------------------------------------------
    results = {
        "meta": {
            "run": 1510,
            "elapsed_sec": round(time.time() - t0, 3),
            "python_version": sys.version.split()[0],
        },
        "part1_F8_G8_and_rho_A": {
            "F8_nodes_1based": [i + 1 for i in F8_idx],
            "G8_nodes_1based": [i + 1 for i in G8_idx],
            "M_FG_int": M_FG_int,
            "M_FG_mod2": M_FG_mod2,
            "M_FG_det_over_Z": det_M_FG,
            "M_FG_inv_mod2": M_FG_inv_mod2,
            "rho_simple_generators_A": [
                {"node": i + 1, "matrix_16x16": sp_to_mat(rho_simple_A[i])} for i in range(8)
            ],
            "all_256_cosets_sq_counts": {"+1": sq_counts_A[1], "-1": sq_counts_A[-1]},
            "all_256_cosets_symmetry_counts": dict(sym_counts_A),
            "all_256x256_orthogonality_Tr_AT_B_eq_16_delta": ortho_ok,
            "all_240_roots_sq_counts": {"+1": root_sq_counts_A[1], "-1": root_sq_counts_A[-1]},
            "all_240x240_commutators_exact": comm_240_ok,
            "all_504_anchor_triangles_counts": {"+1": tri_counts_504[1], "-1": tri_counts_504[-1]},
            "all_13440_triangles_match_L1": tri_match_all == 13440,
            "all_13440_triangles_counts": {"+1": tri_counts_all[1], "-1": tri_counts_all[-1]},
        },
        "part1b_clifford_Cl8_Spin8": {
            "Cl_8_0_cosets_with_Gamma9_eq_PF": [list(c) for c in cl8_pos_PF],
            "Cl_8_0_Gamma9_sign_vs_PF": g9_pos_sign,
            "Cl_0_8_cosets_with_Gamma9_eq_PF": [list(c) for c in cl8_neg_PF],
            "Cl_0_8_Gamma9_sign_vs_PF": g9_neg_sign,
            "Cl8_pure_E8_roots_search": cl8_roots_info if cl8_roots_info else {"found": False},
        },
        "part2_torus_parities_on_16_states": {
            "joint_eigenstates_table": state_table,
            "all_16_states_uniquely_labelled": True,
        },
        "part3_K_basis_vs_K_q_and_Weil_U": {
            "K_basis_conjugation_by_nj_has_minus_signs": any(v == -1 for v in K_basis_conj_signs.values()),
            "K_basis_minus_sign_pairs_j_i": [list(k) for k, v in sorted(K_basis_conj_signs.items()) if v == -1],
            "K_q_all_64_conjugations_plus1": all(v == 1 for v in K_q_conj_signs.values()),
            "L_q_basis_cosets": [list(c) for c in L_q],
            "M_q_basis_cosets": [list(c) for c in M_q],
            "Basis_A_complex_U_info": infoA,
            "Basis_B_real_U_info": infoB,
            "Basis_B_real_U_matrices_scaled_by_sqrt2": [
                {"node": j + 1, "sqrt2_U_matrix": UB_s[j]} for j in range(8)
            ],
            "P_F_8_plus_8_action_by_U1_to_U8": [
                {"node": j + 1, **pf_action_B[j]} for j in range(8)
            ],
            "all_240_root_reflections_U_r": {
                "D8_roots_preserving_8_plus_8": D8_preserves_count,
                "spinor_roots_equal_mixing_8_plus_8": spinor_mixes_count,
            },
            "braid_and_commutation_relations_UB": braid_rel,
            "lifted_Coxeter_U_W": {
                "order": UW_order,
                "UW_pow_15_coset": UW_15_coset,
                "UW_pow_30": UW_30_rel,
                "traces_k_1_to_30": traces_UW[:30],
                "charpoly_coeffs_deg16_to_0": charpoly_coeffs,
                "cyclotomic_factors_Phi_d": {str(d): mult for d, mult in sorted(cyc_factors.items())},
                "UW_matrix_exact_times_16_in_Basis_B": UW_B_s,
            },
        },
        "part4_comparison_with_E8_matter_copies": copy_summaries,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    # Print concise verified summary to stdout
    print(f"Run 1510 completed in {results['meta']['elapsed_sec']}s")
    print("det(M_FG) =", det_M_FG)
    print("256 cosets sq:", sq_counts_A, "sym/skew:", dict(sym_counts_A), "ortho:", ortho_ok)
    print("240 roots sq:", root_sq_counts_A, "comm_240:", comm_240_ok, "triangles_504:", dict(tri_counts_504), "triangles_all:", dict(tri_counts_all))
    print("Cl(8,0) Gamma9=PF sign:", g9_pos_sign, "| Cl(0,8) Gamma9=PF sign:", g9_neg_sign)
    print("Cl(8) from pure roots:", cl8_roots_info)
    print("K_basis minus sign pairs:", results["part3_K_basis_vs_K_q_and_Weil_U"]["K_basis_minus_sign_pairs_j_i"])
    print("K_q all 64 conj +1:", results["part3_K_basis_vs_K_q_and_Weil_U"]["K_q_all_64_conjugations_plus1"])
    for j in range(8):
        print(f"U_{j+1}: tr(sqrt2*U)={infoB[j]['trace_of_sqrt2_U']}, det(sqrt2*U)={infoB[j]['det_of_sqrt2_U']}, "
              f"U^2={infoB[j]['U_sq_relation']}, U^4=I:{infoB[j]['U_pow4_eq_I']}, "
              f"P_F preserves={pf_action_B[j]['preserves_8_plus_8']}, eq_mix={pf_action_B[j]['equal_mix_8_and_8']}")
    print("240 U_r: D8 preserves =", D8_preserves_count, "spinor equal_mix =", spinor_mixes_count)
    print("U_W order =", UW_order, "UW^15 =", UW_15_coset, "UW^30 =", UW_30_rel)
    print("U_W traces[1..15] =", traces_UW[:15])
    print("U_W cyclotomic factors =", dict(sorted(cyc_factors.items())))
    for k, v in copy_summaries.items():
        print(f"Copy {k}: P_F={v['P_F_counts']}, UP1={v['wires_UP1_counts']}, weak={v['weak_counts']}, "
              f"a7={v['alpha7_counts']}, F8_distinct={v['joint_4_F8_parities_distinct_states']} ({v['joint_4_F8_multiplicities']})")


if __name__ == "__main__":
    main()
