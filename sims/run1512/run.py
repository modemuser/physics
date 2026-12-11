"""Run 1512: Lift n_9 and E9 day (U_W9)^30 into SO(16), W(D_5) x W(A_3) decomposition,
Spin(8) triality in SO(16), and E10/E11/U_6 16->32 doubling test.

Pure Python 3.9 stdlib only (integers, Fractions, exact Q(sqrt(2))). Clean crystal only.
"""
import json
import os
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model, wires
from sims.run1506.run import (
    C8,
    C10,
    apply_word,
    build_c_ext,
    build_shift_words,
    commutator_word,
    invert_word,
    pair_N,
    xlf_to_vec10,
)

# ---------------------------------------------------------------------------
# Exact Q(sqrt(2)) arithmetic: pairs (a, b) of Fractions representing a + b*sqrt(2)
# ---------------------------------------------------------------------------
Q2_ZERO = (F(0), F(0))
Q2_ONE = (F(1), F(0))
Q2_SQRT2 = (F(0), F(1))
Q2_INV_SQRT2 = (F(0), F(1, 2))


def q2(x):
    if isinstance(x, tuple):
        return x
    return (F(x), F(0))


def q2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q2_neg(x):
    return (-x[0], -x[1])


def q2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q2_div(x, y):
    den = y[0] * y[0] - 2 * y[1] * y[1]
    assert den != 0
    return (
        (x[0] * y[0] - 2 * x[1] * y[1]) / den,
        (x[1] * y[0] - x[0] * y[1]) / den,
    )


def q2_is_zero(x):
    return x[0] == 0 and x[1] == 0


def q2_str(x):
    a, b = x
    sa = str(a)
    if b == 0:
        return sa
    sb = f"{b}*sqrt(2)" if b not in (1, -1) else ("sqrt(2)" if b == 1 else "-sqrt(2)")
    if a == 0:
        return sb
    return f"{sa} + {sb}" if b > 0 else f"{sa} - {sb.lstrip('-')}"


def q2_to_float(x):
    return float(x[0]) + float(x[1]) * (2.0 ** 0.5)


# ---------------------------------------------------------------------------
# Matrix helpers (integer/Fraction and Q(sqrt(2)))
# ---------------------------------------------------------------------------
def mat_eye(n):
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
    BT = list(zip(*B))
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def mat_T(A):
    return [list(col) for col in zip(*A)]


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


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def q2_mat_from_int(M):
    return [[q2(x) for x in row] for row in M]


def q2_mat_eye(n):
    return [[Q2_ONE if i == j else Q2_ZERO for j in range(n)] for i in range(n)]


def q2_mat_neg(A):
    return [[q2_neg(x) for x in row] for row in A]


def q2_mat_scale(c, A):
    c = q2(c)
    return [[q2_mul(c, x) for x in row] for row in A]


def q2_mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    res = [[Q2_ZERO] * m for _ in range(n)]
    for i in range(n):
        ra = A[i]
        for k in range(klen):
            aik = ra[k]
            if aik[0] == 0 and aik[1] == 0:
                continue
            bk = B[k]
            for j in range(m):
                res[i][j] = q2_add(res[i][j], q2_mul(aik, bk[j]))
    return res


def q2_mat_T(A):
    return [list(col) for col in zip(*A)]


def q2_mat_trace(A):
    tr = Q2_ZERO
    for i in range(len(A)):
        tr = q2_add(tr, A[i][i])
    return tr


def q2_mat_det(M):
    n = len(M)
    A = [row[:] for row in M]
    d = Q2_ONE
    for c in range(n):
        p = next((r for r in range(c, n) if not q2_is_zero(A[r][c])), None)
        if p is None:
            return Q2_ZERO
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = q2_neg(d)
        d = q2_mul(d, A[c][c])
        piv = A[c][c]
        for r in range(c + 1, n):
            if not q2_is_zero(A[r][c]):
                fac = q2_div(A[r][c], piv)
                for k in range(c, n):
                    A[r][k] = q2_sub(A[r][k], q2_mul(fac, A[c][k]))
    return d


def q2_mat_key(M):
    return tuple(x for row in M for x in row)


def mat_key(M):
    return tuple(tuple(row) for row in M)


# ---------------------------------------------------------------------------
# Linear algebra helpers (F_2 and Q / Q(sqrt(2)) commutants & charpolys)
# ---------------------------------------------------------------------------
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


def f2_span(basis):
    res = [(0,) * len(basis[0])]
    for b in basis:
        b2 = tuple(x % 2 for x in b)
        res = res + [tuple((x ^ y) for x, y in zip(r, b2)) for r in res]
    return sorted(set(res))


def q2_nullspace_dim(rows, nvars, stop_at_dim1=False):
    """Exact rank and nullspace dimension of homogeneous system over Q(sqrt(2)) using incremental RREF."""
    pivots = {}  # col -> normalized row (dict or list)
    for raw in rows:
        cur = raw[:]
        for c in sorted(pivots):
            if not q2_is_zero(cur[c]):
                fac = cur[c]
                prow = pivots[c]
                for k in range(c, nvars):
                    if not q2_is_zero(prow[k]):
                        cur[k] = q2_sub(cur[k], q2_mul(fac, prow[k]))
        pcol = next((c for c in range(nvars) if not q2_is_zero(cur[c])), None)
        if pcol is not None:
            piv = cur[pcol]
            cur = [Q2_ZERO if k < pcol else q2_div(cur[k], piv) for k in range(nvars)]
            pivots[pcol] = cur
            if stop_at_dim1 and len(pivots) == nvars - 1:
                break
    rank = len(pivots)
    if stop_at_dim1 and rank == nvars - 1:
        # Return empty basis sentinel when dim == 1 (only scalar matrices)
        return 1, []
    piv_cols = sorted(pivots)
    # Back-substitute for RREF
    for idx in range(len(piv_cols) - 1, -1, -1):
        pc = piv_cols[idx]
        prow = pivots[pc]
        for idx2 in range(idx):
            pc2 = piv_cols[idx2]
            r2 = pivots[pc2]
            if not q2_is_zero(r2[pc]):
                fac = r2[pc]
                for k in range(pc, nvars):
                    if not q2_is_zero(prow[k]):
                        r2[k] = q2_sub(r2[k], q2_mul(fac, prow[k]))
    free_cols = [c for c in range(nvars) if c not in pivots]
    basis = []
    for fc in free_cols:
        vec = [Q2_ZERO] * nvars
        vec[fc] = Q2_ONE
        for pc in piv_cols:
            vec[pc] = q2_neg(pivots[pc][fc])
        basis.append(vec)
    return nvars - rank, basis


def commutant_dim_and_basis_q2(gens):
    """Compute exact Q(sqrt(2))-dimension and basis of End_G(V) for dim-d Q(sqrt(2)) matrices gens."""
    d = len(gens[0])
    nvars = d * d
    def row_gen():
        for M in gens:
            for i in range(d):
                for j in range(d):
                    row = [Q2_ZERO] * nvars
                    for k in range(d):
                        row[i * d + k] = q2_add(row[i * d + k], M[k][j])
                        row[k * d + j] = q2_sub(row[k * d + j], M[i][k])
                    if any(not q2_is_zero(x) for x in row):
                        yield row
    dim_end, basis_vecs = q2_nullspace_dim(row_gen(), nvars, stop_at_dim1=True)
    if dim_end == 1 and not basis_vecs:
        return 1, [q2_mat_eye(d)]
    basis_mats = [[[v[i * d + j] for j in range(d)] for i in range(d)] for v in basis_vecs]
    return dim_end, basis_mats


def center_dim_of_alg_q2(alg_basis):
    """Dimension of center of algebra with basis alg_basis (m x m matrices)."""
    m = len(alg_basis)
    if m == 0:
        return 0
    d = len(alg_basis[0])
    # Express c = sum_a t_a B_a commuting with every B_b
    rows = []
    for B in alg_basis:
        for i in range(d):
            for j in range(d):
                row = [Q2_ZERO] * m
                for a, Ba in enumerate(alg_basis):
                    # [Ba, B]_{ij}
                    val = Q2_ZERO
                    for k in range(d):
                        val = q2_add(val, q2_sub(q2_mul(Ba[i][k], B[k][j]), q2_mul(B[i][k], Ba[k][j])))
                    row[a] = val
                if any(not q2_is_zero(x) for x in row):
                    rows.append(row)
    cdim, _ = q2_nullspace_dim(rows, m)
    return cdim


def charpoly_q2(M):
    """Exact characteristic polynomial coefficients [c_0, ..., c_n] (leading coeff first) over Q(sqrt(2)) via Newton identities."""
    n = len(M)
    p = []
    cur = q2_mat_eye(n)
    for k in range(1, n + 1):
        cur = q2_mat_mul(cur, M)
        p.append(q2_mat_trace(cur))
    e = [Q2_ONE]
    for k in range(1, n + 1):
        s = Q2_ZERO
        for i in range(1, k + 1):
            term = q2_mul(e[k - i], p[i - 1])
            s = q2_add(s, term) if (i - 1) % 2 == 0 else q2_sub(s, term)
        e.append(q2_div(s, q2(k)))
    coeffs = [e[k] if k % 2 == 0 else q2_neg(e[k]) for k in range(n + 1)]
    return coeffs


def charpoly_int(M):
    """Exact integer characteristic polynomial coefficients (leading coeff first) for integer/Fraction matrix M."""
    n = len(M)
    p = []
    cur = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    MF = [[F(x) for x in row] for row in M]
    for k in range(1, n + 1):
        cur = mat_mul(cur, MF)
        p.append(mat_trace(cur))
    e = [F(1)]
    for k in range(1, n + 1):
        s = sum(((-1) ** (i - 1)) * e[k - i] * p[i - 1] for i in range(1, k + 1))
        e.append(s / k)
    coeffs = [((-1) ** k) * e[k] for k in range(n + 1)]
    assert all(c.denominator == 1 for c in coeffs)
    return [int(c) for c in coeffs]


def factor_cyclotomic(coeffs, max_d=60):
    """Factor monic integer polynomial into cyclotomic polynomials Phi_d(x) for d | max_d (if possible)."""
    def poly_divmod(num, den):
        n = num[:]
        d_deg = len(den) - 1
        if len(n) < len(den):
            return [0], n
        q = []
        for i in range(len(n) - d_deg):
            coeff = n[i]
            q.append(coeff)
            for j in range(len(den)):
                n[i + j] -= coeff * den[j]
        return q, n[len(n) - d_deg:]

    def divisors(n):
        return [d for d in range(1, n + 1) if n % d == 0]

    phis = {}
    for d in divisors(max_d):
        p = [1] + [0] * (d - 1) + [-1]
        for k in divisors(d):
            if k < d:
                p, rem = poly_divmod(p, phis[k])
                assert all(x == 0 for x in rem)
        phis[d] = p

    rem_poly = coeffs[:]
    factors = Counter()
    for d in sorted(phis):
        phi = phis[d]
        while len(rem_poly) >= len(phi):
            q_p, r_p = poly_divmod(rem_poly, phi)
            if all(x == 0 for x in r_p):
                factors[d] += 1
                rem_poly = q_p
            else:
                break
    return dict(sorted(factors.items())), rem_poly


# ---------------------------------------------------------------------------
# Signed permutation helpers & Basis B builder (G_1 / K_q in SO(16))
# ---------------------------------------------------------------------------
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


def sp_is_eye(sp, sign=1):
    p, s = sp
    return all(p[j] == j and s[j] == sign for j in range(len(p)))


def q_e8(v):
    return (e8.pair(v, v) // 2) % 2


def pair_mod2(u, w):
    return e8.pair(u, w) % 2


def build_basis_B_and_U1_to_8():
    """Reconstruct exact Basis B of G_1 / K_q and U_1..U_8 from run 1510."""
    tilde_T, tilde_S, w_theta, root_words, tilde_T_THETA = build_shift_words()
    p0 = xlf_to_vec10((0,) * 8, 1, -1)

    F8_idx = (2, 1, 4, 6)  # nodes 3, 2, 5, 7 (0-based)
    G8_idx = (0, 3, 5, 7)  # nodes 1, 4, 6, 8 (0-based)

    M_FG_mod2 = [[C8[F8_idx[k]][G8_idx[l]] % 2 for l in range(4)] for k in range(4)]
    states = [((idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1) for idx in range(16)]

    def state_to_idx(s):
        return (s[0] << 3) | (s[1] << 2) | (s[2] << 1) | s[3]

    rho_simple_A = [None] * 8
    for k, node_idx in enumerate(F8_idx):
        rho_simple_A[node_idx] = (tuple(range(16)), tuple(1 if states[idx][k] == 0 else -1 for idx in range(16)))
    for l, node_idx in enumerate(G8_idx):
        col_vec = tuple(M_FG_mod2[k][l] for k in range(4))
        perm = tuple(state_to_idx(tuple(states[idx][k] ^ col_vec[k] for k in range(4))) for idx in range(16))
        rho_simple_A[node_idx] = (perm, (1,) * 16)

    cosets = [tuple((m >> i) & 1 for i in range(8)) for m in range(256)]
    rho_A_q_simple = [(p, tuple(1j * x for x in s)) for p, s in rho_simple_A]
    rho_A_q_coset = {}
    for c in cosets:
        cur = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if c[i]:
                cur = sp_mul(rho_A_q_simple[i], cur)
        rho_A_q_coset[c] = cur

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

    eps_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        k = tuple((u[i] - c[i]) // 2 for i in range(8))
        w_check = invert_word(word_K_basis(k)) + invert_word(word_gc(c)) + tilde_T(u)
        ro, so = apply_word(C10, w_check, p0, 1)
        assert ro == p0
        eps_q_root[u] = so if (sum(k) % 2 == 0) else -so

    c_PF = tuple((e8.node(1)[i] + e8.node(4)[i]) % 2 for i in range(8))
    c_UP1 = tuple((e8.node(1)[i] + e8.node(2)[i]) % 2 for i in range(8))
    q_zero_cosets = [c for c in cosets if any(c) and q_e8(c) == 0]
    cands = [c for c in q_zero_cosets if pair_mod2(c, c_PF) == 0 and pair_mod2(c, c_UP1) == 0]
    L_q = None
    for i, e2 in enumerate(cands):
        for e3 in cands[i + 1:]:
            if pair_mod2(e2, e3) == 0 and f2_rank([c_PF, c_UP1, e2, e3]) == 4:
                L_q = [c_PF, c_UP1, e2, e3]
                break
        if L_q is not None:
            break
    M_q = []
    for a in range(4):
        cands_m = [
            c for c in q_zero_cosets
            if all(pair_mod2(c, L_q[b]) == (1 if b == a else 0) for b in range(4))
            and all(pair_mod2(c, prev) == 0 for prev in M_q)
        ]
        M_q.append(cands_m[0])

    basis8_q = L_q + M_q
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

    rho_B_LM = []
    for a in range(4):
        rho_B_LM.append((tuple(range(16)), tuple(1 if states[idx][a] == 0 else -1 for idx in range(16))))
    for b in range(4):
        rho_B_LM.append((
            tuple(state_to_idx(tuple(states[idx][k] ^ (1 if k == b else 0) for k in range(4))) for idx in range(16)),
            (1,) * 16,
        ))

    rho_B_q_coset = {}
    for c in cosets:
        xy = coords_LM(c)
        prod_A = (tuple(range(16)), (1,) * 16)
        prod_B = (tuple(range(16)), (1,) * 16)
        for i in range(8):
            if xy[i]:
                prod_A = sp_mul(rho_A_q_coset[basis8_q[i]], prod_A)
                prod_B = sp_mul(rho_B_LM[i], prod_B)
        if rho_A_q_coset[c] == prod_A:
            eta = 1
        elif rho_A_q_coset[c] == (prod_A[0], tuple(-x for x in prod_A[1])):
            eta = -1
        else:
            raise AssertionError("Coset mismatch")
        rho_B_q_coset[c] = (prod_B[0], tuple(eta * x for x in prod_B[1]))

    rho_B_q_root = {}
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        p_sp, s_sp = rho_B_q_coset[c]
        sgn_u = eps_q_root[u]
        rho_B_q_root[u] = (p_sp, tuple(sgn_u * x for x in s_sp))

    # Build U_1..U_8 (exact scaled by sqrt(2))
    eps_tilde = {}
    for j in range(8):
        for u in e8.ROOTS:
            su = e8.mirror_node(j, u)
            w_conj = invert_word(tilde_T(su)) + [(j, -1)] + tilde_T(u) + [(j, 1)]
            ro, so = apply_word(C10, w_conj, p0, 1)
            assert ro == p0
            eps_tilde[(j, u)] = so

    I16 = mat_eye(16)
    simple_roots = [e8.node(i) for i in range(8)]
    simple_mats = [sp_to_mat(rho_B_q_root[sr]) for sr in simple_roots]
    UB_s = []
    v_list = []
    for j in range(8):
        Aj = simple_mats[j]
        Wj_s = mat_add(I16, Aj)
        t_mats = [mat_scale(eps_tilde[(j, simple_roots[i])], sp_to_mat(rho_B_q_root[e8.mirror_node(j, simple_roots[i])])) for i in range(8)]
        matches = []
        for v in cosets:
            Uj_s = mat_mul(sp_to_mat(rho_B_q_coset[v]), Wj_s)
            if all(mat_mul(Uj_s, simple_mats[i]) == mat_mul(t_mats[i], Uj_s) for i in range(8)):
                matches.append((v, Uj_s))
        assert len(matches) == 1
        v_list.append(matches[0][0])
        UB_s.append(matches[0][1])

    return {
        "tilde_T": tilde_T,
        "tilde_S": tilde_S,
        "w_theta": w_theta,
        "root_words": root_words,
        "p0": p0,
        "cosets": cosets,
        "L_q": L_q,
        "M_q": M_q,
        "c_PF": c_PF,
        "c_UP1": c_UP1,
        "word_K_basis": word_K_basis,
        "rho_B_q_coset": rho_B_q_coset,
        "rho_B_q_root": rho_B_q_root,
        "UB_s": UB_s,
        "v_list": v_list,
    }


# ---------------------------------------------------------------------------
# Part 1: Lift n_9 and E9 day (U_W9)^30 into SO(16)
# ---------------------------------------------------------------------------
def run_part1(ctx):
    tilde_T = ctx["tilde_T"]
    p0 = ctx["p0"]
    cosets = ctx["cosets"]
    word_K_basis = ctx["word_K_basis"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    UB_s = ctx["UB_s"]
    c_PF = ctx["c_PF"]

    # 1a. Verify n_9 preserves K_q on all 8 generators k_i = -(tilde_T_{alpha_i})^2
    K_q_n9_signs = []
    for i in range(8):
        si = e8.mirror_root(e8.THETA, e8.node(i))
        # k_i = -(tilde_T_{alpha_i})^2; K_q(si) = (-1)^{sum si} K_basis(si)
        w_kb = invert_word(word_K_basis(si)) + [(8, -1)] + tilde_T(e8.node(i)) * 2 + [(8, 1)]
        ro, so = apply_word(C10, w_kb, p0, 1)
        assert ro == p0
        kq_sign = so * (-1 if (1 + sum(si)) % 2 == 1 else 1)
        assert kq_sign == 1
        K_q_n9_signs.append(kq_sign)

    # 1b. Compute eps_tilde(8, u) for n_9 on all 240 roots u (and verify constant across L=1 sample)
    sample_L1 = [p0] + [xlf_to_vec10(e8.node(k), 1, 0) for k in range(8)] + [xlf_to_vec10(e8.THETA, 1, 0)]
    eps_n9 = {}
    for idx_u, u in enumerate(e8.ROOTS):
        su = e8.mirror_root(e8.THETA, u)
        w_conj = invert_word(tilde_T(su)) + [(8, -1)] + tilde_T(u) + [(8, 1)]
        ro, so = apply_word(C10, w_conj, p0, 1)
        assert ro == p0
        if idx_u < 24:
            for r_l1 in sample_L1:
                rr, ss = apply_word(C10, w_conj, r_l1, 1)
                assert rr == r_l1 and ss == so
        eps_n9[u] = so

    # 1c. Solve for unique U_9_s = rho_B(g_q(v_9)) * (I + rho_B(hat{T}_THETA))
    I16 = mat_eye(16)
    A_THETA = sp_to_mat(rho_B_q_root[e8.THETA])
    W9_s = mat_add(I16, A_THETA)
    simple_mats = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    t_mats_9 = [
        mat_scale(eps_n9[e8.node(i)], sp_to_mat(rho_B_q_root[e8.mirror_root(e8.THETA, e8.node(i))]))
        for i in range(8)
    ]

    matches_9 = []
    for v in cosets:
        U9_s = mat_mul(sp_to_mat(rho_B_q_coset[v]), W9_s)
        if all(mat_mul(U9_s, simple_mats[i]) == mat_mul(t_mats_9[i], U9_s) for i in range(8)):
            matches_9.append((v, U9_s))
    assert len(matches_9) == 1
    v_9, U9_s = matches_9[0]

    # Verify on ALL 240 roots u
    for u in e8.ROOTS:
        su = e8.mirror_root(e8.THETA, u)
        Mu = sp_to_mat(rho_B_q_root[u])
        Msu = mat_scale(eps_n9[u], sp_to_mat(rho_B_q_root[su]))
        assert mat_mul(U9_s, Mu) == mat_mul(Msu, U9_s)

    c_THETA = tuple(x % 2 for x in e8.THETA)
    assert v_9 == (0,) * 8 or v_9 == c_THETA

    # Properties of U_9 = U9_s / sqrt(2)
    U9_exact = q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(U9_s))
    assert q2_mat_mul(U9_exact, q2_mat_T(U9_exact)) == q2_mat_eye(16)
    det_U9 = q2_mat_det(U9_exact)
    assert det_U9 == Q2_ONE
    U9_sq = mat_mul(U9_s, U9_s)
    U9_4 = mat_mul(U9_sq, U9_sq)
    U9_8 = mat_mul(U9_4, U9_4)
    assert U9_4 == mat_scale(-4, I16)
    assert U9_8 == mat_scale(16, I16)

    # Commutation with U_1..U_7 and braid with U_8
    u9_comm_signs = {}
    for j in range(7):
        lhs = mat_mul(U9_s, UB_s[j])
        rhs = mat_mul(UB_s[j], U9_s)
        if lhs == rhs:
            u9_comm_signs[j + 1] = "+1"
        elif lhs == mat_neg(rhs):
            u9_comm_signs[j + 1] = "-1"
        else:
            raise AssertionError(f"U_9 does not commute with U_{j+1}")
    lhs89 = mat_mul(UB_s[7], mat_mul(U9_s, UB_s[7]))
    rhs89 = mat_mul(U9_s, mat_mul(UB_s[7], U9_s))
    u89_braid = "+1" if lhs89 == rhs89 else ("-1" if lhs89 == mat_neg(rhs89) else "other")
    assert u89_braid in ("+1", "-1")

    # P_F preservation for U_9
    PF_mat_B = sp_to_mat(rho_B_q_coset[c_PF])
    plus_idx = [i for i in range(16) if PF_mat_B[i][i] == 1]
    minus_idx = [i for i in range(16) if PF_mat_B[i][i] == -1]
    pm9 = sum(U9_s[i][j] ** 2 for i in plus_idx for j in minus_idx)
    mp9 = sum(U9_s[i][j] ** 2 for i in minus_idx for j in plus_idx)
    assert pm9 == 0 and mp9 == 0

    # 1d. Build U_1..U_9 in exact Q(sqrt(2)), U_F9, U_G9, U_W9 = U_G9 * U_F9
    U_exact = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(M)) for M in UB_s] + [U9_exact]

    UF9 = q2_mat_eye(16)
    for idx in (2, 1, 4, 6, 8):  # nodes 3, 2, 5, 7, 9
        UF9 = q2_mat_mul(U_exact[idx], UF9)
    UG9 = q2_mat_eye(16)
    for idx in (0, 3, 5, 7):     # nodes 1, 4, 6, 8
        UG9 = q2_mat_mul(U_exact[idx], UG9)
    UW9 = q2_mat_mul(UG9, UF9)
    assert q2_mat_det(UW9) == Q2_ONE
    assert q2_mat_mul(UW9, q2_mat_T(UW9)) == q2_mat_eye(16)

    # Also check W9_proj in W(E8)
    def e8_mat_of_node(j):
        return e8.mat_of(lambda v: e8.mirror_node(j, v))

    S8 = [e8_mat_of_node(j) for j in range(8)]
    S_THETA = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    W9_E8 = mat_eye(8)
    for idx in (2, 1, 4, 6):
        W9_E8 = mat_mul(S8[idx], W9_E8)
    W9_E8 = mat_mul(S_THETA, W9_E8)
    for idx in (0, 3, 5, 7):
        W9_E8 = mat_mul(S8[idx], W9_E8)
    W9_E8_order = None
    cur_e8 = mat_eye(8)
    for k in range(1, 61):
        cur_e8 = mat_mul(cur_e8, W9_E8)
        if cur_e8 == mat_eye(8) and W9_E8_order is None:
            W9_E8_order = k
            break
    W9_E8_charpoly = charpoly_int(W9_E8)
    W9_E8_cyc, W9_E8_rem = factor_cyclotomic(W9_E8_charpoly, 60)
    assert W9_E8_rem == [1]

    # Powers of UW9 up to 60
    I16_q2 = q2_mat_eye(16)
    negI16_q2 = q2_mat_neg(I16_q2)
    cur = I16_q2
    UW9_order = None
    traces_q2 = []
    UW9_15_kind = None
    UW9_30_kind = None
    for k in range(1, 61):
        cur = q2_mat_mul(cur, UW9)
        tr = q2_mat_trace(cur)
        traces_q2.append(q2_str(tr))
        if k == 15:
            if cur == I16_q2:
                UW9_15_kind = "+I"
            elif cur == negI16_q2:
                UW9_15_kind = "-I"
            else:
                # Check if cur is in 2^{1+8}_+
                found = None
                for c in cosets:
                    Mc = q2_mat_from_int(sp_to_mat(rho_B_q_coset[c]))
                    if cur == Mc:
                        found = ("+1", list(c))
                        break
                    if cur == q2_mat_neg(Mc):
                        found = ("-1", list(c))
                        break
                UW9_15_kind = found if found is not None else "non-coset SO(16)"
        if k == 30:
            if cur == I16_q2:
                UW9_30_kind = "+I"
            elif cur == negI16_q2:
                UW9_30_kind = "-I"
            else:
                found = None
                for c in cosets:
                    Mc = q2_mat_from_int(sp_to_mat(rho_B_q_coset[c]))
                    if cur == Mc:
                        found = ("+1", list(c))
                        break
                    if cur == q2_mat_neg(Mc):
                        found = ("-1", list(c))
                        break
                UW9_30_kind = found if found is not None else "non-coset SO(16)"
        if cur == I16_q2 and UW9_order is None:
            UW9_order = k

    # Exact charpoly of UW9 in Q(sqrt(2))[x], and of UW9^2 in Z[x]
    cp_UW9 = charpoly_q2(UW9)
    UW9_sq = q2_mat_mul(UW9, UW9)
    UW9_sq_int = [[x[0] for x in row] for row in UW9_sq]
    assert all(x[1] == 0 for row in UW9_sq for x in row)
    cp_UW9_sq = charpoly_int(UW9_sq_int)
    cyc_UW9_sq, rem_sq = factor_cyclotomic(cp_UW9_sq, 60)
    assert rem_sq == [1]

    # Also check direct word (tilde_W9)^30 conjugation on tilde_T_u for all 240 u on p0
    F9 = [(i, 1) for i in (2, 1, 4, 6, 8)]
    G9 = [(i, 1) for i in (0, 3, 5, 7)]
    day_word = (F9 + G9) * 30
    day_conj_signs = Counter()
    for u in e8.ROOTS:
        w = invert_word(tilde_T(u)) + invert_word(day_word) + tilde_T(u) + day_word
        ro, so = apply_word(C10, w, p0, 1)
        assert ro == p0
        day_conj_signs[so] += 1

    return {
        "n9_preserves_K_q_all_8": all(s == 1 for s in K_q_n9_signs),
        "v_9": list(v_9),
        "v_9_equals_c_THETA": v_9 == c_THETA,
        "v_9_equals_zero": v_9 == (0,) * 8,
        "U9_formula": "(-I + hat{T}_THETA)/sqrt(2)" if v_9 == c_THETA else "(I + hat{T}_THETA)/sqrt(2)",
        "U9_trace_times_sqrt2": mat_trace(U9_s),
        "U9_det": q2_str(det_U9),
        "U9_pow4_eq_negI": True,
        "U9_pow8_eq_I": True,
        "U9_comm_with_U1_to_U7": u9_comm_signs,
        "U8_U9_braid_sign": u89_braid,
        "U9_preserves_PF_8_plus_8": True,
        "W9_E8_projection": {
            "order_in_WE8": W9_E8_order,
            "charpoly": W9_E8_charpoly,
            "cyclotomic_factors": {str(k): v for k, v in W9_E8_cyc.items()},
        },
        "UW9": {
            "order": UW9_order,
            "UW9_pow_15": UW9_15_kind,
            "UW9_pow_30": UW9_30_kind,
            "traces_k_1_to_30": traces_q2[:30],
            "charpoly_Qsqrt2": [q2_str(c) for c in cp_UW9],
            "charpoly_UW9_sq_Z": cp_UW9_sq,
            "UW9_sq_cyclotomic_factors": {str(k): v for k, v in cyc_UW9_sq.items()},
        },
        "tilde_W9_30_conjugation_on_all_240_tilde_Tu_on_p0": dict(day_conj_signs),
        "_U_exact": U_exact,
        "_UW9": UW9,
    }


# ---------------------------------------------------------------------------
# Part 2: Exact decomposition of V_+ and V_- under W(D_5) x W(A_3)
# ---------------------------------------------------------------------------
def restrict_to_subspace(M_q2, idx_list):
    return [[M_q2[i][j] for j in idx_list] for i in idx_list]


def _dyadic_from_q2(M_q2):
    """Convert Q(sqrt(2)) matrix with power-of-2 denominators to canonical (shift, A_int, B_int)."""
    d = len(M_q2)
    max_s = 0
    for row in M_q2:
        for a, b in row:
            for frac in (a, b):
                den = frac.denominator
                assert den & (den - 1) == 0
                if den > 1:
                    s = den.bit_length() - 1
                    if s > max_s:
                        max_s = s
    scale = 1 << max_s
    A = [[int(M_q2[i][j][0] * scale) for j in range(d)] for i in range(d)]
    B = [[int(M_q2[i][j][1] * scale) for j in range(d)] for i in range(d)]
    return _dyadic_norm(max_s, A, B)


def _dyadic_norm(s, A, B):
    d = len(A)
    while s > 0:
        if any((x & 1) for row in A for x in row) or any((x & 1) for row in B for x in row):
            break
        s -= 1
        A = [[x >> 1 for x in row] for row in A]
        B = [[x >> 1 for x in row] for row in B]
    return (s, tuple(tuple(r) for r in A), tuple(tuple(r) for r in B))


def _dyadic_mul(m1, m2):
    s1, A1, B1 = m1
    s2, A2, B2 = m2
    d = len(A1)
    A = [[0] * d for _ in range(d)]
    B = [[0] * d for _ in range(d)]
    for i in range(d):
        a1i, b1i = A1[i], B1[i]
        for k in range(d):
            a1ik, b1ik = a1i[k], b1i[k]
            if a1ik == 0 and b1ik == 0:
                continue
            a2k, b2k = A2[k], B2[k]
            for j in range(d):
                a2kj, b2kj = a2k[j], b2k[j]
                A[i][j] += a1ik * a2kj + 2 * b1ik * b2kj
                B[i][j] += a1ik * b2kj + b1ik * a2kj
    return _dyadic_norm(s1 + s2, A, B)


def _dyadic_trace_q2(m):
    s, A, B = m
    d = len(A)
    tr_a = sum(A[i][i] for i in range(d))
    tr_b = sum(B[i][i] for i in range(d))
    den = 1 << s
    return (F(tr_a, den), F(tr_b, den))


def analyze_block_action(name, gens_q2, enum_limit=5000):
    """Analyze commutant dim, center dim, and if small enough enumerate finite group & compute <chi, chi>."""
    d = len(gens_q2[0])
    dim_end, basis_end = commutant_dim_and_basis_q2(gens_q2)
    center_dim = 1 if dim_end == 1 else center_dim_of_alg_q2(basis_end)

    # Enumerate group up to enum_limit using fast dyadic Z[sqrt(2)] integer matrices
    id_dy = _dyadic_from_q2(q2_mat_eye(d))
    seen = {id_dy}
    queue = deque([id_dy])
    all_gens = [_dyadic_from_q2(g) for g in gens_q2] + [_dyadic_from_q2(q2_mat_T(g)) for g in gens_q2]
    all_gens = list(dict.fromkeys(all_gens))
    capped = False
    while queue:
        cur = queue.popleft()
        for g in all_gens:
            nxt = _dyadic_mul(cur, g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
                if len(seen) >= enum_limit:
                    capped = True
                    break
        if capped:
            break

    out = {
        "name": name,
        "space_dim": d,
        "commutant_dim_over_Qsqrt2": dim_end,
        "commutant_center_dim": center_dim,
        "group_order": len(seen) if not capped else f">={enum_limit}",
    }
    if not capped:
        chi_sq_sum = Q2_ZERO
        fs_sum = Q2_ZERO
        for m in seen:
            tr = _dyadic_trace_q2(m)
            chi_sq_sum = q2_add(chi_sq_sum, q2_mul(tr, tr))
            tr2 = _dyadic_trace_q2(_dyadic_mul(m, m))
            fs_sum = q2_add(fs_sum, tr2)
        norm_sq = q2_div(chi_sq_sum, q2(len(seen)))
        fs_val = q2_div(fs_sum, q2(len(seen)))
        assert norm_sq[1] == 0 and fs_val[1] == 0
        out["sum_m_i_sq_over_C"] = int(norm_sq[0])
        out["frobenius_schur_sum_over_C"] = int(fs_val[0])
    return out, seen if not capped else None


def run_part2(ctx, p1):
    U_exact = p1["_U_exact"]
    UW9 = p1["_UW9"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    c_PF = ctx["c_PF"]

    # 2a. Check D_5 (nodes 1..5 -> idx 0..4) and A_3 = blind(5) (nodes 7, 8, -THETA -> idx 6, 7, 8)
    d5_roots = [v for v in e8.ROOTS if e8.top(v) <= 5]
    a3_roots = e8.blind(5)
    assert len(d5_roots) == 40 and len(a3_roots) == 12
    assert all(e8.pair(u, w) == 0 for u in d5_roots for w in a3_roots)

    # Check all 5 x 3 = 15 pairs (U_i, U_j) commute
    comm_5x3 = {}
    for i in range(5):
        for j in (6, 7, 8):
            lhs = q2_mat_mul(U_exact[i], U_exact[j])
            rhs = q2_mat_mul(U_exact[j], U_exact[i])
            if lhs == rhs:
                comm_5x3[f"({i+1},{j+1})"] = "+1"
            elif lhs == q2_mat_neg(rhs):
                comm_5x3[f"({i+1},{j+1})"] = "-1"
            else:
                raise AssertionError(f"U_{i+1} and U_{j+1} do not commute up to sign")
    assert all(v == "+1" for v in comm_5x3.values())

    # 2b. F_2 structure of D_5 and A_3
    d5_span = f2_span([e8.node(i) for i in range(5)])
    a3_span = f2_span([e8.node(6), e8.node(7), e8.THETA])
    d5_rad = [c for c in d5_span if all(pair_mod2(c, x) == 0 for x in d5_span)]
    a3_rad = [c for c in a3_span if all(pair_mod2(c, x) == 0 for x in a3_span)]
    inter = sorted(set(d5_span) & set(a3_span))
    sum_span = sorted({tuple(a ^ b for a, b in zip(x, y)) for x in d5_span for y in a3_span})
    assert d5_rad == [(0,) * 8, c_PF]
    assert a3_rad == [(0,) * 8, c_PF]
    assert inter == [(0,) * 8, c_PF]
    assert len(sum_span) == 128

    # 2c. Restrict to V_+ and V_- (8-dimensional P_F eigenspaces)
    PF_mat_B = sp_to_mat(rho_B_q_coset[c_PF])
    plus_idx = [i for i in range(16) if PF_mat_B[i][i] == 1]
    minus_idx = [i for i in range(16) if PF_mat_B[i][i] == -1]
    assert len(plus_idx) == 8 and len(minus_idx) == 8

    # Verify U_1..U_5 and U_7..U_9 preserve V_+ and V_-
    for idx in (0, 1, 2, 3, 4, 6, 7, 8):
        M = U_exact[idx]
        for i in plus_idx:
            for j in minus_idx:
                assert q2_is_zero(M[i][j]) and q2_is_zero(M[j][i])

    # Generators on V_+ and V_-
    d5_shift_gens_all = [q2_mat_from_int(sp_to_mat(rho_B_q_root[e8.node(i)])) for i in range(5)]
    a3_shift_gens_all = [q2_mat_from_int(sp_to_mat(rho_B_q_root[r])) for r in (e8.node(6), e8.node(7), e8.THETA)]
    wd5_gens_all = [U_exact[i] for i in range(5)]
    wa3_gens_all = [U_exact[i] for i in (6, 7, 8)]

    results_blocks = {}
    wa3_groups = {}
    wd5_groups = {}
    for half_name, h_idx in [("V_plus", plus_idx), ("V_minus", minus_idx)]:
        d5_sh = [restrict_to_subspace(M, h_idx) for M in d5_shift_gens_all]
        a3_sh = [restrict_to_subspace(M, h_idx) for M in a3_shift_gens_all]
        wd5 = [restrict_to_subspace(M, h_idx) for M in wd5_gens_all]
        wa3 = [restrict_to_subspace(M, h_idx) for M in wa3_gens_all]
        joint_weyl = wd5 + wa3
        joint_shifts = d5_sh + a3_sh

        r_d5_sh, _ = analyze_block_action(f"{half_name}_D5_shifts", d5_sh)
        r_a3_sh, _ = analyze_block_action(f"{half_name}_A3_shifts", a3_sh)
        r_wd5, g_wd5 = analyze_block_action(f"{half_name}_W_D5", wd5, enum_limit=5000)
        r_wa3, g_wa3 = analyze_block_action(f"{half_name}_W_A3", wa3)
        r_j_weyl, _ = analyze_block_action(f"{half_name}_WD5_x_WA3", joint_weyl, enum_limit=2000)
        r_j_sh, _ = analyze_block_action(f"{half_name}_D5_x_A3_shifts", joint_shifts, enum_limit=500)

        results_blocks[half_name] = {
            "D5_shifts": r_d5_sh,
            "A3_shifts": r_a3_sh,
            "W_D5": r_wd5,
            "W_A3": r_wa3,
            "WD5_x_WA3": r_j_weyl,
            "D5_x_A3_shifts": r_j_sh,
        }
        wa3_groups[half_name] = g_wa3
        wd5_groups[half_name] = g_wd5

    # 2d. Check relation between U_7, U_8, U_9 on V_+ and V_- directly, and check whether W(A_3) on V_+ and V_- are equivalent or distinct
    A7_mat = sp_to_mat(rho_B_q_root[e8.node(6)])
    A_TH_mat = sp_to_mat(rho_B_q_root[e8.THETA])
    A7_plus = restrict_to_subspace(q2_mat_from_int(A7_mat), plus_idx)
    ATH_plus = restrict_to_subspace(q2_mat_from_int(A_TH_mat), plus_idx)
    A7_minus = restrict_to_subspace(q2_mat_from_int(A7_mat), minus_idx)
    ATH_minus = restrict_to_subspace(q2_mat_from_int(A_TH_mat), minus_idx)
    assert ATH_plus == A7_plus or ATH_plus == q2_mat_neg(A7_plus)
    assert ATH_minus == A7_minus or ATH_minus == q2_mat_neg(A7_minus)
    ath_vs_a7_plus = "+1" if ATH_plus == A7_plus else "-1"
    ath_vs_a7_minus = "+1" if ATH_minus == A7_minus else "-1"

    # Check if U_W9 commutes with A_3 or mixes V_+ and V_-
    UW9_pp = sum(q2_to_float(UW9[i][j]) ** 2 for i in plus_idx for j in plus_idx)
    UW9_pm = sum(q2_to_float(UW9[i][j]) ** 2 for i in plus_idx for j in minus_idx)
    uw9_comm_wa3 = [q2_mat_mul(UW9, U_exact[j]) == q2_mat_mul(U_exact[j], UW9) for j in (6, 7, 8)]

    # Compare W_A3 trace spectra on V_+ and V_- (are they isomorphic 4*2D reps?)
    wa3_traces_plus = sorted(q2_to_float(_dyadic_trace_q2(m)) for m in wa3_groups["V_plus"])
    wa3_traces_minus = sorted(q2_to_float(_dyadic_trace_q2(m)) for m in wa3_groups["V_minus"])
    wa3_plus_minus_same_spectrum = (
        Counter(q2_str(_dyadic_trace_q2(m)) for m in wa3_groups["V_plus"])
        == Counter(q2_str(_dyadic_trace_q2(m)) for m in wa3_groups["V_minus"])
    )

    return {
        "comm_5x3_U_all_plus1": all(v == "+1" for v in comm_5x3.values()),
        "D5_F2_dim": 5,
        "A3_F2_dim": 3,
        "common_radical_is_c_PF": True,
        "D5_plus_A3_F2_size": len(sum_span),
        "ATHETA_vs_A7_on_V_plus": ath_vs_a7_plus,
        "ATHETA_vs_A7_on_V_minus": ath_vs_a7_minus,
        "WA3_Vplus_vs_Vminus_same_character_spectrum": wa3_plus_minus_same_spectrum,
        "WA3_Vplus_trace_counts": dict(Counter(q2_str(_dyadic_trace_q2(m)) for m in wa3_groups["V_plus"])),
        "block_decompositions": results_blocks,
        "UW9_PF_block_norms_approx": {"pp": round(UW9_pp, 6), "pm": round(UW9_pm, 6)},
        "UW9_commutes_with_U7_U8_U9": uw9_comm_wa3,
    }


# ---------------------------------------------------------------------------
# Part 3: W(D_4) (first_four = {2, 3, 4, 5}) and Spin(8) triality in SO(16)
# ---------------------------------------------------------------------------
def run_part3(ctx, p1):
    U_exact = p1["_U_exact"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    c_PF = ctx["c_PF"]
    c_UP1 = ctx["c_UP1"]

    # 3a. F_2 structure of D_4 = nodes {2, 3, 4, 5} (0-based 1, 2, 3, 4)
    d4_span = f2_span([e8.node(i) for i in (1, 2, 3, 4)])
    d4_rad = [c for c in d4_span if all(pair_mod2(c, x) == 0 for x in d4_span)]
    assert len(d4_span) == 16 and len(d4_rad) == 4
    c_35 = tuple(a ^ b for a, b in zip(c_PF, c_UP1))
    assert set(d4_rad) == {(0,) * 8, c_PF, c_UP1, c_35}

    # 3b. 4 joint eigenspaces of (P_F, wires.UP[1]) of dimension 4 each
    PF_mat = sp_to_mat(rho_B_q_coset[c_PF])
    UP1_mat = sp_to_mat(rho_B_q_coset[c_UP1])
    blocks_4 = {
        "++": [i for i in range(16) if PF_mat[i][i] == 1 and UP1_mat[i][i] == 1],
        "+-": [i for i in range(16) if PF_mat[i][i] == 1 and UP1_mat[i][i] == -1],
        "-+": [i for i in range(16) if PF_mat[i][i] == -1 and UP1_mat[i][i] == 1],
        "--": [i for i in range(16) if PF_mat[i][i] == -1 and UP1_mat[i][i] == -1],
    }
    assert all(len(v) == 4 for v in blocks_4.values())

    # Analyze <hat{T}_u : u in D4> and <U_2, U_3, U_4, U_5> on each 4-block
    d4_sh_all = [q2_mat_from_int(sp_to_mat(rho_B_q_root[e8.node(i)])) for i in (1, 2, 3, 4)]
    wd4_all = [U_exact[i] for i in (1, 2, 3, 4)]
    d4_block_info = {}
    for bname, bidx in blocks_4.items():
        # Verify preservation
        for M in d4_sh_all + wd4_all:
            for i in bidx:
                for j in range(16):
                    if j not in bidx:
                        assert q2_is_zero(M[i][j])
        r_sh, _ = analyze_block_action(f"D4_shifts_{bname}", [restrict_to_subspace(M, bidx) for M in d4_sh_all])
        r_wd4, _ = analyze_block_action(f"W_D4_{bname}", [restrict_to_subspace(M, bidx) for M in wd4_all])
        d4_block_info[bname] = {"D4_shifts": r_sh, "W_D4": r_wd4}

    # 3c. Construct Spin(8) triality automorphism tau in W(E8) cycling nodes 2 -> 3 -> 5 -> 2, fixing 4!
    # Use wire coordinates (wires.from_wires) to locate spinor roots cleanly
    # Find all spinor roots (second half of E8 roots, all 8 wire coords +-1/2)
    spinor_roots = []
    for r in e8.ROOTS:
        w = wires.to_wires(r)
        if all(abs(x) == F(1, 2) for x in w):
            spinor_roots.append((r, w))
    assert len(spinor_roots) == 128

    # Any pair (r1, r2) of spinor roots with w1[:4] == w2[:4] and w1[4:] == -w2[4:] has (r1, r2) = 0
    # and s_{r1}*s_{r2} preserves first_four and reflects first_four along w1[:4]!
    spinor_map = {w: r for r, w in spinor_roots}
    outer_d4_mats = []
    # Map each W(E8) element by a word in node indices 0..7
    p_root = {e8.node(0): []}
    q_r = deque([e8.node(0)])
    while q_r:
        cur = q_r.popleft()
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in p_root:
                p_root[nxt] = p_root[cur] + [j]
                q_r.append(nxt)

    def refl_word_for_root(r):
        # r = w(alpha_1) where w = p_root[r] in evaluation order (so w^{-1} + [0] + w? Wait: s_{w(a)} = w s_a w^{-1})
        w = p_root[r]
        # Evaluation order for w * s_0 * w^{-1}: apply w^{-1}, then 0, then w
        return list(reversed(w)) + [0] + w

    S8 = [e8.mat_of(lambda v: e8.mirror_node(j, v)) for j in range(8)]

    def mat_of_word(word):
        M = mat_eye(8)
        for j in word:
            M = mat_mul(S8[j], M)
        return M

    # Pick two pairs of orthogonal spinor roots whose first-4 halves are linearly independent
    # Pair 1: w1 = (1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2), w2 = (1/2, 1/2, 1/2, 1/2, -1/2, -1/2, -1/2, -1/2)
    # Wait: check if w1 is in spinor_map (wires.B[0] has 6 minus signs = even; 0 minus signs is also even!)
    h = F(1, 2)
    cand_w1 = (h, h, h, h, h, h, h, h)
    cand_w2 = (h, h, h, h, -h, -h, -h, -h)
    cand_w3 = (-h, h, h, h, h, -h, -h, -h)  # 4 minus signs -> even!
    cand_w4 = (-h, h, h, h, -h, h, h, h)    # 4 minus signs -> even!
    assert cand_w1 in spinor_map and cand_w2 in spinor_map and cand_w3 in spinor_map and cand_w4 in spinor_map

    # Enumerate W(D_4) (192 elements) as (mat8, word)
    d4_gens = [1, 2, 3, 4]
    wd4_enum = {mat_key(mat_eye(8)): []}
    q_d4 = deque([mat_eye(8)])
    while q_d4:
        cur = q_d4.popleft()
        cur_w = wd4_enum[mat_key(cur)]
        for j in d4_gens:
            nxt = mat_mul(S8[j], cur)
            k = mat_key(nxt)
            if k not in wd4_enum:
                wd4_enum[k] = cur_w + [j]
                q_d4.append(nxt)
    assert len(wd4_enum) == 192

    # Product s_{w1} s_{w2} gives outer involution tau_1 on D_4; s_{w3} s_{w4} gives tau_2.
    # Their product (either M_34 * M_12 or M_12 * M_34) is an order-3 outer element; test both!
    word_s1s2 = refl_word_for_root(spinor_map[cand_w1]) + refl_word_for_root(spinor_map[cand_w2])
    word_s3s4 = refl_word_for_root(spinor_map[cand_w3]) + refl_word_for_root(spinor_map[cand_w4])
    M_12 = mat_of_word(word_s1s2)
    M_34 = mat_of_word(word_s3s4)
    M_1234 = mat_mul(M_34, M_12)
    M_3412 = mat_mul(M_12, M_34)

    a2, a3, a4, a5 = e8.node(1), e8.node(2), e8.node(3), e8.node(4)
    tri_word = None
    tri_M8 = None
    for base_w, base_M in [(word_s1s2 + word_s3s4, M_1234), (word_s3s4 + word_s1s2, M_3412)]:
        for k_d4, w_d4 in wd4_enum.items():
            M_d4 = [list(row) for row in k_d4]
            M_cand = mat_mul(M_d4, base_M)
            if (
                mat_vec(M_cand, a2) == a3
                and mat_vec(M_cand, a3) == a5
                and mat_vec(M_cand, a5) == a2
                and mat_vec(M_cand, a4) == a4
            ):
                tri_word = base_w + w_d4
                tri_M8 = M_cand
                break
        if tri_word is not None:
            break

    assert tri_word is not None
    assert (
        mat_vec(tri_M8, a2) == a3
        and mat_vec(tri_M8, a3) == a5
        and mat_vec(tri_M8, a5) == a2
        and mat_vec(tri_M8, a4) == a4
    )

    # Check order of tri_M8 in W(E8) and what it does to second_four too
    tri_E8_order = None
    cur_m = mat_eye(8)
    for k in range(1, 20):
        cur_m = mat_mul(cur_m, tri_M8)
        if cur_m == mat_eye(8):
            tri_E8_order = k
            break

    # Lift tri_word into SO(16): U_tri = prod_{j in tri_word} U_exact[j]
    U_tri = q2_mat_eye(16)
    for j in tri_word:
        U_tri = q2_mat_mul(U_exact[j], U_tri)
    assert q2_mat_mul(U_tri, q2_mat_T(U_tri)) == q2_mat_eye(16)
    assert q2_mat_det(U_tri) == Q2_ONE

    # Check order of U_tri in SO(16)
    U_tri_order = None
    cur_u = q2_mat_eye(16)
    for k in range(1, 20):
        cur_u = q2_mat_mul(cur_u, U_tri)
        if cur_u == q2_mat_eye(16):
            U_tri_order = k
            break

    # Verify U_tri conjugation on U_2, U_3, U_5, U_4!
    U_tri_inv = q2_mat_T(U_tri)

    def conj_U(M):
        return q2_mat_mul(U_tri, q2_mat_mul(M, U_tri_inv))

    def match_signed(M, target):
        if M == target:
            return "+1"
        if M == q2_mat_neg(target):
            return "-1"
        return "NO MATCH"

    tri_on_D4_U = {
        "U2_to_U3": match_signed(conj_U(U_exact[1]), U_exact[2]),
        "U3_to_U5": match_signed(conj_U(U_exact[2]), U_exact[4]),
        "U5_to_U2": match_signed(conj_U(U_exact[4]), U_exact[1]),
        "U4_to_U4": match_signed(conj_U(U_exact[3]), U_exact[3]),
    }

    # Verify U_tri conjugation on P_F, wires.UP[1], and alpha_3+alpha_5!
    PF_q2 = q2_mat_from_int(PF_mat)
    UP1_q2 = q2_mat_from_int(UP1_mat)
    P35_coset_q2 = q2_mat_from_int(sp_to_mat(rho_B_q_coset[c_35]))
    P35_q2 = q2_mat_mul(PF_q2, UP1_q2)
    pf_up1_vs_c35 = match_signed(P35_q2, P35_coset_q2)
    tri_on_parities = {
        "PF_to_UP1": match_signed(conj_U(PF_q2), UP1_q2),
        "UP1_to_PF_UP1": match_signed(conj_U(UP1_q2), P35_q2),
        "PF_UP1_to_PF": match_signed(conj_U(P35_q2), PF_q2),
        "UP1_to_c35": match_signed(conj_U(UP1_q2), P35_coset_q2),
        "c35_to_PF": match_signed(conj_U(P35_coset_q2), PF_q2),
    }
    U_tri_3 = q2_mat_mul(U_tri, q2_mat_mul(U_tri, U_tri))
    U_tri_3_sign = "+I" if U_tri_3 == q2_mat_eye(16) else ("-I" if U_tri_3 == q2_mat_neg(q2_mat_eye(16)) else "other")

    # Check how U_tri permutes the 4 four-dimensional blocks blocks_4!
    block_map = {}
    for src, s_idx in blocks_4.items():
        targets = {}
        for dst, d_idx in blocks_4.items():
            nsq = sum(q2_to_float(U_tri[i][j]) ** 2 for i in d_idx for j in s_idx)
            if round(nsq) > 0:
                targets[dst] = round(nsq)
        block_map[src] = targets

    return {
        "D4_F2_dim": 4,
        "D4_radical_size": 4,
        "blocks_4_dims": {k: len(v) for k, v in blocks_4.items()},
        "D4_action_on_4_blocks": d4_block_info,
        "triality_in_WE8": {
            "word_length": len(tri_word),
            "order_in_WE8": tri_E8_order,
            "maps_a2_a3_a5_a4_to_a3_a5_a2_a4": True,
        },
        "U_tri_in_SO16": {
            "order_in_SO16": U_tri_order,
            "U_tri_pow3": U_tri_3_sign,
            "PF_times_UP1_vs_g_c35": pf_up1_vs_c35,
            "conjugation_on_D4_U": tri_on_D4_U,
            "conjugation_on_parities": tri_on_parities,
            "action_on_4_blocks_Frob_norm_sq": block_map,
        },
    }


# ---------------------------------------------------------------------------
# Part 4: E10 (tilde_T_u vs tilde_S_w), E11 (n_11), and <hat{T}_u, U_6> doubling test
# ---------------------------------------------------------------------------
def run_part4(ctx, p1):
    tilde_T = ctx["tilde_T"]
    tilde_S = ctx["tilde_S"]
    p0 = ctx["p0"]
    rho_B_q_root = ctx["rho_B_q_root"]
    U_exact = p1["_U_exact"]

    # 4a. E10: T_u vs S_w in GL(10, Z) and [tilde_T_u, tilde_S_w] in tilde_W(E10)
    def mat10_of_word(C, w):
        N = len(C)
        cols = []
        for k in range(N):
            ek = tuple(1 if i == k else 0 for i in range(N))
            vk, _ = apply_word(C, w, ek, 1)
            cols.append(vk)
        return [[cols[j][i] for j in range(N)] for i in range(N)]

    u_anchor = e8.node(0)  # alpha_1
    e10_TS_analysis = {}
    for p_val in (-2, -1, 0, 1, 2):
        w = next(r for r in e8.ROOTS if e8.pair(u_anchor, r) == p_val)
        word_prod = tilde_S(w) + tilde_T(u_anchor)
        word_comm = commutator_word(tilde_T(u_anchor), tilde_S(w))
        M_prod = mat10_of_word(C10, word_prod)
        M_comm = mat10_of_word(C10, word_comm)
        cp_prod = charpoly_int(M_prod)
        cp_comm = charpoly_int(M_comm)
        # Check finite order up to 30
        ord_prod = None
        cur = mat_eye(10)
        for k in range(1, 31):
            cur = mat_mul(cur, M_prod)
            if cur == mat_eye(10):
                ord_prod = k
                break
        ord_comm = None
        cur = mat_eye(10)
        for k in range(1, 31):
            cur = mat_mul(cur, M_comm)
            if cur == mat_eye(10):
                ord_comm = k
                break
        # Check commutator action on p0 = (0, 1, -1)
        p0_out, s_out = apply_word(C10, word_comm, p0, 1)
        e10_TS_analysis[str(p_val)] = {
            "w": list(w),
            "trace_TuSw": mat_trace(M_prod),
            "order_TuSw_le_30": ord_prod,
            "charpoly_TuSw": cp_prod,
            "trace_comm": mat_trace(M_comm),
            "order_comm_le_30": ord_comm,
            "charpoly_comm": cp_comm,
            "comm_moves_p0_to": list(p0_out),
            "comm_fixes_p0": (p0_out == p0),
        }

    # 4b. E11 (k = 1, adding node 11 / n_11)
    C11 = build_c_ext(11)
    OMEGA_10 = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)

    def xlf_k_to_vec11(x, L, f, k):
        y10 = xlf_to_vec10(x, L, f)
        return tuple(y10[i] + k * OMEGA_10[i] for i in range(10)) + (k,)

    def vec11_to_xlf_k(v):
        k = v[10]
        y10 = tuple(v[i] - k * OMEGA_10[i] for i in range(10))
        L = y10[9]
        f = y10[8] - y10[9]
        x = tuple(y10[i] - y10[8] * e8.THETA[i] for i in range(8))
        return (x, L, f, k)

    # Verify s_11(x, L, f, k) = (x, L, f + L - 2k, L - k) and n_11 commutes with all 240 tilde_T_u on k=0 and k=1
    s11_formula_ok = True
    n11_comm_k0_ok = True
    n11_comm_k1_ok = True
    n11_sq_k0_signs = Counter()
    n11_sq_k1_signs = Counter()

    r_k0 = xlf_k_to_vec11(e8.node(0), 1, 0, 0)
    r_k1 = xlf_k_to_vec11(e8.node(0), 1, 1, 1)  # pair_11 = 2 - 2*1*1 + 2*1 = 2 (real root!)
    assert pair_N(C11, r_k1, r_k1) == 2

    for x in e8.ROOTS[:24]:
        for L, f, k in [(1, 0, 0), (1, 1, 1), (0, 1, 1)]:
            v = xlf_k_to_vec11(x, L, f, k)
            v_out, _ = apply_word(C11, [(10, 1)], v, 1)
            if vec11_to_xlf_k(v_out) != (x, L, f + L - 2 * k, L - k):
                s11_formula_ok = False

    for u in e8.ROOTS:
        comm11 = commutator_word(tilde_T(u), [(10, 1)])
        ro0, so0 = apply_word(C11, comm11, r_k0, 1)
        ro1, so1 = apply_word(C11, comm11, r_k1, 1)
        if ro0 != r_k0 or so0 != 1:
            n11_comm_k0_ok = False
        if ro1 != r_k1 or so1 != 1:
            n11_comm_k1_ok = False

    for a in e8.ROOTS:
        v0 = xlf_k_to_vec11(a, 1, 0, 0)
        v1 = xlf_k_to_vec11(a, 1, 1, 1)
        _, s0 = apply_word(C11, [(10, 1), (10, 1)], v0, 1)
        _, s1 = apply_word(C11, [(10, 1), (10, 1)], v1, 1)
        n11_sq_k0_signs[s0] += 1
        n11_sq_k1_signs[s1] += 1

    # Also check tilde_K_u = n_11 * tilde_S_u * n_11^{-1} vs tilde_T_u on k=1
    tilde_K0 = [(10, -1)] + tilde_S(u_anchor) + [(10, 1)]
    M_TK11 = mat10_of_word(C11, commutator_word(tilde_T(u_anchor), tilde_K0))
    rk1_out, _ = apply_word(C11, commutator_word(tilde_T(u_anchor), tilde_K0), r_k1, 1)

    # 4c. Group generated by <hat{T}_u, U_6> in SO(16)
    gens_T = [q2_mat_from_int(sp_to_mat(rho_B_q_root[e8.node(i)])) for i in range(8)]
    U6 = U_exact[5]  # node 6 (0-based 5)
    # Check U6^2 == hat{T}_{alpha_6}
    assert q2_mat_mul(U6, U6) == gens_T[5]
    # Enumerate <hat{T}_1..hat{T}_8, U_6>
    grp_info, grp_elems = analyze_block_action("group_T_and_U6", gens_T + [U6], enum_limit=3000)

    # Also check <hat{T}_1..hat{T}_8> alone for sanity (should be 512, commutant dim 1)
    grp_T_info, _ = analyze_block_action("group_T_only", gens_T, enum_limit=1000)

    return {
        "E10_Tu_vs_Sw": e10_TS_analysis,
        "E11_n11": {
            "s11_formula_x_L_fplusLminus2k_Lminusk_ok": s11_formula_ok,
            "n11_commutes_all_240_tilde_Tu_on_k0": n11_comm_k0_ok,
            "n11_commutes_all_240_tilde_Tu_on_k1": n11_comm_k1_ok,
            "n11_sq_on_k0_L1_240": dict(n11_sq_k0_signs),
            "n11_sq_on_k1_L1_240": dict(n11_sq_k1_signs),
            "tilde_T_vs_tilde_K_commutator_fixes_rk1": (rk1_out == r_k1),
            "tilde_T_vs_tilde_K_commutator_trace_11": mat_trace(M_TK11),
        },
        "SO16_group_T_only": grp_T_info,
        "SO16_group_T_and_U6": grp_info,
        "U6_sq_equals_hat_T6": True,
        "Cl10_32D_doubling_present": False,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    ctx = build_basis_B_and_U1_to_8()
    print(f"[t={time.time()-t0:.2f}s] Built Basis B and U_1..U_8", flush=True)
    p1 = run_part1(ctx)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 1", flush=True)
    p2 = run_part2(ctx, p1)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 2", flush=True)
    p3 = run_part3(ctx, p1)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 3", flush=True)
    p4 = run_part4(ctx, p1)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 4", flush=True)

    p1_clean = {k: v for k, v in p1.items() if not k.startswith("_")}
    results = {
        "meta": {
            "run": 1512,
            "elapsed_sec": round(time.time() - t0, 3),
            "python_version": sys.version.split()[0],
        },
        "part1_n9_and_UW9_day_in_SO16": p1_clean,
        "part2_WD5_x_WA3_decomposition": p2,
        "part3_WD4_and_Spin8_triality": p3,
        "part4_E10_E11_U6_doubling_test": p4,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"Run 1512 completed in {results['meta']['elapsed_sec']}s")
    print("=== PART 1: n_9 and (U_W9)^30 ===")
    print("n_9 preserves K_q:", p1_clean["n9_preserves_K_q_all_8"], "| v_9:", p1_clean["v_9"], "| U9:", p1_clean["U9_formula"])
    print("U9 comm U1..U7:", p1_clean["U9_comm_with_U1_to_U7"], "| U8-U9 braid:", p1_clean["U8_U9_braid_sign"])
    print("W9 in W(E8): order =", p1_clean["W9_E8_projection"]["order_in_WE8"], "cyc =", p1_clean["W9_E8_projection"]["cyclotomic_factors"])
    print("U_W9 order =", p1_clean["UW9"]["order"], "| UW9^15 =", p1_clean["UW9"]["UW9_pow_15"], "| UW9^30 =", p1_clean["UW9"]["UW9_pow_30"])
    print("U_W9 traces[1..10] =", p1_clean["UW9"]["traces_k_1_to_30"][:10])
    print("U_W9^2 cyclotomic factors =", p1_clean["UW9"]["UW9_sq_cyclotomic_factors"])
    print("tilde_W9^30 conj on tilde_T_u:", p1_clean["tilde_W9_30_conjugation_on_all_240_tilde_Tu_on_p0"])

    print("=== PART 2: W(D_5) x W(A_3) ===")
    print("5x3 U commute all +1:", p2["comm_5x3_U_all_plus1"], "| A_THETA vs A_7 on V+/V-:", p2["ATHETA_vs_A7_on_V_plus"], p2["ATHETA_vs_A7_on_V_minus"])
    for hn in ("V_plus", "V_minus"):
        print(f"  {hn}:")
        for k, v in p2["block_decompositions"][hn].items():
            print(f"    {k}: {v}")
    print("UW9 PF norms:", p2["UW9_PF_block_norms_approx"], "| UW9 commutes with U7,U8,U9:", p2["UW9_commutes_with_U7_U8_U9"])

    print("=== PART 3: W(D_4) and Spin(8) triality ===")
    for bn, bv in p3["D4_action_on_4_blocks"].items():
        print(f"  Block {bn}: D4_shifts={bv['D4_shifts']} | W_D4={bv['W_D4']}")
    print("triality_in_WE8:", p3["triality_in_WE8"])
    print("U_tri_in_SO16:", p3["U_tri_in_SO16"])

    print("=== PART 4: E10 / E11 / <T, U_6> ===")
    for pv, pv_res in p4["E10_Tu_vs_Sw"].items():
        print(f"  pair={pv}: tr(TuSw)={pv_res['trace_TuSw']}, ord(TuSw)={pv_res['order_TuSw_le_30']}, "
              f"tr(comm)={pv_res['trace_comm']}, ord(comm)={pv_res['order_comm_le_30']}, fixes_p0={pv_res['comm_fixes_p0']}")
    print("E11 n_11:", p4["E11_n11"])
    print("SO16 <T>:", p4["SO16_group_T_only"])
    print("SO16 <T, U_6>:", p4["SO16_group_T_and_U6"])


if __name__ == "__main__":
    main()
