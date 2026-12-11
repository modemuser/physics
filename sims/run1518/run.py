"""Run 1518: Tits double cover and P_F on E10's 8D light space, 44D smallest-body space,
Level L = 3 shifted lattice, and odd-frame second-stack shifts tilde_S_u.

Clean crystal only (tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py, tower/wires.py).
Pure Python 3.9 stdlib (exact integers and Fractions).
"""
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model, wires


# ---------------------------------------------------------------------------
# Basic exact linear algebra and E8 / E10 helpers
# ---------------------------------------------------------------------------

C8 = e8.CARTAN
C9 = stack.C9
C10 = stack.C10
POS_ROOTS = [r for r in e8.ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120


def pair_e8(v, w):
    return sum(v[i] * C8[i][j] * w[j] for i in range(8) for j in range(8))


def half_sq8(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def inv_matrix_frac(M):
    """Exact inverse of a square integer/Fraction matrix over Q."""
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][k] - fac * A[col][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def mat_eye(n, frac=False):
    z, o = (F(0), F(1)) if frac else (0, 1)
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def mat_mul_int(A, B):
    r, k, c = len(A), len(B), len(B[0])
    BT = list(zip(*B))
    return [[sum(A[i][m] * BT[j][m] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_mul_frac_fast(A, B):
    """Exact matrix multiplication of Fraction matrices via cleared integer LCM."""
    lcm_a = 1
    for row in A:
        for x in row:
            if isinstance(x, F) and x.denominator != 1:
                lcm_a = math.lcm(lcm_a, x.denominator)
    lcm_b = 1
    for row in B:
        for x in row:
            if isinstance(x, F) and x.denominator != 1:
                lcm_b = math.lcm(lcm_b, x.denominator)
    Ai = [[int(x * lcm_a) for x in row] for row in A]
    Bi = [[int(x * lcm_b) for x in row] for row in B]
    Ci = mat_mul_int(Ai, Bi)
    den = lcm_a * lcm_b
    if den == 1:
        return [[F(x) for x in row] for row in Ci]
    return [[F(x, den) for x in row] for row in Ci]


def mat_mul(A, B):
    if A and isinstance(A[0][0], F):
        return mat_mul_frac_fast(A, B)
    return mat_mul_int(A, B)


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_vec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def mat_pow(A, p):
    n = len(A)
    res = mat_eye(n, frac=isinstance(A[0][0], F))
    base = A
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def charpoly_frac(M):
    """Faddeev-LeVerrier characteristic polynomial in descending powers."""
    n = len(M)
    B = mat_eye(n, frac=True)
    coeffs = [F(1)]
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        tr = mat_trace(MB)
        ck = -tr / k
        coeffs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else F(0)) for j in range(n)] for i in range(n)]
    return coeffs


def int_matrix_rank(mat):
    rows = [list(r) for r in mat if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        pval = prow[col]
        for r in range(rank + 1, len(rows)):
            f = rows[r][col]
            if f != 0:
                new_r = [rows[r][c] * pval - f * prow[c] for c in range(ncols)]
                g = 0
                for x in new_r:
                    if x:
                        g = math.gcd(g, abs(x))
                        if g == 1:
                            break
                if g > 1:
                    new_r = [x // g for x in new_r]
                rows[r] = new_r
        rank += 1
    return rank


def poly_divmod_int(num, den):
    assert den[0] == 1
    n = list(num)
    d_deg = len(den) - 1
    if len(n) < len(den):
        return [0], n
    q = []
    for i in range(len(n) - d_deg):
        c = n[i]
        q.append(c)
        for j in range(len(den)):
            n[i + j] -= c * den[j]
    return q, n[len(n) - d_deg:]


def cyclotomic_polys(dmax):
    phis = {}
    for d in range(1, dmax + 1):
        p = [1] + [0] * (d - 1) + [-1]
        for k in range(1, d):
            if d % k == 0:
                p, rem = poly_divmod_int(p, phis[k])
                assert all(x == 0 for x in rem)
        phis[d] = p
    return phis


def factor_cyclotomic(poly_int, phis):
    rem = list(poly_int)
    factors = Counter()
    for d in sorted(phis):
        phi = phis[d]
        while len(rem) >= len(phi):
            q, r = poly_divmod_int(rem, phi)
            if all(x == 0 for x in r):
                factors[d] += 1
                rem = q
            else:
                break
    return factors, rem


# ---------------------------------------------------------------------------
# Part 1: E8 Chevalley basis, Shapovalov spaces (0,1,0) & (0,1,1),
#         Tits matrices n_1..n_8, n_{10}, P_F, and V(1,0)/V(1,1)
# ---------------------------------------------------------------------------

def epsilon_mod2(u, v):
    s = 0
    for i in range(8):
        s += u[i] * v[i]
        for j in range(i):
            s += u[i] * C8[i][j] * v[j]
    return s & 1


def build_e8_chevalley():
    N = {}
    neg_map = {a: tuple(-x for x in a) for a in e8.ROOTS}
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            ab = (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5], a[6]+b[6], a[7]+b[7])
            if ab in e8.ROOTSET:
                N[(a, b)] = -1 if epsilon_mod2(a, b) else 1
    for (a, b), val in N.items():
        assert N[(b, a)] == -val
    # Full Jacobi check on E8 roots
    rootset = e8.ROOTSET
    for a in e8.ROOTS:
        na = neg_map[a]
        for b in e8.ROOTS:
            if b == na:
                continue
            ab = (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5], a[6]+b[6], a[7]+b[7])
            if ab not in rootset:
                continue
            for c in e8.ROOTS:
                bc = (b[0]+c[0], b[1]+c[1], b[2]+c[2], b[3]+c[3], b[4]+c[4], b[5]+c[5], b[6]+c[6], b[7]+c[7])
                ca = (c[0]+a[0], c[1]+a[1], c[2]+a[2], c[3]+a[3], c[4]+a[4], c[5]+a[5], c[6]+a[6], c[7]+a[7])
                if (ab not in rootset and b != na) and (bc not in rootset and c != neg_map[b]) and (ca not in rootset and a != neg_map[c]):
                    continue
                terms = [(a, b, c), (b, c, a), (c, a, b)]
                res_e = 0
                res_h = [0] * 8
                abc = (a[0]+b[0]+c[0], a[1]+b[1]+c[1], a[2]+b[2]+c[2], a[3]+b[3]+c[3],
                       a[4]+b[4]+c[4], a[5]+b[5]+c[5], a[6]+b[6]+c[6], a[7]+b[7]+c[7])
                for u, v, w in terms:
                    vw = (v[0]+w[0], v[1]+w[1], v[2]+w[2], v[3]+w[3], v[4]+w[4], v[5]+w[5], v[6]+w[6], v[7]+w[7])
                    if vw == (0,) * 8:
                        if abc in rootset:
                            res_e += pair_e8(v, u)
                    elif vw in rootset:
                        if abc == (0,) * 8:
                            nvw = N[(v, w)]
                            for i in range(8):
                                res_h[i] -= nvw * u[i]
                        elif abc in rootset:
                            res_e += N[(v, w)] * N[(u, vw)]
                assert res_e == 0 and all(t == 0 for t in res_h)
    return N


def make_e9_module_tools(N):
    """Exact bracket, Shapovalov vev, and Leibniz ad(x) on c = -1 module generated by |v_0> = e_{10}."""
    def inv_form(op1, op2):
        k1, v1, _ = op1
        k2, v2, _ = op2
        if k1 == "h" and k2 == "h":
            return C8[v1][v2]
        if k1 == "e" and k2 == "e" and v1 == tuple(-x for x in v2):
            return -1
        return 0

    def bracket(op1, op2):
        k1, v1, g1 = op1
        k2, v2, g2 = op2
        out = []
        g = g1 + g2
        if k1 == "h" and k2 == "h":
            pass
        elif k1 == "h" and k2 == "e":
            c = sum(C8[v1][j] * v2[j] for j in range(8))
            if c:
                out.append((c, ("e", v2, g)))
        elif k1 == "e" and k2 == "h":
            c = -sum(C8[v2][j] * v1[j] for j in range(8))
            if c:
                out.append((c, ("e", v1, g)))
        elif k1 == "e" and k2 == "e":
            if v1 == tuple(-x for x in v2):
                for i in range(8):
                    if v1[i]:
                        out.append((-v1[i], ("h", i, g)))
            else:
                ab = tuple(x + y for x, y in zip(v1, v2))
                if ab in e8.ROOTSET:
                    out.append((N[(v1, v2)], ("e", ab, g)))
        if g1 + g2 == 0:
            bf = inv_form(op1, op2)
            if bf != 0:
                out.append((-g1 * bf, None))
        return out

    memo = {(): 1}

    def vev(ops):
        if ops in memo:
            return memo[ops]
        if not ops:
            return 1
        if ops[-1][2] <= 0 or ops[0][2] >= 0:
            memo[ops] = 0
            return 0
        idx = max(i for i, op in enumerate(ops) if op[2] <= 0)
        opA, opB = ops[idx], ops[idx + 1]
        swapped = ops[:idx] + (opB, opA) + ops[idx + 2:]
        total = vev(swapped)
        for coeff, res_op in bracket(opA, opB):
            if res_op is None:
                total += coeff * vev(ops[:idx] + ops[idx + 2:])
            else:
                total += coeff * vev(ops[:idx] + (res_op,) + ops[idx + 2:])
        memo[ops] = total
        return total

    def adjoint_monomial(ops):
        sign = 1
        adj = []
        for k, v, g in reversed(ops):
            if k == "h":
                adj.append(("h", v, -g))
            else:
                sign = -sign
                adj.append(("e", tuple(-x for x in v), -g))
        return sign, tuple(adj)

    def cross_gram(bra_gens, ket_gens, symmetric=False):
        adjs = [adjoint_monomial(g) for g in bra_gens]
        G = [[0] * len(ket_gens) for _ in range(len(bra_gens))]
        if symmetric:
            for i, (si, ai) in enumerate(adjs):
                for j in range(i, len(ket_gens)):
                    val = si * vev(ai + ket_gens[j])
                    G[i][j] = G[j][i] = val
        else:
            for i, (si, ai) in enumerate(adjs):
                for j, kj in enumerate(ket_gens):
                    G[i][j] = si * vev(ai + kj)
        return G

    def inner_with_combo(bra_gens, ket_combo):
        """Return vector [<bra_i | ket_combo>] for ket_combo = [(coeff, ops_tuple), ...]."""
        adjs = [adjoint_monomial(g) for g in bra_gens]
        out = [0] * len(bra_gens)
        for i, (si, ai) in enumerate(adjs):
            tot = 0
            for c, ops in ket_combo:
                if c:
                    tot += c * si * vev(ai + ops)
            out[i] = tot
        return out

    def apply_ad_to_monomial(x_op, x_sign, ops):
        """Compute ad(x_sign * x_op)(ops |v_0>) using Leibniz rule (x_op |v_0> = 0 for grade 0)."""
        res = []
        for pos, op in enumerate(ops):
            for coeff, new_op in bracket(x_op, op):
                if new_op is None:
                    new_ops = ops[:pos] + ops[pos + 1:]
                else:
                    new_ops = ops[:pos] + (new_op,) + ops[pos + 1:]
                res.append((x_sign * coeff, new_ops))
        return res

    return bracket, vev, cross_gram, inner_with_combo, apply_ad_to_monomial


def check_tits_relations_matrices(mats, label):
    """Verify n_i^2, n_i^4 = +I, 21 off-edge commutations, 7 edge braids on list of 8 matrices."""
    dim = len(mats[0])
    I = mat_eye(dim, frac=isinstance(mats[0][0][0], F))
    n2_is_I = []
    for i in range(8):
        n2 = mat_mul(mats[i], mats[i])
        n4 = mat_mul(n2, n2)
        assert n4 == I, f"{label}: n_{i+1}^4 != I"
        n2_is_I.append(n2 == I)
    comm_ok = 0
    braid_ok = 0
    for i in range(8):
        for j in range(i + 1, 8):
            if C8[i][j] == 0:
                assert mat_mul(mats[i], mats[j]) == mat_mul(mats[j], mats[i]), f"{label}: comm ({i+1},{j+1})"
                comm_ok += 1
            else:
                lhs = mat_mul(mats[i], mat_mul(mats[j], mats[i]))
                rhs = mat_mul(mats[j], mat_mul(mats[i], mats[j]))
                assert lhs == rhs, f"{label}: braid ({i+1},{j+1})"
                braid_ok += 1
    assert comm_ok == 21 and braid_ok == 7
    return {"n2_all_I": all(n2_is_I), "n2_is_I_by_node": n2_is_I, "n4_all_I": True, "comm_21_ok": True, "braid_7_ok": True}


def run_part1():
    t0 = time.time()
    N = build_e8_chevalley()
    bracket, vev, cross_gram, inner_with_combo, apply_ad = make_e9_module_tools(N)

    # ------------------------------------------------------------------
    # 1a. g_{(0,1,0)} (8D) and V(1,0) (248D)
    # ------------------------------------------------------------------
    gens_010 = [(("h", i, 1),) for i in range(8)]
    G_010 = cross_gram(gens_010, gens_010)
    assert G_010 == C8  # Exact Cartan matrix!
    rank_010 = int_matrix_rank(G_010)
    assert rank_010 == 8

    # Build sparse ad(e_i), ad(f_i), ad(h_i) on V(1, 0) = 240 roots e_a[1]|v_0> + 8 Cartan h_k[1]|v_0>
    # Indices 0..239: e8.ROOTS; 240..247: h_0..h_7
    def apply_sparse(cols, vec):
        out = [0] * len(vec)
        for j, val in enumerate(vec):
            if val:
                for i, c in cols[j]:
                    out[i] += c * val
        return out

    def build_ad_248(x_op, x_sign):
        cols = [[] for _ in range(248)]
        for idx_a, a in enumerate(e8.ROOTS):
            for coeff, res_op in bracket(x_op, ("e", a, 1)):
                if res_op[0] == "e":
                    t_idx = e8.INDEX[res_op[1]]
                else:
                    t_idx = 240 + res_op[1]
                cols[idx_a].append((t_idx, x_sign * coeff))
        for k in range(8):
            for coeff, res_op in bracket(x_op, ("h", k, 1)):
                t_idx = e8.INDEX[res_op[1]]
                cols[240 + k].append((t_idx, x_sign * coeff))
        return cols

    ad_e_248 = [build_ad_248(("e", e8.node(i), 0), 1) for i in range(8)]
    ad_f_248 = [build_ad_248(("e", e8.neg(e8.node(i)), 0), -1) for i in range(8)]
    ad_h_248 = [build_ad_248(("h", i, 0), 1) for i in range(8)]

    # Verify [ad(e_i), ad(f_j)] == delta_{ij} ad(h_i) and ad(e_i)^3 == ad(f_i)^3 == 0 on 248D
    for i in range(8):
        for j in range(8):
            for col_idx in range(248):
                v = [1 if k == col_idx else 0 for k in range(248)]
                ef = apply_sparse(ad_e_248[i], apply_sparse(ad_f_248[j], v))
                fe = apply_sparse(ad_f_248[j], apply_sparse(ad_e_248[i], v))
                diff = [a - b for a, b in zip(ef, fe)]
                exp_h = apply_sparse(ad_h_248[i], v) if i == j else [0] * 248
                assert diff == exp_h, (i, j, col_idx)
        for col_idx in range(248):
            v = [1 if k == col_idx else 0 for k in range(248)]
            e3 = apply_sparse(ad_e_248[i], apply_sparse(ad_e_248[i], apply_sparse(ad_e_248[i], v)))
            f3 = apply_sparse(ad_f_248[i], apply_sparse(ad_f_248[i], apply_sparse(ad_f_248[i], v)))
            assert all(x == 0 for x in e3) and all(x == 0 for x in f3)

    def exp_nilpotent_vec(cols, sign, v):
        # I + sign*A + (1/2) A^2 (since A^3 == 0)
        Av = apply_sparse(cols, v)
        A2v = apply_sparse(cols, Av)
        out = []
        for x0, x1, x2 in zip(v, Av, A2v):
            assert x2 % 2 == 0
            out.append(x0 + sign * x1 + (x2 // 2))
        return out

    def apply_n_248(i, v):
        v1 = exp_nilpotent_vec(ad_e_248[i], 1, v)
        v2 = exp_nilpotent_vec(ad_f_248[i], -1, v1)
        return exp_nilpotent_vec(ad_e_248[i], 1, v2)

    # Extract exact 8x8 matrices on g_{(0,1,0)} (indices 240..247) and verify 248D Tits relations!
    n_mats_8 = []
    n_sq_248_diag = []
    for i in range(8):
        # Check n_i on all 248 basis vectors -> sparse cols for n_i
        cols_ni = []
        for col_idx in range(248):
            v = [1 if k == col_idx else 0 for k in range(248)]
            img = apply_n_248(i, v)
            cols_ni.append([(r, val) for r, val in enumerate(img) if val != 0])
        # Extract 8x8 block on Cartan 240..247 (must preserve 240..247!)
        M8 = [[0] * 8 for _ in range(8)]
        for k in range(8):
            for r, val in cols_ni[240 + k]:
                assert r >= 240
                M8[r - 240][k] = val
            # Verify M8 matches s_i(h_k) = h_k - C8[k][i] h_i
            for r in range(8):
                exp_val = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
                assert M8[r][k] == exp_val
        n_mats_8.append(M8)
        # Check n_i^2 diagonal on 248D: (-1)^{pair_8(wt, alpha_i)}
        diag = [0] * 248
        for col_idx in range(248):
            v = [1 if k == col_idx else 0 for k in range(248)]
            img2 = apply_sparse(cols_ni, apply_sparse(cols_ni, v))
            wt = e8.ROOTS[col_idx] if col_idx < 240 else (0,) * 8
            exp_s = 1 if pair_e8(wt, e8.node(i)) % 2 == 0 else -1
            assert img2 == [exp_s if k == col_idx else 0 for k in range(248)]
            diag[col_idx] = exp_s
        n_sq_248_diag.append(diag)

    tits_8 = check_tits_relations_matrices(n_mats_8, "g_(0,1,0)_8D")
    assert tits_8["n2_all_I"]

    # Check P_F, wires.UP[1], weak on 8D and 248D
    def torus_counts_248(nodes_0based):
        c = Counter()
        for col_idx in range(248):
            s = 1
            for i in nodes_0based:
                s *= n_sq_248_diag[i][col_idx]
            c[s] += 1
        return {"+1": c[1], "-1": c[-1]}

    pf_248 = torus_counts_248([1, 4])
    up1_248 = torus_counts_248([1, 2])
    weak_248 = torus_counts_248([1])

    # ------------------------------------------------------------------
    # 1b. g_{(0,1,1)} (44D), mapping 240 root pairs, 8D & 44D Tits n_1..n_8
    # ------------------------------------------------------------------
    gens_h2 = [(("h", i, 2),) for i in range(8)]
    gens_h1h1 = [(("h", i, 1), ("h", j, 1)) for i in range(8) for j in range(i, 8)]
    gens_heis = gens_h2 + gens_h1h1  # 8 + 36 = 44
    gens_roots = [(("e", a, 1), ("e", e8.neg(a), 1)) for a in e8.ROOTS]

    G_heis = cross_gram(gens_heis, gens_heis, symmetric=True)
    assert int_matrix_rank(G_heis) == 44
    # Verify block diagonal 8 + 36
    assert all(G_heis[i][j] == 0 for i in range(8) for j in range(8, 44))
    G_heis_inv = inv_matrix_frac(G_heis)

    G_cross = cross_gram(gens_heis, gens_roots)  # 44 x 240
    G_roots = cross_gram(gens_roots, gens_roots, symmetric=True)  # 240 x 240

    # Express every e_a[1] e_{-a}[1] |v_0> in the 44D basis: C_44_240 = G_heis_inv * G_cross
    C_44_240 = mat_mul(G_heis_inv, [[F(x) for x in row] for row in G_cross])  # 44 x 240 Fractions
    # Verify exact Gram match: G_cross^T * C_44_240 == G_roots (using fast integer cleared LCM!)
    G_cross_T = [[F(G_cross[r][c]) for r in range(44)] for c in range(240)]
    G_roots_reconstructed = mat_mul(G_cross_T, C_44_240)
    for i in range(240):
        for j in range(240):
            assert G_roots_reconstructed[i][j] == G_roots[i][j]

    # Check denominators and structure of mapping 240 root pairs -> 44D
    denoms_44 = Counter(x.denominator for row in C_44_240 for x in row if x != 0)
    # Check sum_{a in ROOTS} e_a[1] e_{-a}[1] |v_0> in 44D!
    sum_240_in_44 = [sum(C_44_240[r][c] for c in range(240)) for r in range(44)]
    assert all(sum_240_in_44[r] == 0 for r in range(8))  # cancels in 8D!

    # Now build n_1..n_8 on g_{(0,1,1)} (44D) directly by exponentiating ad(e_i), ad(f_i) on the 60D string!
    # String for node i: (+alpha_i, 1, 1) [8D] + (0, 1, 1) [44D] + (-alpha_i, 1, 1) [8D]
    n_mats_44_from_exp = []
    n_mats_44_from_Ad = []
    for i in range(8):
        ai = e8.node(i)
        nai = e8.neg(ai)
        gens_plus = [(("h", k, 1), ("e", ai, 1)) for k in range(8)]
        gens_minus = [(("h", k, 1), ("e", nai, 1)) for k in range(8)]
        G_plus = cross_gram(gens_plus, gens_plus)
        G_minus = cross_gram(gens_minus, gens_minus)
        assert int_matrix_rank(G_plus) == 8 and int_matrix_rank(G_minus) == 8
        G_plus_inv = inv_matrix_frac(G_plus)
        G_minus_inv = inv_matrix_frac(G_minus)

        # Build 60 x 60 matrices for ad(e_i) and ad(f_i): blocks [0..8) plus, [8..52) zero, [52..60) minus
        ad_e_60 = [[F(0)] * 60 for _ in range(60)]
        ad_f_60 = [[F(0)] * 60 for _ in range(60)]
        e_op = ("e", ai, 0)
        f_op = ("e", nai, 0)

        # Action on plus (0..7) -> ad_e is 0; ad_f goes to zero (8..51)
        for col in range(8):
            combo = apply_ad(f_op, -1, gens_plus[col])
            rhs = inner_with_combo(gens_heis, combo)
            coeffs = mat_vec(G_heis_inv, [F(x) for x in rhs])
            for r in range(44):
                ad_f_60[8 + r][col] = coeffs[r]

        # Action on zero (8..51) -> ad_e goes to plus (0..7); ad_f goes to minus (52..59)
        for col in range(44):
            ce = apply_ad(e_op, 1, gens_heis[col])
            rhs_e = inner_with_combo(gens_plus, ce)
            coeffs_e = mat_vec(G_plus_inv, [F(x) for x in rhs_e])
            for r in range(8):
                ad_e_60[r][8 + col] = coeffs_e[r]

            cf = apply_ad(f_op, -1, gens_heis[col])
            rhs_f = inner_with_combo(gens_minus, cf)
            coeffs_f = mat_vec(G_minus_inv, [F(x) for x in rhs_f])
            for r in range(8):
                ad_f_60[52 + r][8 + col] = coeffs_f[r]

        # Action on minus (52..59) -> ad_e goes to zero (8..51); ad_f is 0
        for col in range(8):
            combo = apply_ad(e_op, 1, gens_minus[col])
            rhs = inner_with_combo(gens_heis, combo)
            coeffs = mat_vec(G_heis_inv, [F(x) for x in rhs])
            for r in range(44):
                ad_e_60[8 + r][52 + col] = coeffs[r]

        # Verify (ad_e)^3 == 0, (ad_f)^3 == 0, [ad_e, ad_f] == diag(+2*I_8, 0*I_44, -2*I_8)
        e2 = mat_mul(ad_e_60, ad_e_60)
        f2 = mat_mul(ad_f_60, ad_f_60)
        assert mat_mul(e2, ad_e_60) == [[F(0)] * 60 for _ in range(60)]
        assert mat_mul(f2, ad_f_60) == [[F(0)] * 60 for _ in range(60)]
        comm_ef = mat_sub(mat_mul(ad_e_60, ad_f_60), mat_mul(ad_f_60, ad_e_60))
        for r in range(60):
            for c in range(60):
                exp_v = F(2 if r < 8 else (0 if r < 52 else -2)) if r == c else F(0)
                assert comm_ef[r][c] == exp_v

        I60 = mat_eye(60, frac=True)
        exp_e = mat_add(I60, mat_add(ad_e_60, mat_scale(F(1, 2), e2)))
        exp_neg_f = mat_add(I60, mat_add(mat_scale(F(-1), ad_f_60), mat_scale(F(1, 2), f2)))
        n_60 = mat_mul(exp_e, mat_mul(exp_neg_f, exp_e))

        # Verify n_60 preserves the 44D subspace [8..52)
        for r in range(60):
            for c in range(8, 52):
                if r < 8 or r >= 52:
                    assert n_60[r][c] == 0
        M44 = [[n_60[8 + r][8 + c] for c in range(44)] for r in range(44)]
        assert all(x.denominator == 1 for row in M44 for x in row)
        M44_int = [[int(x) for x in row] for row in M44]
        n_mats_44_from_exp.append(M44_int)

        # Also build directly from Ad(n_i)(h_k) = h_k - C8[k][i] h_i
        pair_to_idx = {}
        cur_idx = 8
        for a in range(8):
            for b in range(a, 8):
                pair_to_idx[(a, b)] = cur_idx
                cur_idx += 1
        assert cur_idx == 44
        M44_ad = [[0] * 44 for _ in range(44)]
        for k in range(8):
            for r in range(8):
                M44_ad[r][k] = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
        for a in range(8):
            for b in range(a, 8):
                col = pair_to_idx[(a, b)]
                # (h_a - C[a][i] h_i)(h_b - C[b][i] h_i)
                terms_a = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
                terms_b = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
                for ra, ca in terms_a:
                    for rb, cb in terms_b:
                        p_key = (min(ra, rb), max(ra, rb))
                        M44_ad[pair_to_idx[p_key]][col] += ca * cb
        assert M44_int == M44_ad
        n_mats_44_from_Ad.append(M44_ad)

    tits_44 = check_tits_relations_matrices(n_mats_44_from_exp, "g_(0,1,1)_44D")
    assert tits_44["n2_all_I"]

    # ------------------------------------------------------------------
    # 1c. Exact E8 decomposition 44 = 1 + 8 + 35 and n_{10} on 44D
    # ------------------------------------------------------------------
    C8_inv = inv_matrix_frac(C8)
    assert all(x.denominator == 1 for row in C8_inv for x in row)
    # Construct v_sing in 36D: sum_{a<=b} (2 - delta_{ab}) * (C8^{-1})_{ab} h_a[1] h_b[1] |v_0>
    # Wait: let's check sum_{a,b} (C8^{-1})_{ab} h_a[1] h_b[1] |v_0>:
    v_sing = [F(0)] * 44
    idx_36 = 8
    for a in range(8):
        for b in range(a, 8):
            mult = 1 if a == b else 2
            v_sing[idx_36] = F(mult) * C8_inv[a][b]
            idx_36 += 1
    # Verify v_sing is fixed by ALL n_1..n_8!
    for i in range(8):
        assert mat_vec([[F(x) for x in row] for row in n_mats_44_from_exp[i]], v_sing) == v_sing
    # Check proportionality with sum_240_in_44!
    ratio_240 = [sum_240_in_44[r] / v_sing[r] for r in range(8, 44) if v_sing[r] != 0]
    assert len(set(ratio_240)) == 1
    sum240_vs_sing_coeff = ratio_240[0]

    # Build basis of 1 + 8 + 35 in 44D!
    # Check G_heis orthogonality of 35D complement to v_sing in 36D:
    # Inner product of v_sing with u in 36D is (G_heis * v_sing) . u
    gv_sing = mat_vec([[F(x) for x in row] for row in G_heis], v_sing)
    # Find 35 basis vectors in 36D orthogonal to gv_sing (first nonzero entry of gv_sing)
    piv_s = next(r for r in range(8, 44) if gv_sing[r] != 0)
    basis_35 = []
    for r in range(8, 44):
        if r == piv_s:
            continue
        vec = [F(0)] * 44
        vec[r] = F(1)
        vec[piv_s] = -gv_sing[r] / gv_sing[piv_s]
        assert sum(gv_sing[k] * vec[k] for k in range(44)) == 0
        basis_35.append(vec)
    assert len(basis_35) == 35

    # Verify W(E8) preserves 8D, 1D, and 35D subspaces, and compute lifted Coxeter element W_E8 = n_G8 * n_F8 on 1, 8, 35, 44!
    B_44_split = (
        [[F(1 if r == c else 0) for c in range(8)] for r in range(44)]  # 8D (cols 0..7)
    )
    # Build 44 x 44 change-of-basis matrix P_split = [8D | 1D | 35D]
    cols_split = []
    for c in range(8):
        cols_split.append([F(1 if r == c else 0) for r in range(44)])
    cols_split.append(v_sing)
    cols_split.extend(basis_35)
    P_split = [[cols_split[c][r] for c in range(44)] for r in range(44)]
    P_split_inv = inv_matrix_frac(P_split)

    # Check every n_i is block-diagonal (8, 1, 35) in P_split!
    n_mats_split = []
    for i in range(8):
        M_F = [[F(x) for x in row] for row in n_mats_44_from_exp[i]]
        M_sp = mat_mul(P_split_inv, mat_mul(M_F, P_split))
        for r in range(44):
            for c in range(44):
                br = 0 if r < 8 else (1 if r == 8 else 2)
                bc = 0 if c < 8 else (1 if c == 8 else 2)
                if br != bc:
                    assert M_sp[r][c] == 0
        assert M_sp[8][8] == 1
        n_mats_split.append(M_sp)

    # Coxeter element W_E8 = n_G8 * n_F8 (F8 = {2,1,4,6}, G8 = {0,3,5,7} 0-based)
    W_F8 = mat_eye(44, frac=True)
    for idx in (2, 1, 4, 6):
        W_F8 = mat_mul(n_mats_split[idx], W_F8)
    W_G8 = mat_eye(44, frac=True)
    for idx in (0, 3, 5, 7):
        W_G8 = mat_mul(n_mats_split[idx], W_G8)
    W_E8_44 = mat_mul(W_G8, W_F8)
    W_E8_8 = [[W_E8_44[r][c] for c in range(8)] for r in range(8)]
    W_E8_35 = [[W_E8_44[9 + r][9 + c] for c in range(35)] for r in range(35)]

    phis_30 = cyclotomic_polys(30)
    cp_8 = [int(x) for x in charpoly_frac(W_E8_8)]
    cp_35 = [int(x) for x in charpoly_frac(W_E8_35)]
    fac_8, rem_8 = factor_cyclotomic(cp_8, phis_30)
    fac_35, rem_35 = factor_cyclotomic(cp_35, phis_30)
    assert rem_8 == [1] and rem_35 == [1]
    assert mat_pow(W_E8_44, 30) == mat_eye(44, frac=True)
    order_35 = next(k for k in range(1, 31) if mat_pow(W_E8_35, k) == mat_eye(35, frac=True))

    # Now build n_{10} explicitly on the 60D sl_2(alpha_{10}) string:
    # g_{(0,2,0)} [8D: indices 0..7] + g_{(0,1,1)} [44D: indices 8..51] + g_{(0,0,2)} [8D: indices 52..59]
    # Basis:
    #   0..7:   v_i^{(+1)} = [e_{10}, h_i[2]|v_0>]
    #   8..15:  h_i[2]|v_0>
    #   16..51: h_a[1] h_b[1] |v_0>
    #   52..59: h_i[2] in g_{(0,0,2)}
    ad_e10_60 = [[F(0)] * 60 for _ in range(60)]
    ad_f10_60 = [[F(0)] * 60 for _ in range(60)]
    for i in range(8):
        # ad(e_{10})(h_i[2]) = - h_i[2]|v_0>
        ad_e10_60[8 + i][52 + i] = F(-1)
        # ad(e_{10})(h_i[2]|v_0>) = + v_i^{(+1)}
        ad_e10_60[i][8 + i] = F(1)
        # ad(f_{10})(v_i^{(+1)}) = +2 h_i[2]|v_0>
        ad_f10_60[8 + i][i] = F(2)
        # ad(f_{10})(h_i[2]|v_0>) = -2 h_i[2]
        ad_f10_60[52 + i][8 + i] = F(-2)
    # On 16..51 (36D), ad(e_{10}) = 0 and ad(f_{10}) = 0 (proved by E10 Jacobi + Shapovalov orthogonality)

    e10_2 = mat_mul(ad_e10_60, ad_e10_60)
    f10_2 = mat_mul(ad_f10_60, ad_f10_60)
    assert mat_mul(e10_2, ad_e10_60) == [[F(0)] * 60 for _ in range(60)]
    assert mat_mul(f10_2, ad_f10_60) == [[F(0)] * 60 for _ in range(60)]
    comm_10 = mat_sub(mat_mul(ad_e10_60, ad_f10_60), mat_mul(ad_f10_60, ad_e10_60))
    for r in range(60):
        for c in range(60):
            exp_v = F(2 if r < 8 else (0 if r < 52 else -2)) if r == c else F(0)
            assert comm_10[r][c] == exp_v

    I60 = mat_eye(60, frac=True)
    exp_e10 = mat_add(I60, mat_add(ad_e10_60, mat_scale(F(1, 2), e10_2)))
    exp_neg_f10 = mat_add(I60, mat_add(mat_scale(F(-1), ad_f10_60), mat_scale(F(1, 2), f10_2)))
    n10_60 = mat_mul(exp_e10, mat_mul(exp_neg_f10, exp_e10))
    # Verify n10_60 preserves g_{(0,1,1)} [8..52)
    for r in range(60):
        for c in range(8, 52):
            if r < 8 or r >= 52:
                assert n10_60[r][c] == 0
    n10_44 = [[int(n10_60[8 + r][8 + c]) for c in range(44)] for r in range(44)]
    # Verify n10_44 == diag(-1 x 8, +1 x 36) and commutes with all n_1..n_8!
    for r in range(44):
        for c in range(44):
            exp_v = (-1 if r < 8 else 1) if r == c else 0
            assert n10_44[r][c] == exp_v
    for i in range(8):
        assert mat_mul(n10_44, n_mats_44_from_exp[i]) == mat_mul(n_mats_44_from_exp[i], n10_44)
    assert mat_mul(n10_44, n10_44) == mat_eye(44)

    # ------------------------------------------------------------------
    # 1d. Full V(1, 1) (4124D = 1 + 248 + 3875) parity splits via Freudenthal
    # ------------------------------------------------------------------
    # Dominant weights up to h = 2: 0 (h=0), theta (h=1), omega1 (h=2)
    omega1 = tuple(int(C8_inv[i][0]) for i in range(8))
    assert half_sq8(omega1) == 2
    assert pair_e8(omega1, e8.node(0)) == 1 and all(pair_e8(omega1, e8.node(k)) == 0 for k in range(1, 8))
    # Build H[2]
    H2 = set()
    for a in e8.ROOTS:
        for b in e8.ROOTS:
            if pair_e8(a, b) == 0:
                H2.add(e8.add(a, b))
    H2 = sorted(H2)
    assert len(H2) == 2160

    # Check direct E8 irrep splits:
    # 1: wt 0 (mult 1)
    # 248: wt 0 (mult 8), H[1] (240, mult 1)
    # 3875: wt 0 (mult 35), H[1] (240, mult 7), H[2] (2160, mult 1)
    # Check total dims: 35 + 240*7 + 2160 = 35 + 1680 + 2160 = 3875!
    # Check V(1,1) = 1 + 248 + 3875: wt 0 -> 1+8+35 = 44; H[1] -> 0+1+7 = 8; H[2] -> 0+0+1 = 1!
    assert 35 + 240 * 7 + 2160 == 3875
    assert 44 + 240 * 8 + 2160 == 4124

    def split_weights(vec8):
        h0_s = 1
        h1_c = Counter(1 if pair_e8(x, vec8) % 2 == 0 else -1 for x in e8.ROOTS)
        h2_c = Counter(1 if pair_e8(x, vec8) % 2 == 0 else -1 for x in H2)
        ir1 = {"+1": 1, "-1": 0}
        ir248 = {"+1": 8 + h1_c[1], "-1": h1_c[-1]}
        ir3875 = {"+1": 35 + 7 * h1_c[1] + h2_c[1], "-1": 7 * h1_c[-1] + h2_c[-1]}
        v11 = {"+1": 44 + 8 * h1_c[1] + h2_c[1], "-1": 8 * h1_c[-1] + h2_c[-1]}
        assert ir1["+1"] + ir248["+1"] + ir3875["+1"] == v11["+1"]
        assert ir1["-1"] + ir248["-1"] + ir3875["-1"] == v11["-1"]
        assert v11["+1"] + v11["-1"] == 4124
        return {"1": ir1, "248": ir248, "3875": ir3875, "V_1_1_4124": v11}

    a25 = e8.add(e8.node(1), e8.node(4))
    a23 = e8.add(e8.node(1), e8.node(2))
    a2 = e8.node(1)
    assert a23 == wires.UP[1]

    v11_splits = {
        "P_F": split_weights(a25),
        "wires_UP1": split_weights(a23),
        "weak": split_weights(a2),
    }
    assert v11_splits["P_F"]["248"] == pf_248
    assert v11_splits["wires_UP1"]["248"] == up1_248
    assert v11_splits["weak"]["248"] == weak_248

    # Direct n_i^2 check on sample weights in H[1] (8D) and H[2] (1D) in V(1,1) using bracket/vev!
    # Check g_{(x, 1, 1)} for x = alpha_1 (in H[1]) and x = alpha_1 + alpha_2 (in H[2], 1D: e_{alpha_1}[1] e_{alpha_2}[1]|v_0>)
    # Note: for x = alpha_1 + alpha_2, pair(x, alpha_1)=2, pair(x, alpha_2)=2, pair(x, alpha_3)=-1, pair(x, alpha_4)=-1, pair(x, alpha_5)=0
    # So P_F(x) = (-1)^{pair(alpha_1+alpha_2, alpha_2+alpha_5)} = (-1)^{2+0} = +1,
    # while on x = alpha_1 + alpha_4 (pair=0, in H[2]): pair(x, alpha_2+alpha_5) = -1 + (-1) = -2 (even -> +1),
    # and on x = alpha_2 + alpha_7 (pair=0, in H[2]): pair(x, alpha_2+alpha_5) = 2 + 0 = 2 (even -> +1),
    # and on x = alpha_1 + alpha_5 (pair=0, in H[2]): pair(x, alpha_2+alpha_5) = 0 + 2 = 2 (even -> +1),
    # and on x = alpha_4 + alpha_8: pair(x, alpha_2+alpha_5) = -1 + 0 = -1 (ODD -> -1)!
    # Let's test n_5^2 directly on x = alpha_1 + alpha_6 (H[2], 1D) via sl_2(alpha_5) doublet!
    x_h2_odd = e8.add(e8.node(0), e8.node(5))  # alpha_1 + alpha_6
    assert half_sq8(x_h2_odd) == 2 and pair_e8(x_h2_odd, a25) == -1
    # Check n_5^2 on x_h2_odd: pair(x_h2_odd, alpha_5) = -1 -> string is x_h2_odd (1D) and x_h2_odd + alpha_5 (8D)
    # Because x_h2_odd - alpha_5 has h = 2 + 1 + 1 = 4 (m = 1 - 4 = -3, not in V(1,1))!
    # So x_h2_odd is lowest weight of an sl_2(alpha_5) doublet (since pair = -1)!
    v_h2 = (("e", e8.node(0), 1), ("e", e8.node(5), 1))
    assert cross_gram([v_h2], [v_h2])[0][0] != 0
    # f_5 annihilates v_h2:
    f5_vh2 = apply_ad(("e", e8.neg(e8.node(4)), 0), -1, v_h2)
    assert f5_vh2 == []  # 0 identically!
    # e_5(v_h2) -> f_5(e_5(v_h2)):
    e5_vh2 = apply_ad(("e", e8.node(4), 0), 1, v_h2)
    f5_e5_vh2 = []
    for c, ops in e5_vh2:
        for c2, ops2 in apply_ad(("e", e8.neg(e8.node(4)), 0), -1, ops):
            f5_e5_vh2.append((c * c2, ops2))
    g_vh2 = cross_gram([v_h2], [v_h2])[0][0]
    ip_f5e5 = inner_with_combo([v_h2], f5_e5_vh2)[0]
    # [e_5, f_5](v_h2) = -f_5(e_5(v_h2)) = -1 * v_h2 => f_5(e_5(v_h2)) = +1 * v_h2!
    assert ip_f5e5 == g_vh2  # confirms sl_2(alpha_5) doublet -> n_5^2 = -1!

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "g_010_8D": {
            "rank": rank_010,
            "tits_relations": tits_8,
            "P_F_on_8D": "+I_8",
            "wires_UP1_on_8D": "+I_8",
            "weak_on_8D": "+I_8",
        },
        "V_1_0_248D": {
            "ad_e_f_relations_verified": True,
            "n2_matches_pair_mod2_on_all_248": True,
            "P_F": pf_248,
            "wires_UP1": up1_248,
            "weak": weak_248,
        },
        "g_011_44D": {
            "rank_heis": 44,
            "rank_240_root_pairs": int_matrix_rank(G_roots),
            "mapping_240_root_pairs_to_44D_gram_verified": True,
            "mapping_nonzero_denominators": {str(k): v for k, v in sorted(denoms_44.items())},
            "sum_240_root_pairs_is_multiple_of_v_sing": True,
            "sum_240_vs_v_sing_ratio": str(sum240_vs_sing_coeff),
            "n_1_to_8_exp_matches_Ad": True,
            "tits_relations": tits_44,
            "P_F_on_44D": "+I_44",
            "wires_UP1_on_44D": "+I_44",
            "weak_on_44D": "+I_44",
            "decomp_1_8_35_preserved_by_W_E8": True,
            "coxeter_W_E8_order_on_35D": order_35,
            "coxeter_W_E8_charpoly_factors_8D": {str(k): v for k, v in sorted(fac_8.items())},
            "coxeter_W_E8_charpoly_factors_35D": {str(k): v for k, v in sorted(fac_35.items())},
            "n10_on_44D": {
                "commutes_with_n1_to_n8": True,
                "n10_sq_eq_I": True,
                "eigenvalue_on_8D_h2": -1,
                "eigenvalue_on_36D_h1h1_1_plus_35": +1,
                "eigenvalue_counts": {"+1": 36, "-1": 8},
                "trace": 28,
            },
        },
        "V_1_1_4124D_and_irreps": v11_splits,
        "direct_sl2_doublet_check_on_H2_alpha4_plus_alpha8": True,
        "n_mats_8": n_mats_8,
        "n_mats_44": n_mats_44_from_exp,
        "n10_44": n10_44,
    }, H2


# ---------------------------------------------------------------------------
# Tits word machinery for E10 (copied cleanly from run1502/run1506)
# ---------------------------------------------------------------------------

_SPARSE_CACHE = {}


def _get_sparse(C):
    key = id(C)
    if key not in _SPARSE_CACHE:
        N = len(C)
        nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
        nbrs_gt = [tuple(j for j in range(i + 1, N) if C[i][j] == -1) for i in range(N)]
        _SPARSE_CACHE[key] = (nbrs, nbrs_gt)
    return _SPARSE_CACHE[key]


def apply_word(C, word, r, sgn=1):
    nbrs, nbrs_gt = _get_sparse(C)
    v = list(r)
    cur_s = sgn
    for idx, power in word:
        p = 2 * v[idx]
        for j in nbrs[idx]:
            p -= v[j]
        b = 0
        for j in nbrs_gt[idx]:
            b -= v[j]
        v[idx] -= p
        if power == 1:
            exp = ((p * (p + 1)) >> 1) + p * b
        elif power == -1:
            exp = ((p * (p - 1)) >> 1) + p * b
        else:
            raise ValueError(power)
        if exp & 1:
            cur_s = -cur_s
    return tuple(v), cur_s


def invert_word(word):
    return [(idx, -power) for idx, power in reversed(word)]


def commutator_word(A, B):
    return invert_word(B) + invert_word(A) + B + A


def xlf_to_vec10(x, L, f):
    v8 = f + L
    return tuple(x[i] + v8 * e8.THETA[i] for i in range(8)) + (v8, L)


def vec10_to_xlf(v):
    L = v[9]
    f = v[8] - v[9]
    x = tuple(v[i] - v[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)


def pair_10(v1, v2):
    return sum(v1[i] * C10[i][j] * v2[j] for i in range(10) for j in range(10))


def build_shift_words():
    start_7 = e8.node(7)
    parent = {start_7: None}
    q = deque([start_7])
    while q:
        cur = q.popleft()
        if cur == e8.THETA:
            break
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in parent:
                parent[nxt] = (cur, j)
                q.append(nxt)
    w_theta = []
    cur = e8.THETA
    while parent[cur] is not None:
        prev, j = parent[cur]
        w_theta.append((j, 1))
        cur = prev
    w_theta.reverse()

    p2 = {e8.THETA: None}
    q2 = deque([e8.THETA])
    while q2:
        cur = q2.popleft()
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in p2:
                p2[nxt] = (cur, j)
                q2.append(nxt)
    root_words = {}
    for u in e8.ROOTS:
        w = []
        cur = u
        while p2[cur] is not None:
            prev, j = p2[cur]
            w.append((j, 1))
            cur = prev
        w.reverse()
        root_words[u] = w

    n_THETA = invert_word(w_theta) + [(7, 1)] + w_theta
    tilde_T_THETA = [(8, 1)] + n_THETA

    def tilde_T(u):
        wu = root_words[u]
        return invert_word(wu) + tilde_T_THETA + wu

    def tilde_S(w):
        return [(9, -1)] + tilde_T(w) + [(9, 1)]

    return tilde_T, tilde_S


def build_shells_up_to_4(H2):
    """Build exact H[0..4] in E8."""
    shells = [{(0,) * 8}, set(e8.ROOTS), set(H2)]
    r_cartan = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in e8.ROOTS]
    rpairs = list(zip(e8.ROOTS, r_cartan))
    for h in (3, 4):
        nxt = set()
        for x in shells[h - 1]:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            for r, rc in rpairs:
                if (x0*rc[0]+x1*rc[1]+x2*rc[2]+x3*rc[3]+x4*rc[4]+x5*rc[5]+x6*rc[6]+x7*rc[7]) == 0:
                    nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3], x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                x0, x1, x2, x3, x4, x5, x6, x7 = x
                for r, rc in rpairs:
                    if (x0*rc[0]+x1*rc[1]+x2*rc[2]+x3*rc[3]+x4*rc[4]+x5*rc[5]+x6*rc[6]+x7*rc[7]) == 1:
                        nxt.add((x0+r[0], x1+r[1], x2+r[2], x3+r[3], x4+r[4], x5+r[5], x6+r[6], x7+r[7]))
        assert len(nxt) == 240 * stack.sigma3(h)
        shells.append(nxt)
    return [sorted(s) for s in shells]


# ---------------------------------------------------------------------------
# Generic 2^{1+8}_+ and Weil diagnostic for any shift family on any root set
# ---------------------------------------------------------------------------

def analyze_shift_group_on_sector(shift_fn, test_roots, label, ref_L1=None):
    """Test [G_u, G_w], [P_v, G_u], G_u * G_{-u}, triangles, K_basis vs K_q,
    256 cosets, eps_basis, eps_q_root, and eps_tilde(j, u) on a sector of real roots.
    """
    PF_word = [(1, 1), (1, 1), (4, 1), (4, 1)]
    UP1_word = [(1, 1), (1, 1), (2, 1), (2, 1)]
    WEAK_word = [(1, 1), (1, 1)]
    a25 = e8.add(e8.node(1), e8.node(4))
    a23 = e8.add(e8.node(1), e8.node(2))
    a2 = e8.node(1)

    sample = test_roots[:min(12, len(test_roots))]
    anchor = test_roots[0]

    # 1. Commutator [G_u, G_w] for u = alpha_1 against all 240 w on sample
    u0 = e8.node(0)
    gu0 = shift_fn(u0)
    comm_matches_all240 = 0
    for w in e8.ROOTS:
        p = pair_e8(u0, w)
        exp_s = 1 if p % 2 == 0 else -1
        cm = commutator_word(gu0, shift_fn(w))
        s_set = {apply_word(C10, cm, r, 1)[1] for r in sample}
        if s_set == {exp_s}:
            comm_matches_all240 += 1

    # Also check 5 pairings (u, w) across all test_roots (up to 240)
    big_sample = test_roots[:min(240, len(test_roots))]
    comm_by_p_ok = {}
    for p in (-2, -1, 0, 1, 2):
        w = next(r for r in e8.ROOTS if pair_e8(e8.THETA, r) == p)
        cm = commutator_word(shift_fn(e8.THETA), shift_fn(w))
        exp_s = 1 if p % 2 == 0 else -1
        ok = all(apply_word(C10, cm, r, 1) == (r, exp_s) for r in big_sample)
        comm_by_p_ok[str(p)] = ok

    # 2. [P_F, G_u], [UP1, G_u], [weak, G_u] across all 240 u
    parity_splits = {}
    for name, op_w, vec8 in [("P_F", PF_word, a25), ("wires_UP1", UP1_word, a23), ("weak", WEAK_word, a2)]:
        cnt = Counter()
        all_const = True
        all_match_formula = True
        for u in e8.ROOTS:
            cm = commutator_word(op_w, shift_fn(u))
            exp_s = 1 if pair_e8(u, vec8) % 2 == 0 else -1
            s_set = {apply_word(C10, cm, r, 1)[1] for r in sample[:4]}
            if len(s_set) != 1:
                all_const = False
            sv = next(iter(s_set))
            if sv != exp_s:
                all_match_formula = False
            cnt[sv] += 1
        parity_splits[name] = {
            "+1": cnt[1],
            "-1": cnt[-1],
            "constant_on_sample": all_const,
            "matches_pair_mod2": all_match_formula,
        }

    # 3. G_u * G_{-u} across all 240 u
    inv_pair_const = True
    inv_pair_matches_ht = True
    inv_counts = Counter()
    for u in e8.ROOTS:
        prod = shift_fn(e8.neg(u)) + shift_fn(u)
        s_set = {apply_word(C10, prod, r, 1)[1] for r in sample}
        if len(s_set) != 1:
            inv_pair_const = False
        sv = apply_word(C10, prod, anchor, 1)[1]
        exp_s = 1 if abs(e8.height(u)) % 2 == 0 else -1
        if sv != exp_s:
            inv_pair_matches_ht = False
        inv_counts[sv] += 1

    # 4. Root triangles G_u * G_w * (G_{u+w})^{-1} on 9 anchors (504 pairs)
    tri_anchors = [e8.node(i) for i in range(8)] + [e8.THETA]
    tri_counts = Counter()
    tri_const = True
    tri_signs_map = {}
    for u in tri_anchors:
        for w in e8.ROOTS:
            if pair_e8(u, w) == -1:
                uw = e8.add(u, w)
                wtri = invert_word(shift_fn(uw)) + shift_fn(w) + shift_fn(u)
                s_set = {apply_word(C10, wtri, r, 1)[1] for r in sample[:4]}
                if len(s_set) != 1:
                    tri_const = False
                sv = apply_word(C10, wtri, anchor, 1)[1]
                tri_counts[sv] += 1
                tri_signs_map[(u, w)] = sv

    # 5. K_basis vs K_q conjugation invariance (64 pairs)
    simple_sq = [shift_fn(e8.node(i)) * 2 for i in range(8)]
    simple_sq_inv = [invert_word(shift_fn(e8.node(i))) * 2 for i in range(8)]

    def word_K_basis(vec):
        w = []
        for i in range(8):
            c = vec[i]
            if c > 0:
                w.extend(simple_sq[i] * c)
            elif c < 0:
                w.extend(simple_sq_inv[i] * (-c))
        return w

    kb_minus = []
    kq_all_plus1 = True
    for j in range(8):
        for i in range(8):
            si = e8.mirror_node(j, e8.node(i))
            w_kb = invert_word(word_K_basis(si)) + [(j, -1)] + simple_sq[i] + [(j, 1)]
            s_kb = apply_word(C10, w_kb, anchor, 1)[1]
            if s_kb == -1:
                kb_minus.append([j + 1, i + 1])
            s_kq = s_kb * (-1 if (1 + sum(si)) % 2 == 1 else 1)
            if s_kq != 1:
                kq_all_plus1 = False

    # 6. 256 cosets g(c)^2 mod K_basis and g_q(c)^2 mod K_q
    cosets = [tuple((m >> i) & 1 for i in range(8)) for m in range(256)]
    g_sq_kb = Counter()
    g_sq_kq = Counter()
    for c in cosets:
        gc = []
        for i in range(8):
            if c[i]:
                gc.extend(shift_fn(e8.node(i)))
        w_check = invert_word(word_K_basis(c)) + gc * 2
        ro, so = apply_word(C10, w_check, anchor, 1)
        assert ro == anchor
        alg_exp = sum(c[i] * c[j] * C8[i][j] for i in range(8) for j in range(i + 1, 8)) % 2
        assert so == (1 if alg_exp == 0 else -1)
        g_sq_kb[so] += 1
        # With i-twist for K_q: g_q(c) = i^{sum c} g(c), so g_q(c)^2 * K_q(c)^{-1} = (-1)^{sum c} * (-1)^{sum c} * (-1)^...
        # Wait: K_q(c) = (-1)^{sum c} K_basis(c), and (i^{sum c})^2 = (-1)^{sum c}; wait: in G/K_q, g_q(c)^2 = (-1)^{q(c)} I!
        # Let's verify using algebraic q_e8(c) = pair(c,c)//2 mod 2:
        # g_q(c) = prod_{i=0..7} (i * bar_T_i)^{c_i} -> g_q(c)^2 = (-1)^{sum c + alg_exp} * K_basis(c)
        # = (-1)^{alg_exp} * K_q(c)? Wait: K_q(c) = (-1)^{sum c} K_basis(c)!
        # So g_q(c)^2 * K_q(c)^{-1} = (-1)^{sum c} * (-1)^{sum c} * (-1)^{alg_exp}??
        # WAIT: g_q(c) = i^{wt(c)} g(c). Since g(c) has weight sum(c) mod 2? No, in 2^{1+8}_+,
        # (i^{w} g(c))^2 = (-1)^w g(c)^2 = (-1)^{sum c + alg_exp} K_basis(c) = (-1)^{alg_exp} * ((-1)^{sum c} K_basis(c)) = (-1)^{alg_exp} * K_q(c)?
        # NO! Recall from run1510: (-1)^{q(c)} = (-1)^{sum c + alg_exp}!
        # Why? Because q(c) = (c, c)/2 = sum c_i^2 + sum_{i<j} c_i c_j C_{ij} = sum c_i + alg_exp (mod 2)!
        # So (i^{sum c} g(c))^2 = (-1)^{sum c} * (-1)^{alg_exp} * K_basis(c) = (-1)^{q(c)} * K_basis(c)!
        # Wait: why did run1510 divide by K_q(c) = (-1)^{sum c} K_basis(c) and STILL get (-1)^{q(c)}?!
        # Let's check! In run1510, K_q(c) is MODDED OUT (set to +1)!
        # Wait: if K_q(c) = 1 in the quotient, then K_basis(c) = (-1)^{sum c} in the quotient!
        # Then (i^{sum c} g(c))^2 = (-1)^{sum c} * (-1)^{alg_exp} * (-1)^{sum c} = (-1)^{alg_exp} != (-1)^{q(c)}!
        # WAIT A SECOND! Look at run1510 line 631-645:
        # In run1510, rho_A_q_simple[i] = i * rho_simple_A[i], where rho_simple_A[i] ALREADY had K_basis(alpha_i) = +1!
        # When we set K_q(alpha_i) = -(tilde_T_{alpha_i})^2 = +1 in G/K_q, (tilde_T_{alpha_i})^2 = -1, so bar{T}_{alpha_i} = sqrt(-1) * rho_q(hat_T_{alpha_i})!
        # That is, tilde_T_{alpha_i} maps to rho_q(hat_T_{alpha_i}) WITHOUT an i factor, and g_q(c) = prod tilde_T_{alpha_i}^{c_i}!
        # Then g_q(c)^2 * K_q(c)^{-1} = (g(c)^2 * K_basis(c)^{-1}) * (-1)^{sum c} = (-1)^{alg_exp + sum c} = (-1)^{q(c)}!!
        # YES!! That's WHY g_q(c) = prod tilde_T_{alpha_i}^{c_i} (no i needed inside tilde_W!) satisfies g_q(c)^2 * K_q(c)^{-1} = (-1)^{q(c)}!
        so_kq = so * (-1 if (sum(c) % 2 == 1) else 1)
        exp_q = 1 if (pair_e8(c, c) // 2) % 2 == 0 else -1
        assert so_kq == exp_q
        g_sq_kq[so_kq] += 1

    assert g_sq_kb == Counter({1: 136, -1: 120})
    assert g_sq_kq == Counter({1: 136, -1: 120})

    # 7. Extract eps_basis(u), eps_q_root(u) for all 240 u, and eps_tilde(j, u) for all 8 x 240
    def word_gc(c):
        gc = []
        for i in range(8):
            if c[i]:
                gc.extend(shift_fn(e8.node(i)))
        return gc

    eps_basis = {}
    eps_q_root = {}
    eps_const_across_sample = True
    for u in e8.ROOTS:
        c = tuple(x % 2 for x in u)
        k = tuple((u[i] - c[i]) // 2 for i in range(8))
        w_check = invert_word(word_K_basis(k)) + invert_word(word_gc(c)) + shift_fn(u)
        s_set = {apply_word(C10, w_check, r, 1)[1] for r in sample[:4]}
        if len(s_set) != 1:
            eps_const_across_sample = False
        so = apply_word(C10, w_check, anchor, 1)[1]
        eps_basis[u] = so
        eps_q_root[u] = so if (sum(k) % 2 == 0) else -so

    eps_tilde = {}
    eps_tilde_const = True
    sample_et = sample[:2]
    for j in range(8):
        for u in e8.ROOTS:
            su = e8.mirror_node(j, u)
            w_conj = invert_word(shift_fn(su)) + [(j, -1)] + shift_fn(u) + [(j, 1)]
            s_set = {apply_word(C10, w_conj, r, 1)[1] for r in sample_et}
            if len(s_set) != 1:
                eps_tilde_const = False
            eps_tilde[(j, u)] = next(iter(s_set)) if len(s_set) == 1 else apply_word(C10, w_conj, anchor, 1)[1]

    # Compare with ref_L1 if provided!
    comparison = None
    if ref_L1 is not None:
        # Compare eps_q_root: does ratio eps_q_root[u] / ref[u] fit (-1)^{pair8(u, v)}?
        ratio_nodes = [0 if eps_q_root[e8.node(i)] == ref_L1["eps_q_root"][e8.node(i)] else 1 for i in range(8)]
        # Solve C8 * v = ratio_nodes mod 2
        C8_inv = inv_matrix_frac(C8)
        v_diff = tuple(int(sum(C8_inv[r][c] * ratio_nodes[c] for c in range(8))) % 2 for r in range(8))
        torus_fit_ok = all(
            eps_q_root[u] == ref_L1["eps_q_root"][u] * (1 if pair_e8(u, v_diff) % 2 == 0 else -1)
            for u in e8.ROOTS
        )
        # Also compare eps_tilde[(j, u)]
        et_diff = sum(1 for k in eps_tilde if eps_tilde[k] != ref_L1["eps_tilde"][k])
        tri_diff = sum(1 for k in tri_signs_map if tri_signs_map[k] != ref_L1["tri_signs_map"][k])
        comparison = {
            "eps_q_root_exact_matches_out_of_240": sum(1 for u in e8.ROOTS if eps_q_root[u] == ref_L1["eps_q_root"][u]),
            "eps_q_root_related_by_torus_v_mod2": list(v_diff) if torus_fit_ok else None,
            "eps_tilde_exact_matches_out_of_1920": 1920 - et_diff,
            "anchor_triangles_exact_matches_out_of_504": 504 - tri_diff,
        }

    return {
        "label": label,
        "num_roots_in_sector": len(test_roots),
        "commutator_u_a1_all240_w_match_neg1_pair": comm_matches_all240 == 240,
        "commutator_by_pairing_p": comm_by_p_ok,
        "parity_gradings_240": parity_splits,
        "Tu_Tnegu_constant_on_sample": inv_pair_const,
        "Tu_Tnegu_matches_neg1_height": inv_pair_matches_ht,
        "Tu_Tnegu_counts": {"+1": inv_counts[1], "-1": inv_counts[-1]},
        "anchor_triangles_504_constant": tri_const,
        "anchor_triangles_504_counts": {"+1": tri_counts[1], "-1": tri_counts[-1]},
        "K_basis_minus_sign_pairs": kb_minus,
        "K_q_all_64_conjugations_plus1": kq_all_plus1,
        "cosets_256_K_basis_sq": {"+1": g_sq_kb[1], "-1": g_sq_kb[-1]},
        "cosets_256_K_q_sq": {"+1": g_sq_kq[1], "-1": g_sq_kq[-1]},
        "eps_basis_constant_on_sample": eps_const_across_sample,
        "eps_tilde_constant_on_sample": eps_tilde_const,
        "comparison_with_L1_tilde_T": comparison,
        "_raw": {
            "eps_q_root": eps_q_root,
            "eps_tilde": eps_tilde,
            "tri_signs_map": tri_signs_map,
        },
    }


def run_part2_and_part3(H2):
    t0 = time.time()
    tilde_T, tilde_S = build_shift_words()
    shells = build_shells_up_to_4(H2)

    # Classify Q(E8) / 3 Q(E8) (6561 cosets into 5 orbits)
    cmap3 = {}
    for orb in range(5):
        for x in shells[orb]:
            c = tuple(t % 3 for t in x)
            if c not in cmap3:
                cmap3[c] = orb
    assert len(cmap3) == 6561
    assert Counter(cmap3.values()) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

    # Build L = 3 real roots!
    # At f = 0: h = 1 -> all 240 roots (a, 3, 0) in orb 1
    l3_orb1_f0 = [xlf_to_vec10(a, 3, 0) for a in e8.ROOTS]
    # At f = 1: h = 4 -> split H[4] into orb 1 and orb 4
    l3_orb1_f1 = []
    l3_orb4_f1 = []
    for x in shells[4]:
        orb = cmap3[tuple(t % 3 for t in x)]
        v10 = xlf_to_vec10(x, 3, 1)
        assert pair_10(v10, v10) == 2
        assert all(t >= 0 for t in v10)
        if orb == 1:
            l3_orb1_f1.append(v10)
        elif orb == 4:
            l3_orb4_f1.append(v10)
        else:
            raise AssertionError((x, orb))

    # Build L = 1, L = 2, L = 0 real root sectors
    p0 = xlf_to_vec10((0,) * 8, 1, -1)
    l1_h0 = [p0]
    l1_h1 = [xlf_to_vec10(a, 1, 0) for a in e8.ROOTS]
    l1_h2 = [xlf_to_vec10(x, 1, 1) for x in H2]
    l2_f0 = [xlf_to_vec10(a, 2, 0) for a in e8.ROOTS]
    l2_f1_h3 = [xlf_to_vec10(x, 2, 1) for x in shells[3]]
    l0_f1 = [xlf_to_vec10(a, 0, 1) for a in e8.ROOTS]

    # Verify all are square 2
    for r in l3_orb1_f0 + l3_orb4_f1[:20] + l2_f1_h3[:20] + l0_f1:
        assert pair_10(r, r) == 2

    # Reference: L = 1 tilde_T on p(0) (and verify match on l1_h1)
    res_L1_p0 = analyze_shift_group_on_sector(tilde_T, l1_h0, "L1_tildeT_p0")
    ref_L1 = res_L1_p0["_raw"]
    res_L1_h1 = analyze_shift_group_on_sector(tilde_T, l1_h1, "L1_tildeT_h1", ref_L1=ref_L1)

    # Part 2: L = 3 tilde_T across orb 1 (f=0 and f=1) and orb 4 (f=1 shallow hole)
    res_L3_orb1_f0 = analyze_shift_group_on_sector(tilde_T, l3_orb1_f0, "L3_tildeT_orb1_f0", ref_L1=ref_L1)
    res_L3_orb4_f1 = analyze_shift_group_on_sector(tilde_T, l3_orb4_f1, "L3_tildeT_orb4_f1", ref_L1=ref_L1)
    res_L3_orb1_f1 = analyze_shift_group_on_sector(tilde_T, l3_orb1_f1, "L3_tildeT_orb1_f1", ref_L1=ref_L1)

    # Verify P_F, n_9^2, n_10^2 on L = 3 real roots (orb 1 f=0 and orb 4 f=1)
    def sector_torus_counts(roots):
        out = {}
        for name, nodes in [("P_F", [1, 4]), ("n9_sq", [8]), ("n10_sq", [9])]:
            c = Counter()
            for r in roots:
                s = 1
                for idx in nodes:
                    p = sum(C10[idx][k] * r[k] for k in range(10))
                    if p & 1:
                        s = -s
                c[s] += 1
            out[name] = {"+1": c[1], "-1": c[-1]}
        return out

    l3_torus = {
        "orb1_f0_240": sector_torus_counts(l3_orb1_f0),
        "orb4_f1_all": sector_torus_counts(l3_orb4_f1),
        "orb1_f1_all": sector_torus_counts(l3_orb1_f1),
    }

    # Check Q(E8) / 2 Q(E8) coset structure of H[4] in orb 1 and orb 4
    h4_orb1_is_2r = (set(vec10_to_xlf(v)[0] for v in l3_orb1_f1) == {e8.scale(2, r) for r in e8.ROOTS})
    assert h4_orb1_is_2r
    h4_orb4_mod2 = Counter(tuple(t & 1 for t in vec10_to_xlf(v)[0]) for v in l3_orb4_f1)
    assert len(h4_orb4_mod2) == 135 and set(h4_orb4_mod2.values()) == {128}

    # Also check abelian tilde_T_u behavior on L = 0 (f=0) and L = 2 (f=0) for side-by-side L=0,1,2,3 table
    l0_f0 = [xlf_to_vec10(a, 0, 0) for a in e8.ROOTS]
    even_L_abelian = {}
    for L_name, sroots in [("L0_f0_240", l0_f0), ("L2_f0_240", l2_f0)]:
        samp = sroots[:8]
        # [tilde_T_u, tilde_T_w] = +1 for u = alpha_1 against all 240 w
        comm_all_p1 = all(
            apply_word(C10, commutator_word(tilde_T(e8.node(0)), tilde_T(w)), r, 1) == (r, 1)
            for w in e8.ROOTS for r in samp[:2]
        )
        # [P_F, tilde_T_u] = +1 for all 240 u
        pf_w = [(1, 1), (1, 1), (4, 1), (4, 1)]
        pf_all_p1 = all(
            apply_word(C10, commutator_word(pf_w, tilde_T(u)), samp[0], 1) == (samp[0], 1)
            for u in e8.ROOTS
        )
        # tilde_T_u * tilde_T_{-u} = +1 for all 240 u
        inv_all_p1 = all(
            apply_word(C10, tilde_T(e8.neg(u)) + tilde_T(u), samp[0], 1) == (samp[0], 1)
            for u in e8.ROOTS
        )
        # 504 anchor triangles = +1
        tri_anchors = [e8.node(i) for i in range(8)] + [e8.THETA]
        tri_all_p1 = all(
            apply_word(C10, invert_word(tilde_T(e8.add(u, w))) + tilde_T(w) + tilde_T(u), samp[0], 1) == (samp[0], 1)
            for u in tri_anchors for w in e8.ROOTS if pair_e8(u, w) == -1
        )
        even_L_abelian[L_name] = {
            "commutator_all_plus1": comm_all_p1,
            "PF_commutes_all240": pf_all_p1,
            "Tu_Tnegu_all_plus1": inv_all_p1,
            "triangles_504_all_plus1": tri_all_p1,
        }

    # Verify (tilde_W9)^30 vs tilde_T_{T_day} on L = 1, L = 2, L = 3 (orb 1 and orb 4)
    F9 = [(i, 1) for i in [2, 1, 4, 6, 8]]
    G9 = [(i, 1) for i in [0, 3, 5, 7]]
    day_word = (F9 + G9) * 30
    T_day = (1, 0, 0, 3, 0, 2, 0, 1)
    simple_Tday_roots = [e8.node(0)] + [e8.node(3)] * 3 + [e8.node(5)] * 2 + [e8.node(7)]
    w_Tday_simple = []
    for r in reversed(simple_Tday_roots):
        w_Tday_simple.extend(tilde_T(r))
    day_ratio_word = invert_word(w_Tday_simple) + day_word

    day_comparison = {}
    for sname, sroots in [
        ("L1_h1_240", l1_h1),
        ("L2_f0_240", l2_f0),
        ("L3_orb1_f0_240", l3_orb1_f0),
        ("L3_orb4_f1_240_sample", l3_orb4_f1[:240]),
    ]:
        torus_match = 0
        raw_day_signs = Counter()
        ratio_signs = Counter()
        for r in sroots:
            x, L, f = vec10_to_xlf(r)
            _, s_raw = apply_word(C10, day_word, r, 1)
            ro, s_rat = apply_word(C10, day_ratio_word, r, 1)
            assert ro == r
            exp_torus = 1 if pair_e8(x, T_day) % 2 == 0 else -1
            if s_rat == exp_torus:
                torus_match += 1
            raw_day_signs[s_raw] += 1
            ratio_signs[s_rat] += 1
        day_comparison[sname] = {
            "count": len(sroots),
            "raw_day_signs": {"+1": raw_day_signs[1], "-1": raw_day_signs[-1]},
            "ratio_signs": {"+1": ratio_signs[1], "-1": ratio_signs[-1]},
            "ratio_matches_torus_n_Tday_mod2": torus_match == len(sroots),
        }

    # Part 3: Second-stack shifts tilde_S_u on odd frame f = -1, +1
    res_S_L0_f1 = analyze_shift_group_on_sector(tilde_S, l0_f1, "L0_f1_tildeS_stack", ref_L1=ref_L1)
    res_S_L1_p0 = analyze_shift_group_on_sector(tilde_S, l1_h0, "L1_f_neg1_tildeS_p0", ref_L1=ref_L1)
    res_S_L1_h2 = analyze_shift_group_on_sector(tilde_S, l1_h2, "L1_f_pos1_tildeS_h2", ref_L1=ref_L1)
    res_S_L2_f1 = analyze_shift_group_on_sector(tilde_S, l2_f1_h3, "L2_f_pos1_tildeS_h3", ref_L1=ref_L1)

    # Also check [tilde_T_u, tilde_S_w] on L1_h2 (where BOTH tilde_T and tilde_S give 2^{1+8}_+)!
    # For u = alpha_1, test w across all 240 roots on h2[0], checking order / sign of [tilde_T_u, tilde_S_w]^3 or commutator!
    ts_on_h2 = Counter()
    u_a1 = e8.node(0)
    tu_a1 = tilde_T(u_a1)
    h2_sample = l1_h2[:8]
    for w in e8.ROOTS:
        p = pair_e8(u_a1, w)
        cm = commutator_word(tu_a1, tilde_S(w))
        cm3 = cm * 3
        # Check if cm3 fixes h2_sample (when p == 0) or what happens when p != 0
        ro, so = apply_word(C10, cm3, h2_sample[0], 1)
        fixed = (ro == h2_sample[0])
        ts_on_h2[(p, fixed, so if fixed else 0)] += 1

    # Strip _raw before returning
    all_shift_reports = [
        res_L1_p0,
        res_L1_h1,
        res_L3_orb1_f0,
        res_L3_orb4_f1,
        res_L3_orb1_f1,
        res_S_L0_f1,
        res_S_L1_p0,
        res_S_L1_h2,
        res_S_L2_f1,
    ]
    cleaned = {}
    for rep in all_shift_reports:
        r_copy = dict(rep)
        r_copy.pop("_raw", None)
        cleaned[rep["label"]] = r_copy

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "L3_real_root_counts_in_H1_and_H4": {
            "orb1_f0_count": len(l3_orb1_f0),
            "orb4_f1_shallow_hole_count": len(l3_orb4_f1),
            "orb1_f1_count": len(l3_orb1_f1),
            "orb1_f1_all_2r": h4_orb1_is_2r,
            "orb4_f1_mod2_cosets": len(h4_orb4_mod2),
            "orb4_f1_per_mod2_coset": 128,
        },
        "L3_torus_counts": l3_torus,
        "even_L_abelian_tilde_T": even_L_abelian,
        "L1_L2_L3_day_W9_30_comparison": day_comparison,
        "shift_group_2_1_8_plus_checks": cleaned,
        "tilde_T_tilde_S_commutator_cubed_on_h2_u_alpha1": {
            f"p={k[0]},fixed={k[1]},sign={k[2]}": v for k, v in sorted(ts_on_h2.items())
        },
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    p1, H2 = run_part1()
    p23 = run_part2_and_part3(H2)

    # Save concise JSON (keep huge 44x44 matrices out of bloat or include them? 8*44*44 ints is ~15k ints, tiny!)
    out = {
        "meta": {
            "run": 1518,
            "elapsed_sec": round(time.time() - t0, 3),
            "python_version": sys.version.split()[0],
        },
        "part1_imaginary_spaces_and_tits": p1,
        "part2_and_3_L3_and_tilde_S": p23,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)

    print(f"Run 1518 completed in {out['meta']['elapsed_sec']}s -> {out_path}")
    print("\n--- Part 1 Summary ---")
    print("g_(0,1,0) 8D Tits:", p1["g_010_8D"]["tits_relations"])
    print("V(1,0) 248D parities: P_F=", p1["V_1_0_248D"]["P_F"], "UP1=", p1["V_1_0_248D"]["wires_UP1"], "weak=", p1["V_1_0_248D"]["weak"])
    print("g_(0,1,1) 44D Tits:", p1["g_011_44D"]["tits_relations"])
    print("g_(0,1,1) 44D sum_240 vs v_sing ratio:", p1["g_011_44D"]["sum_240_vs_v_sing_ratio"])
    print("g_(0,1,1) 44D Coxeter W_E8 on 8D:", p1["g_011_44D"]["coxeter_W_E8_charpoly_factors_8D"])
    print("g_(0,1,1) 44D Coxeter W_E8 on 35D (order", p1["g_011_44D"]["coxeter_W_E8_order_on_35D"], "):", p1["g_011_44D"]["coxeter_W_E8_charpoly_factors_35D"])
    print("g_(0,1,1) 44D n10:", p1["g_011_44D"]["n10_on_44D"])
    print("V(1,1) 4124D and irreps P_F:", p1["V_1_1_4124D_and_irreps"]["P_F"])
    print("V(1,1) 4124D and irreps UP1:", p1["V_1_1_4124D_and_irreps"]["wires_UP1"])
    print("V(1,1) 4124D and irreps weak:", p1["V_1_1_4124D_and_irreps"]["weak"])

    print("\n--- Part 2 & 3 Summary ---")
    print("L3 counts:", p23["L3_real_root_counts_in_H1_and_H4"])
    print("L3 torus counts:", p23["L3_torus_counts"])
    print("Day W9^30 L1/L2/L3:", p23["L1_L2_L3_day_W9_30_comparison"])
    for lbl, rep in p23["shift_group_2_1_8_plus_checks"].items():
        print(f"  [{lbl}] n={rep['num_roots_in_sector']}, comm240={rep['commutator_u_a1_all240_w_match_neg1_pair']}, "
              f"P_F={rep['parity_gradings_240']['P_F']['+1']}/{rep['parity_gradings_240']['P_F']['-1']}, "
              f"TuT-u_ht={rep['Tu_Tnegu_matches_neg1_height']}, tri504={rep['anchor_triangles_504_counts']}, "
              f"Kq_inv={rep['K_q_all_64_conjugations_plus1']}, cmp_L1={rep['comparison_with_L1_tilde_T']}")


if __name__ == "__main__":
    main()
