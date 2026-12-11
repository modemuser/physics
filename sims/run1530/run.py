"""Run 1530: Wave 9 exploration on the clean crystal ONLY.

Parts:
  1. Close Run 1522 open gap: exact W(D_7) decomposition of the 148D singlet subspace
     ker(f_{10}) of the second-kind 192D M^2 = 4 space g_{(omega_1, 2, 2)}, verified via
     full 55 x 55 W(D_7) character table, dim(148^{W(D_7)}), C_refl^{D7}, and charpoly(W_{D7}).
     Also cross-check 44D triplet subspace against the exact 55 x 55 W(D_7) character table.
  2. M^2 = 6 (m = 3) on the second-kind body M6_2 = (r, 2, 2) (r = THETA, 727D):
     - Exact Peterson recursion (L = 0..4) confirming the alpha_{10}-string (1, 192, 727, 192, 1).
     - Direct E10 L = 2 Shapovalov check that [e_{10}, [e_{10}, e_THETA[4]]] != 0 (norm 24, spin 2)
       and ad(f_{10}) ad(e_{10}) on g_{(THETA, 1, 3)} (192D) has eigenvalues 6^1 and 2^{191}
       (full rank 192 -> n_{10} = diag(+1 x 536, -1 x 191), Tr = +345).
     - Exact W(E_7) decomposition of g_{(THETA, 1, 3)} (192D) and the 191D triplet subspace.
  3. V(1, 3) = 213,126 (m = 3, L = 1, f = 3, 726D zero-weight space):
     - Classify H[4] (17,520) into 240 (2*r) + 17,280 (shallow holes), verify Weyl dims,
       exact Freudenthal recursion on all 6 orbits, and exact P_F, wires.UP[1], weak splits.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers and Fractions.
"""
import json
import math
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires

t_start = time.time()

C8 = e8.CARTAN
ROOTS = e8.ROOTS
POS_ROOTS = [r for r in ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120
R_CARTAN = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in ROOTS]
ROOT_PAIRS = list(zip(ROOTS, R_CARTAN))
POS_ROOT_PAIRS = [(r, rc) for r, rc in ROOT_PAIRS if sum(r) > 0]


def pair_e8(v, w):
    return sum(v[i] * C8[i][j] * w[j] for i in range(8) for j in range(8))


def dot_rc(v, rc):
    return (v[0]*rc[0] + v[1]*rc[1] + v[2]*rc[2] + v[3]*rc[3] +
            v[4]*rc[4] + v[5]*rc[5] + v[6]*rc[6] + v[7]*rc[7])


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


# ---------------------------------------------------------------------------
# Basic exact linear algebra (int / Fraction)
# ---------------------------------------------------------------------------

def mat_eye(n, frac=False):
    z, o = (F(0), F(1)) if frac else (0, 1)
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def mat_mul_int(A, B):
    r, k, c = len(A), len(B), len(B[0])
    BT = list(zip(*B))
    return [[sum(A[i][m] * BT[j][m] for m in range(k)) for j in range(c)] for i in range(r)]


def mat_mul_frac_fast(A, B):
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


def mat_vec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def mat_pow(A, p):
    n = len(A)
    is_f = bool(A and isinstance(A[0][0], F))
    res = mat_eye(n, frac=is_f)
    base = A
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul_frac_fast(res, base) if is_f else mat_mul_int(res, base)
        e >>= 1
        if e:
            base = mat_mul_frac_fast(base, base) if is_f else mat_mul_int(base, base)
    return res


def mat_trace_prod_frac(A, B):
    n = len(A)
    return sum(A[i][j] * B[j][i] for i in range(n) for j in range(n))


def inv_matrix_frac(M):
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


def nullspace_basis_frac(mat, return_free_cols=False):
    """Exact basis of {v : mat * v = 0} over Q."""
    nrows = len(mat)
    ncols = len(mat[0])
    A = [[F(x) for x in row] for row in mat]
    pivs = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][k] - fac * A[r][k] for k in range(ncols)]
        pivs.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivs}
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        v = [F(0)] * ncols
        v[fc] = F(1)
        for pr, pc in pivs:
            v[pc] = -A[pr][fc]
        basis.append(v)
    if return_free_cols:
        return basis, free_cols
    return basis


def rank_mod_p(mat_int, mod=1000000007):
    n = len(mat_int)
    m = len(mat_int[0])
    A = [[x % mod for x in row] for row in mat_int]
    rk = 0
    for c in range(m):
        p = next((r for r in range(rk, n) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        inv_pv = pow(A[rk][c], mod - 2, mod)
        prow = A[rk]
        for r in range(rk + 1, n):
            if A[r][c]:
                fac = (A[r][c] * inv_pv) % mod
                A[r] = [(A[r][j] - fac * prow[j]) % mod for j in range(m)]
        rk += 1
    return rk


def charpoly_int(M):
    n = len(M)
    B = mat_eye(n)
    coeffs = [1]
    for k in range(1, n + 1):
        MB = mat_mul_int(M, B)
        tr = sum(MB[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        if k < n:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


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


def companion_mat(phi_poly):
    deg_p = len(phi_poly) - 1
    C_p = [[0] * deg_p for _ in range(deg_p)]
    for r in range(1, deg_p):
        C_p[r][r - 1] = 1
    for c in range(deg_p):
        C_p[0][c] = -phi_poly[c + 1]
    return C_p


def cyclotomic_charpoly_via_order(M, order_divs, phis):
    """Exact cyclotomic factorization of charpoly(M) using M^order == I and Ramanujan trace solver."""
    n = len(M)
    is_f = isinstance(M[0][0], F)
    M_pows = {}
    for k in order_divs:
        M_pows[k] = mat_pow(M, k)
    assert M_pows[order_divs[-1]] == mat_eye(n, frac=is_f)
    tr_vec = [F(sum(M_pows[k][i][i] for i in range(n))) for k in order_divs]
    m_sz = len(order_divs)
    ram_mat = [[F(0)] * m_sz for _ in range(m_sz)]
    for col_idx, d in enumerate(order_divs):
        Cd = companion_mat(phis[d])
        for row_idx, k in enumerate(order_divs):
            Cdk = mat_pow(Cd, k)
            ram_mat[row_idx][col_idx] = F(sum(Cdk[i][i] for i in range(len(Cd))))
    mults = mat_vec(inv_matrix_frac(ram_mat), tr_vec)
    assert all(x.denominator == 1 and x >= 0 for x in mults)
    out = {d: int(x) for d, x in zip(order_divs, mults) if x > 0}
    assert sum(out[d] * (len(phis[d]) - 1) for d in out) == n
    return out


# ---------------------------------------------------------------------------
# E8 Chevalley + E9 (c = -1) / E10 L=2 Shapovalov tools
# ---------------------------------------------------------------------------

def epsilon_mod2(u, v):
    s = 0
    for i in range(8):
        s += u[i] * v[i]
        for j in range(i):
            s += u[i] * C8[i][j] * v[j]
    return s & 1


N_e8 = {}
for a in ROOTS:
    for b in ROOTS:
        ab = (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5], a[6]+b[6], a[7]+b[7])
        if ab in e8.ROOTSET:
            N_e8[(a, b)] = -1 if epsilon_mod2(a, b) else 1


def add_to_alg_dict(d, key, coeff):
    if coeff == 0:
        return
    nv = d.get(key, 0) + coeff
    if nv == 0:
        d.pop(key, None)
    else:
        d[key] = nv


def e9ext_bracket_ops(op1, op2):
    out = {}
    if op1 == ("K9",) or op2 == ("K9",):
        return out
    if op1 == ("h10",):
        if op2 != ("h10",):
            g2 = op2[2]
            if g2 != 0:
                out[op2] = -g2
        return out
    if op2 == ("h10",):
        g1 = op1[2]
        if g1 != 0:
            out[op1] = g1
        return out
    k1, v1, g1 = op1
    k2, v2, g2 = op2
    g = g1 + g2
    if k1 == "h" and k2 == "h":
        if g == 0:
            c = C8[v1][v2]
            if c:
                out[("K9",)] = g1 * c
    elif k1 == "h" and k2 == "e":
        c = sum(C8[v1][j] * v2[j] for j in range(8))
        if c:
            out[("e", v2, g)] = c
    elif k1 == "e" and k2 == "h":
        c = -sum(C8[v2][j] * v1[j] for j in range(8))
        if c:
            out[("e", v1, g)] = c
    elif k1 == "e" and k2 == "e":
        if v1 == (-v2[0], -v2[1], -v2[2], -v2[3], -v2[4], -v2[5], -v2[6], -v2[7]):
            for i in range(8):
                if v1[i]:
                    out[("h", i, g)] = -v1[i]
            if g == 0:
                out[("K9",)] = -g1
        else:
            ab = (v1[0]+v2[0], v1[1]+v2[1], v1[2]+v2[2], v1[3]+v2[3],
                  v1[4]+v2[4], v1[5]+v2[5], v1[6]+v2[6], v1[7]+v2[7])
            if ab in e8.ROOTSET:
                out[("e", ab, g)] = N_e8[(v1, v2)]
    return out


def e9ext_bracket_dict(d1, d2):
    out = {}
    for k1, c1v in d1.items():
        for k2, c2v in d2.items():
            prod = c1v * c2v
            if prod == 0:
                continue
            for kr, cr in e9ext_bracket_ops(k1, k2).items():
                add_to_alg_dict(out, kr, prod * cr)
    return out


memo_no_V1 = {}
def normal_order_V1(ops):
    if ops in memo_no_V1:
        return memo_no_V1[ops]
    if not ops:
        return {(): 1}
    if ops[-1][2] <= 0:
        memo_no_V1[ops] = {}
        return {}
    idx = -1
    for i, op in enumerate(ops):
        if op[2] <= 0:
            idx = i
    if idx == -1:
        res = {ops: 1}
        memo_no_V1[ops] = res
        return res
    opA, opB = ops[idx], ops[idx + 1]
    res = dict(normal_order_V1(ops[:idx] + (opB, opA) + ops[idx + 2:]))
    for kr, cr in e9ext_bracket_ops(opA, opB).items():
        if kr == ("K9",):
            sub = normal_order_V1(ops[:idx] + ops[idx + 2:])
            for k_s, c_s in sub.items():
                add_to_alg_dict(res, k_s, -cr * c_s)
        else:
            sub = normal_order_V1(ops[:idx] + (kr,) + ops[idx + 2:])
            for k_s, c_s in sub.items():
                add_to_alg_dict(res, k_s, cr * c_s)
    memo_no_V1[ops] = res
    return res


def act_e9op_on_V1_monomial(op, ops):
    if op == ("K9",):
        return {ops: -1}
    if op == ("h10",):
        w = 2 - sum(x[2] for x in ops)
        return {ops: w} if w != 0 else {}
    return normal_order_V1((op,) + ops)


def act_e9dict_on_V1_dict(d_e9, d_v1):
    out = {}
    for op, c1v in d_e9.items():
        for ops, c2v in d_v1.items():
            prod = c1v * c2v
            if prod == 0:
                continue
            for nops, cr in act_e9op_on_V1_monomial(op, ops).items():
                add_to_alg_dict(out, nops, prod * cr)
    return out


memo_vev = {(): 1}
def vev(ops):
    if ops in memo_vev:
        return memo_vev[ops]
    if not ops:
        return 1
    if ops[-1][2] <= 0 or ops[0][2] >= 0:
        memo_vev[ops] = 0
        return 0
    idx = max(i for i, op in enumerate(ops) if op[2] <= 0)
    opA, opB = ops[idx], ops[idx + 1]
    total = vev(ops[:idx] + (opB, opA) + ops[idx + 2:])
    for kr, coeff in e9ext_bracket_ops(opA, opB).items():
        if kr == ("K9",):
            total += (-coeff) * vev(ops[:idx] + ops[idx + 2:])
        else:
            total += coeff * vev(ops[:idx] + (kr,) + ops[idx + 2:])
    memo_vev[ops] = total
    return total


def adjoint_monomial(ops):
    sign = 1
    adj = []
    for k, v, g in reversed(ops):
        if k == "h":
            adj.append(("h", v, -g))
        else:
            sign = -sign
            adj.append(("e", (-v[0], -v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7]), -g))
    return sign, tuple(adj)


def vev_V1_dict(u_ops, d_v1):
    s, adj = adjoint_monomial(u_ops)
    tot = 0
    for v_ops, cv in d_v1.items():
        if cv:
            tot += cv * s * vev(adj + v_ops)
    return tot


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


def inner_with_combo(bra_gens, combo):
    adjs = [adjoint_monomial(g) for g in bra_gens]
    out = [0] * len(bra_gens)
    for i, (si, ai) in enumerate(adjs):
        tot = 0
        for c, ops in combo:
            if c:
                tot += c * si * vev(ai + ops)
        out[i] = tot
    return out


def adjoint_e9op(op):
    k, v, g = op
    if k == "h":
        return 1, ("h", v, -g)
    return -1, ("e", (-v[0], -v[1], -v[2], -v[3], -v[4], -v[5], -v[6], -v[7]), -g)


memo_Lm1_Lp1 = {}
def bracket_Lm1_Lp1(u_ops, v_ops):
    key = (u_ops, v_ops)
    if key in memo_Lm1_Lp1:
        return memo_Lm1_Lp1[key]
    if not u_ops:
        if not v_ops:
            res = {("h10",): -1}
        else:
            y = v_ops[0]
            rest = v_ops[1:]
            sub = bracket_Lm1_Lp1((), rest)
            res = e9ext_bracket_dict({y: 1}, sub)
    else:
        x = u_ops[0]
        w_ops = u_ops[1:]
        sgn_ax, ax = adjoint_e9op(x)
        ax_v = act_e9op_on_V1_monomial(ax, v_ops)
        res = {}
        for v2_ops, c2v in ax_v.items():
            sub1 = bracket_Lm1_Lp1(w_ops, v2_ops)
            for kr, cr in sub1.items():
                add_to_alg_dict(res, kr, sgn_ax * c2v * cr)
        w_v = bracket_Lm1_Lp1(w_ops, v_ops)
        sub2 = e9ext_bracket_dict({ax: sgn_ax}, w_v)
        for kr, cr in sub2.items():
            add_to_alg_dict(res, kr, -cr)
    memo_Lm1_Lp1[key] = res
    return res


memo_L2_ket = {}
def L2_ket_bracket(u1_ops, v1_ops, v2_ops):
    """Compute [u1^dag, [v1, v2]] in V(1, *), memoized."""
    key = (u1_ops, v1_ops, v2_ops)
    if key in memo_L2_ket:
        return memo_L2_ket[key]
    u1_v1 = bracket_Lm1_Lp1(u1_ops, v1_ops)
    comb = act_e9dict_on_V1_dict(u1_v1, {v2_ops: 1})
    u1_v2 = bracket_Lm1_Lp1(u1_ops, v2_ops)
    t2_dict = act_e9dict_on_V1_dict(u1_v2, {v1_ops: 1})
    for ops, c in t2_dict.items():
        add_to_alg_dict(comb, ops, -c)
    memo_L2_ket[key] = comb
    return comb


def shapovalov_L2_pair(u1_ops, u2_ops, v1_ops, v2_ops):
    return vev_V1_dict(u2_ops, L2_ket_bracket(u1_ops, v1_ops, v2_ops))


# Build exact Ad(n_i) (i = 0..7) on E8 root generators: Ad(n_i)(e_r) = sigma_i(r) * e_{s_i(r)}
def ad_op_e8(op_dict, x_op, x_sign):
    out = {}
    for k, c in op_dict.items():
        if k[0] == "h":
            pass
        for kr, cr in e9ext_bracket_ops(x_op, k).items():
            if kr != ("K9",) and kr != ("h10",):
                add_to_alg_dict(out, kr, x_sign * c * cr)
    return out


def exp_ad_e8(op_dict, x_op, x_sign):
    res = dict(op_dict)
    term = dict(op_dict)
    fact = 1
    for k in range(1, 5):
        term = ad_op_e8(term, x_op, x_sign)
        if not term:
            break
        fact *= k
        for key, val in term.items():
            assert val % fact == 0
            add_to_alg_dict(res, key, val // fact)
    return res


AD_NI_ROOT = []  # AD_NI_ROOT[i][r] = (sign, s_i(r))
for i in range(8):
    ai = e8.node(i)
    nai = e8.neg(ai)
    e_op = ("e", ai, 0)
    f_op = ("e", nai, 0)
    rmap = {}
    for r in ROOTS:
        # f_i = -e_{-alpha_i} so -f_i = +e_{-alpha_i} (x_sign = +1)
        d = exp_ad_e8({("e", r, 0): 1}, e_op, 1)
        d = exp_ad_e8(d, f_op, 1)
        d = exp_ad_e8(d, e_op, 1)
        assert len(d) == 1
        (kr, sg), = d.items()
        assert kr[0] == "e" and kr[1] == e8.mirror_node(i, r) and sg in (1, -1)
        rmap[r] = (sg, kr[1])
    AD_NI_ROOT.append(rmap)


def apply_ni_to_ops(i, ops):
    """Apply Ad(n_i) to monomial ops|v_0>, returning list of (coeff, new_ops)."""
    terms = [(1, ())]
    for kind, val, g in ops:
        if kind == "h":
            c_hi = -C8[val][i]
            nxt = []
            for coef, cur_ops in terms:
                nxt.append((coef, cur_ops + (("h", val, g),)))
                if c_hi != 0:
                    nxt.append((coef * c_hi, cur_ops + (("h", i, g),)))
            terms = nxt
        elif kind == "e":
            sg, sr = AD_NI_ROOT[i][val]
            terms = [(coef * sg, cur_ops + (("e", sr, g),)) for coef, cur_ops in terms]
    return terms


# ---------------------------------------------------------------------------
# PART 1: Exact W(D_7) decomposition of the 148D singlet subspace of g_{(omega_1, 2, 2)}
# ---------------------------------------------------------------------------
print("=== PART 1: Exact W(D_7) decomposition of 148D singlet subspace in g_{(omega_1, 2, 2)} ===")
t_p1 = time.time()

C8_inv = inv_matrix_frac(C8)
C8_inv_int = [[int(x) for x in row] for row in C8_inv]
omega1 = tuple(C8_inv_int[i][0] for i in range(8))
assert half_sq(omega1) == 2

r0 = e8.sub(omega1, e8.THETA)
assert e8.is_root(r0) and pair_e8(e8.THETA, r0) == 0
v11_ops = (("e", e8.THETA, 1), ("e", r0, 1))
assert cross_gram([v11_ops], [v11_ops])[0][0] == 1

# Verify directly that n_i(v_11) == +v_11 for all i = 1..7 (nodes 2..8, W(D_7))
for i in range(1, 8):
    ni_v11 = apply_ni_to_ops(i, v11_ops)
    dot_v11 = sum(c * cross_gram([v11_ops], [ops])[0][0] for c, ops in ni_v11)
    assert dot_v11 == 1, (i, dot_v11)
print("Verified directly n_i(v_11) = +v_11 for all i = 1..7 (s_2..s_8).")

gens_om1_13 = [(("h", i, 2),) + v11_ops for i in range(8)] + [
    (("h", i, 1), ("h", j, 1)) + v11_ops for i in range(8) for j in range(i, 8)
]
assert len(gens_om1_13) == 44
G_om1_13 = cross_gram(gens_om1_13, gens_om1_13, symmetric=True)
assert int_matrix_rank(G_om1_13) == 44
G_om1_13_inv = inv_matrix_frac(G_om1_13)

pool_brackets = []
pool_labels = []
for g13 in gens_om1_13:
    pool_brackets.append(((), g13))
    pool_labels.append("e10_13")
for i in range(8):
    for j in range(8):
        pool_brackets.append(((("h", i, 1),), (("h", j, 1),) + v11_ops))
        pool_labels.append("h1_h1v11")

orth_pairs_om1 = [(a, e8.sub(omega1, a)) for a in ROOTS if pair_e8(omega1, a) == 2]
unordered_om1 = [(a, b) for a, b in orth_pairs_om1 if a < b]
assert len(unordered_om1) == 7

for a, b in unordered_om1:
    for i in range(8):
        for j in range(8):
            pool_brackets.append(((("h", i, 1), ("e", a, 1)), (("h", j, 1), ("e", b, 1))))
            pool_labels.append("11_orth")

basis_brackets = []
basis_labels = []
G_mat = []
MOD_GS = 1000000007
orth_trans_mod = []
orth_norms_mod = []
for cand, lbl in zip(pool_brackets, pool_labels):
    if len(basis_brackets) == 192:
        break
    k = len(basis_brackets)
    col_dots = [shapovalov_L2_pair(b[0], b[1], cand[0], cand[1]) for b in basis_brackets]
    cand_norm = shapovalov_L2_pair(cand[0], cand[1], cand[0], cand[1])
    proj_coeffs = []
    norm_sub = 0
    for r in range(k):
        orow = orth_trans_mod[r]
        dot_er_cand = sum(orow[j] * (col_dots[j] % MOD_GS) for j in range(r + 1)) % MOD_GS
        alpha_r = (dot_er_cand * pow(orth_norms_mod[r], MOD_GS - 2, MOD_GS)) % MOD_GS
        proj_coeffs.append(alpha_r)
        norm_sub = (norm_sub + alpha_r * dot_er_cand) % MOD_GS
    rem_norm = (cand_norm - norm_sub) % MOD_GS
    if rem_norm != 0:
        new_orth = [0] * (k + 1)
        new_orth[k] = 1
        for r in range(k):
            fac = proj_coeffs[r]
            if fac != 0:
                orow = orth_trans_mod[r]
                for j in range(r + 1):
                    new_orth[j] = (new_orth[j] - fac * orow[j]) % MOD_GS
        orth_trans_mod.append(new_orth)
        orth_norms_mod.append(rem_norm)
        for r in range(k):
            G_mat[r].append(col_dots[r])
        G_mat.append(col_dots + [cand_norm])
        basis_brackets.append(cand)
        basis_labels.append(lbl)

assert len(basis_brackets) == 192
assert dict(Counter(basis_labels)) == {"e10_13": 44, "h1_h1v11": 64, "11_orth": 84}
G_mat_F = [[F(x) for x in row] for row in G_mat]
G_mat_inv = inv_matrix_frac(G_mat_F)
# Verify positive-definiteness of G_mat over Q via exact LDL^T pivot signs (all > 0)!
L_check = [[F(x) for x in row] for row in G_mat]
for i in range(192):
    assert L_check[i][i] > 0, (i, L_check[i][i])
    pv = L_check[i][i]
    for r in range(i + 1, 192):
        if L_check[r][i] != 0:
            fac = L_check[r][i] / pv
            for c in range(i, 192):
                L_check[r][c] -= fac * L_check[i][c]
print(f"Reconstructed 192D g_(omega1, 2, 2) (pos-def verified) in {time.time() - t_p1:.3f}s")

# ad(f_{10}) : 192D -> 44D and 148D kernel
ad_f10_44_192 = [[F(0)] * 192 for _ in range(44)]
for col, (u1, u2) in enumerate(basis_brackets):
    f10_u1 = bracket_Lm1_Lp1((), u1)
    f10_u2 = bracket_Lm1_Lp1((), u2)
    res_dict = act_e9dict_on_V1_dict(f10_u1, {u2: 1})
    res_dict2 = act_e9dict_on_V1_dict(f10_u2, {u1: 1})
    for k_ops, c_val in res_dict2.items():
        add_to_alg_dict(res_dict, k_ops, -c_val)
    rhs = inner_with_combo(gens_om1_13, [(c, ops) for ops, c in res_dict.items()])
    coeffs = mat_vec(G_om1_13_inv, [F(x) for x in rhs])
    for r in range(44):
        ad_f10_44_192[r][col] = coeffs[r]

for r in range(44):
    for c in range(44):
        assert ad_f10_44_192[r][c] == F(2 if r == c else 0)
ker_f10_148, free_cols_148 = nullspace_basis_frac(ad_f10_44_192, return_free_cols=True)
assert len(ker_f10_148) == 148

# Build N_192[i] for i = 1..7 (W(D_7) generators s_2..s_8)
t_nd7 = time.time()
pair_to_idx_44 = {}
cur44 = 8
for a in range(8):
    for b in range(a, 8):
        pair_to_idx_44[(a, b)] = cur44
        cur44 += 1

def build_ad_ni_44(i):
    M44 = [[0] * 44 for _ in range(44)]
    for k in range(8):
        for r in range(8):
            M44[r][k] = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
    for a in range(8):
        for b in range(a, 8):
            col = pair_to_idx_44[(a, b)]
            ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
            tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
            for ra, ca in ta:
                for rb, cb in tb:
                    M44[pair_to_idx_44[(min(ra, rb), max(ra, rb))]][col] += ca * cb
    return M44

# Canonical 11_orth brackets: ((r, s), a, b) with r < s
unordered_set = set(unordered_om1)
def canonical_11_orth(r, s, a, b):
    if (r, s) in unordered_set:
        return 1, (r, s, a, b)
    assert (s, r) in unordered_set
    return -1, (s, r, b, a)

# Collect all canonical 11_orth brackets needed for n_i(b_c) (i=1..7, c=108..191)
needed_11 = {}  # key=(r,s,a,b) -> projected 192D vector
col_actions_108 = {}  # (i, c) -> list of (coeff, (r,s,a,b))
for i in range(1, 8):
    for c in range(108, 192):
        u1, u2 = basis_brackets[c]
        a_idx, r_root = u1[0][1], u1[1][1]
        b_idx, s_root = u2[0][1], u2[1][1]
        sg_r, sr = AD_NI_ROOT[i][r_root]
        sg_s, ss = AD_NI_ROOT[i][s_root]
        ta = [(a_idx, 1)] + ([(i, -C8[a_idx][i])] if C8[a_idx][i] else [])
        tb = [(b_idx, 1)] + ([(i, -C8[b_idx][i])] if C8[b_idx][i] else [])
        terms = []
        for ra, ca in ta:
            for rb, cb in tb:
                sgn_swap, key = canonical_11_orth(sr, ss, ra, rb)
                terms.append((sg_r * sg_s * ca * cb * sgn_swap, key))
                needed_11[key] = None
        col_actions_108[(i, c)] = terms

print(f"Unique canonical 11_orth brackets needed for W(D_7) on 192D: {len(needed_11)}")

# Group basis_brackets[0..191] by u1_ops for fast projection!
rows_by_u1 = {}
for row_idx, (u1, u2) in enumerate(basis_brackets):
    rows_by_u1.setdefault(u1, []).append((row_idx, u2))

# Clear G_mat_inv LCM once for fast integer matrix multiplication
G_inv_lcm = 1
for row in G_mat_inv:
    for x in row:
        if x.denominator != 1:
            G_inv_lcm = math.lcm(G_inv_lcm, x.denominator)
G_inv_int = [[int(x * G_inv_lcm) for x in row] for row in G_mat_inv]

needed_keys = list(needed_11.keys())
ips_cols = []
for key in needed_keys:
    r_root, s_root, a_idx, b_idx = key
    v1 = (("h", a_idx, 1), ("e", r_root, 1))
    v2 = (("h", b_idx, 1), ("e", s_root, 1))
    ips = [0] * 192
    for u1, row_list in rows_by_u1.items():
        ket = L2_ket_bracket(u1, v1, v2)
        for row_idx, u2 in row_list:
            ips[row_idx] = vev_V1_dict(u2, ket)
    ips_cols.append(ips)

# Multiply G_inv_int (192x192) * ips_mat (192 x len(needed_keys)) in pure int!
ips_mat_T = ips_cols  # already column-major!
G_inv_rows = G_inv_int
for k_idx, key in enumerate(needed_keys):
    col_vec = ips_mat_T[k_idx]
    needed_11[key] = [F(sum(G_inv_rows[r][j] * col_vec[j] for j in range(192)), G_inv_lcm) for r in range(192)]

# Assemble N_192[1..7]
N_192 = {}
idx_h1v11 = {(a, b): 44 + 8 * a + b for a in range(8) for b in range(8)}
for i in range(1, 8):
    M = [[F(0)] * 192 for _ in range(192)]
    M44 = build_ad_ni_44(i)
    for r in range(44):
        for c in range(44):
            M[r][c] = F(M44[r][c])
    for a in range(8):
        for b in range(8):
            col = idx_h1v11[(a, b)]
            ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
            tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
            for ra, ca in ta:
                for rb, cb in tb:
                    M[idx_h1v11[(ra, rb)]][col] += F(ca * cb)
    for c in range(108, 192):
        for coef, key in col_actions_108[(i, c)]:
            vec = needed_11[key]
            for r in range(192):
                if vec[r]:
                    M[r][c] += F(coef) * vec[r]
    N_192[i] = M

# Verify N_192[1..7] involution, G-symmetry (G*N symmetric + N^2=I => N^T G N = G), and ker(f_10) invariance
I192_F = mat_eye(192, frac=True)
K_192_148 = [[ker_f10_148[c][r] for c in range(148)] for r in range(192)]
N_148 = {}
for i in range(1, 8):
    assert mat_mul_frac_fast(N_192[i], N_192[i]) == I192_F, i
    GN = mat_mul_frac_fast(G_mat_F, N_192[i])
    assert all(GN[r][c] == GN[c][r] for r in range(192) for c in range(r + 1, 192)), i
    NK = mat_mul_frac_fast(N_192[i], K_192_148)
    # Verify N_192[i] maps ker(f_{10}) into ker(f_{10})
    f10_NK = mat_mul_frac_fast(ad_f10_44_192, NK)
    assert all(x == 0 for row in f10_NK for x in row), i
    N_148[i] = [[NK[free_cols_148[r]][c] for c in range(148)] for r in range(148)]

# Verify ALL D_7 Tits relations on N_148[1..7] (and on 44D in build_ad_ni_44)
I148_F = mat_eye(148, frac=True)
for i in range(1, 8):
    assert mat_mul_frac_fast(N_148[i], N_148[i]) == I148_F
P148 = {}
for i in range(1, 8):
    for j in range(1, 8):
        if i != j:
            P148[(i, j)] = mat_mul_frac_fast(N_148[i], N_148[j])
for i in range(1, 8):
    for j in range(i + 1, 8):
        if C8[i][j] == 0:
            assert P148[(i, j)] == P148[(j, i)]
        else:
            assert mat_mul_frac_fast(N_148[i], P148[(j, i)]) == mat_mul_frac_fast(N_148[j], P148[(i, j)])

print(f"Constructed and verified exact W(D_7) matrices N_192[1..7] and N_148[1..7] in {time.time() - t_nd7:.3f}s!")

# Build full 55 x 55 character table of W(D_7)
def partitions(n, max_p=None):
    if max_p is None:
        max_p = n
    if n == 0:
        return [()]
    res = []
    for k in range(min(n, max_p), 0, -1):
        for p in partitions(n - k, k):
            res.append((k,) + p)
    return res

def mn_char(lam, mu):
    memo = {}
    def rec(l, idx):
        key = (l, idx)
        if key in memo:
            return memo[key]
        if idx == len(mu):
            return 1 if not l else 0
        r = mu[idx]
        m = len(l) + r
        b = [(l[i] if i < len(l) else 0) + (m - 1 - i) for i in range(m)]
        bset = set(b)
        tot = 0
        for pos, val in enumerate(b):
            nv = val - r
            if nv >= 0 and nv not in bset:
                leg = sum(1 for x in b if nv < x < val)
                nb = sorted([nv if k == pos else b[k] for k in range(m)], reverse=True)
                nl = tuple(nb[k] - (m - 1 - k) for k in range(m) if nb[k] - (m - 1 - k) > 0)
                sgn = -1 if (leg & 1) else 1
                tot += sgn * rec(nl, idx + 1)
        memo[key] = tot
        return tot
    return rec(tuple(lam), 0)

irreps_d7 = []
for k in range(0, 4):
    for lam in partitions(k):
        for mu in partitions(7 - k):
            irreps_d7.append((lam, mu))
assert len(irreps_d7) == 55

classes_d7 = []
for bsize in range(0, 8):
    for beta in partitions(bsize):
        if len(beta) % 2 == 0:
            for alpha in partitions(7 - bsize):
                ca = Counter(alpha)
                cb = Counter(beta)
                z = 1
                for r, c in ca.items():
                    z *= ((2 * r) ** c) * math.factorial(c)
                for r, c in cb.items():
                    z *= ((2 * r) ** c) * math.factorial(c)
                sz = (2 ** 7) * math.factorial(7) // z
                classes_d7.append((alpha, beta, sz))
assert len(classes_d7) == 55 and sum(c[2] for c in classes_d7) == 322560

def split_cycles(alpha, beta, k):
    items = [(r, 1) for r in alpha] + [(r, -1) for r in beta]
    cnt = Counter(items)
    keys = sorted(cnt.keys())
    def bt(idx, rem, cx, cy, coef):
        if idx == len(keys):
            if rem == 0:
                yield tuple(sorted(cx, reverse=True)), tuple(sorted(cy, reverse=True)), coef
            return
        r, s = keys[idx]
        mult = cnt[(r, s)]
        for take_x in range(0, mult + 1):
            if take_x * r > rem:
                break
            take_y = mult - take_x
            ways = math.comb(mult, take_x)
            sgn = -1 if (s == -1 and (take_y & 1)) else 1
            yield from bt(idx + 1, rem - take_x * r, cx + [r] * take_x, cy + [r] * take_y, coef * ways * sgn)
    yield from bt(0, k, [], [], 1)

char_table_d7 = []
for lam, mu in irreps_d7:
    k = sum(lam)
    row = []
    for alpha, beta, sz in classes_d7:
        val = 0
        for cx, cy, coef in split_cycles(alpha, beta, k):
            val += coef * mn_char(lam, cx) * mn_char(mu, cy)
        row.append(val)
    char_table_d7.append(row)

for i in range(55):
    for j in range(i, 55):
        ip = sum(classes_d7[c][2] * char_table_d7[i][c] * char_table_d7[j][c] for c in range(55))
        assert ip == (322560 if i == j else 0)
id_class_idx = next(c for c, (a, b, sz) in enumerate(classes_d7) if sz == 1)

# Map s_2..s_8 to 7 x 7 signed permutations in wire coordinates (wires 0..6)
def wire_mat_7(node_idx):
    M = [[0] * 7 for _ in range(7)]
    for w in range(7):
        x = [F(1 if k == w else 0) for k in range(8)]
        v = wires.from_wires(x)
        v2 = e8.mirror_node(node_idx, v)
        w2 = wires.to_wires(v2)
        assert w2[7] == 0
        for r in range(7):
            assert w2[r].denominator == 1
            M[r][w] = int(w2[r])
    return M

W7_gens = {i: wire_mat_7(i) for i in range(1, 8)}

def cycle_type_7(M):
    visited = [False] * 7
    alpha, beta = [], []
    for start in range(7):
        if visited[start]:
            continue
        cur = start
        sgn = 1
        length = 0
        while not visited[cur]:
            visited[cur] = True
            nxt = next(r for r in range(7) if M[r][cur] != 0)
            sgn *= M[nxt][cur]
            cur = nxt
            length += 1
        if sgn == 1:
            alpha.append(length)
        else:
            beta.append(length)
    return tuple(sorted(alpha, reverse=True)), tuple(sorted(beta, reverse=True))

# Express each class (alpha, beta) as (sign_pairs, perm_cycles) where:
#   - beta cycles occupy [0..bsize-1], alpha cycles occupy [bsize..6]
#   - sign_pairs is tuple of pairs (u, v) for negating wires u and v
#   - perm_cycles is tuple of (pos, length) with length >= 2 for cycling [pos..pos+length-1]
class_specs = []
for alpha, beta, sz in classes_d7:
    pos = 0
    neg_starts = []
    cyc_list = []
    for L in beta:
        neg_starts.append(pos)
        if L >= 2:
            cyc_list.append((pos, L))
        pos += L
    for L in alpha:
        if L >= 2:
            cyc_list.append((pos, L))
        pos += L
    assert pos == 7 and len(neg_starts) % 2 == 0
    sign_pairs = tuple((neg_starts[2*m], neg_starts[2*m+1]) for m in range(len(neg_starts) // 2))
    class_specs.append((sign_pairs, tuple(cyc_list), alpha, beta))

# Build T[0..5] (= s_3..s_8 -> N_148[2..7]) and F01 (= s_2 * s_3) on 7x7, 44D, 148D!
t_tr = time.time()
T_7 = [W7_gens[k + 2] for k in range(6)]
F01_7 = mat_mul_int(W7_gens[1], W7_gens[2])

def build_flip_7(u, v):
    # u < v: move u->0, v->1, apply F01, reverse
    res = mat_eye(7)
    for k in range(u - 1, -1, -1):
        res = mat_mul_int(T_7[k], res)
    for k in range(v - 1, 0, -1):
        res = mat_mul_int(T_7[k], res)
    res = mat_mul_int(F01_7, res)
    for k in range(1, v):
        res = mat_mul_int(T_7[k], res)
    for k in range(u):
        res = mat_mul_int(T_7[k], res)
    return res

# Verify on 7x7 first!
for sign_pairs, cyc_list, alpha, beta in class_specs:
    M = mat_eye(7)
    for pos, L in cyc_list:
        for k in range(pos, pos + L - 1):
            M = mat_mul_int(T_7[k], M)
    for u, v in sign_pairs:
        M = mat_mul_int(build_flip_7(u, v), M)
    assert cycle_type_7(M) == (alpha, beta), (alpha, beta, cycle_type_7(M))

# Compute exact traces on 148D and 44D using prefix caches for sign_pairs and cyc_list!
n_mats_44_d7 = [build_ad_ni_44(i) for i in range(1, 8)]
T_44 = [n_mats_44_d7[k + 1] for k in range(6)]
F01_44 = mat_mul_int(n_mats_44_d7[0], n_mats_44_d7[1])

T_148 = [N_148[k + 2] for k in range(6)]
F01_148 = mat_mul_frac_fast(N_148[1], N_148[2])

# Incremental F_{u, v} on 148D and 44D: F_{0,1} = F01, F_{0,v} = T[v-1] F_{0,v-1} T[v-1], F_{u,v} = T[u-1] F_{u-1,v} T[u-1]
needed_uv = sorted({uv for sp, _, _, _ in class_specs for uv in sp})
F_uv_148 = {(0, 1): F01_148}
F_uv_44 = {(0, 1): F01_44}
def get_F_uv(u, v):
    if (u, v) in F_uv_148:
        return F_uv_148[(u, v)], F_uv_44[(u, v)]
    if u == 0:
        p148, p44 = get_F_uv(0, v - 1)
        m148 = mat_mul_frac_fast(T_148[v - 1], mat_mul_frac_fast(p148, T_148[v - 1]))
        m44 = mat_mul_int(T_44[v - 1], mat_mul_int(p44, T_44[v - 1]))
    else:
        p148, p44 = get_F_uv(u - 1, v)
        m148 = mat_mul_frac_fast(T_148[u - 1], mat_mul_frac_fast(p148, T_148[u - 1]))
        m44 = mat_mul_int(T_44[u - 1], mat_mul_int(p44, T_44[u - 1]))
    F_uv_148[(u, v)] = m148
    F_uv_44[(u, v)] = m44
    return m148, m44

for u, v in needed_uv:
    get_F_uv(u, v)

# Cache products of sign_pairs (prefix tree)
sign_cache_148 = {(): I148_F}
sign_cache_44 = {(): mat_eye(44)}
for sp in sorted({sp for sp, _, _, _ in class_specs}, key=len):
    if sp not in sign_cache_148:
        pref = sp[:-1]
        uv = sp[-1]
        sign_cache_148[sp] = mat_mul_frac_fast(F_uv_148[uv], sign_cache_148[pref])
        sign_cache_44[sp] = mat_mul_int(F_uv_44[uv], sign_cache_44[pref])

# Cache cycle matrices C_{(pos, L)} on 148D and 44D, and products of cyc_list!
cyc_cache_148 = {}
cyc_cache_44 = {}
for _, cyc_list, _, _ in class_specs:
    for pL in cyc_list:
        if pL not in cyc_cache_148:
            pos, L = pL
            M148 = I148_F
            M44 = mat_eye(44)
            for k in range(pos, pos + L - 1):
                M148 = mat_mul_frac_fast(T_148[k], M148)
                M44 = mat_mul_int(T_44[k], M44)
            cyc_cache_148[pL] = M148
            cyc_cache_44[pL] = M44

perm_cache_148 = {(): I148_F}
perm_cache_44 = {(): mat_eye(44)}
for cl in sorted({cl for _, cl, _, _ in class_specs}, key=len):
    if cl not in perm_cache_148:
        pref = cl[:-1]
        last = cl[-1]
        perm_cache_148[cl] = mat_mul_frac_fast(cyc_cache_148[last], perm_cache_148[pref])
        perm_cache_44[cl] = mat_mul_int(cyc_cache_44[last], perm_cache_44[pref])

chi_148 = []
chi_44 = []
for sign_pairs, cyc_list, alpha, beta in class_specs:
    tr148 = mat_trace_prod_frac(sign_cache_148[sign_pairs], perm_cache_148[cyc_list])
    assert tr148.denominator == 1
    chi_148.append(int(tr148))
    P44 = perm_cache_44[cyc_list]
    S44 = sign_cache_44[sign_pairs]
    tr44 = sum(S44[i][j] * P44[j][i] for i in range(44) for j in range(44))
    chi_44.append(tr44)

print(f"Evaluated chi_148 and chi_44 on all 55 conjugacy classes of W(D_7) in {time.time() - t_tr:.3f}s")

def decompose_d7_character(chi_vec):
    decomp = []
    for idx, ((lam, mu), row) in enumerate(zip(irreps_d7, char_table_d7)):
        ip = sum(classes_d7[c][2] * chi_vec[c] * row[c] for c in range(55))
        assert ip % 322560 == 0 and ip >= 0, (lam, mu, ip)
        mult = ip // 322560
        if mult > 0:
            decomp.append({"lam": list(lam), "mu": list(mu), "dim": row[id_class_idx], "mult": mult})
    assert sum(d["dim"] * d["mult"] for d in decomp) == chi_vec[id_class_idx]
    for c in range(55):
        assert sum(d["mult"] * char_table_d7[irreps_d7.index((tuple(d["lam"]), tuple(d["mu"])))][c] for d in decomp) == chi_vec[c]
    return decomp

decomp_44 = decompose_d7_character(chi_44)
decomp_148 = decompose_d7_character(chi_148)

print("44D triplet W(D_7) decomposition:", [(d["dim"], d["mult"], d["lam"], d["mu"]) for d in decomp_44])
print("148D singlet W(D_7) decomposition:", [(d["dim"], d["mult"], d["lam"], d["mu"]) for d in decomp_148])

# Cross-checks on 148D:
# 1) dim(148^{W(D_7)}) directly via nullspace of N_148[1..7] - I
eqs_d7_148 = []
for i in range(1, 8):
    M = N_148[i]
    for r in range(148):
        eqs_d7_148.append([M[r][c] - (F(1) if r == c else F(0)) for c in range(148)])
fixed_d7_148 = nullspace_basis_frac(eqs_d7_148)
triv_mult_148 = next((d["mult"] for d in decomp_148 if d["lam"] == [] and d["mu"] == [7]), 0)
assert len(fixed_d7_148) == triv_mult_148

# 2) Central reflection sum C_refl^{D7} = sum_{r in D_7^+} s_r (42 positive roots) on 148D
# Note: in W(D_7), single reflection class is alpha=(2,1,1,1,1,1), beta=() (42 elements: 21 t_{a,b} + 21 u_{a,b})
refl_class_idx = next(c for c, (a, b, sz) in enumerate(classes_d7) if a == (2, 1, 1, 1, 1, 1) and b == ())
assert classes_d7[refl_class_idx][2] == 42
t_refl_148 = {(a, a + 1): T_148[a] for a in range(6)}
for d in range(2, 7):
    for a in range(7 - d):
        b = a + d
        t_refl_148[(a, b)] = mat_mul_frac_fast(T_148[b - 1], mat_mul_frac_fast(t_refl_148[(a, b - 1)], T_148[b - 1]))
u_refl_148 = {(0, 1): N_148[1]}
for b in range(2, 7):
    u_refl_148[(0, b)] = mat_mul_frac_fast(T_148[b - 1], mat_mul_frac_fast(u_refl_148[(0, b - 1)], T_148[b - 1]))
for a in range(1, 6):
    for b in range(a + 1, 7):
        u_refl_148[(a, b)] = mat_mul_frac_fast(T_148[a - 1], mat_mul_frac_fast(u_refl_148[(a - 1, b)], T_148[a - 1]))
all_42_refl = list(t_refl_148.values()) + list(u_refl_148.values())
assert len(all_42_refl) == 42
C_refl_D7_148 = [[sum(M[r][c] for M in all_42_refl) for c in range(148)] for r in range(148)]
tr_crefl_148 = sum(C_refl_D7_148[i][i] for i in range(148))
assert tr_crefl_148 == 42 * chi_148[refl_class_idx]
# Verify C_refl_D7_148 eigenvalues (42 * chi_irr(s_r) / dim_irr) match exact nullspaces!
crefl_d7_eigs = Counter()
for d in decomp_148:
    idx_irr = irreps_d7.index((tuple(d["lam"]), tuple(d["mu"])))
    lam_val = F(42 * char_table_d7[idx_irr][refl_class_idx], d["dim"])
    assert lam_val.denominator == 1
    crefl_d7_eigs[int(lam_val)] += d["dim"] * d["mult"]
for eig_val, mult_expected in crefl_d7_eigs.items():
    Meig = [[C_refl_D7_148[r][c] - (F(eig_val) if r == c else F(0)) for c in range(148)] for r in range(148)]
    nsp = nullspace_basis_frac(Meig)
    assert len(nsp) == mult_expected, (eig_val, len(nsp), mult_expected)
print(f"Verified C_refl(D_7) on 148D: exact eigenspaces {dict(sorted(crefl_d7_eigs.items()))}")

# 3) W_{D7} Coxeter element on 148D: F_D7 = {2,3,5,7} (1,2,4,6), G_D7 = {4,6,8} (3,5,7)
W_FD7_148 = I148_F
for idx in (1, 2, 4, 6):
    W_FD7_148 = mat_mul_frac_fast(N_148[idx], W_FD7_148)
W_GD7_148 = I148_F
for idx in (3, 5, 7):
    W_GD7_148 = mat_mul_frac_fast(N_148[idx], W_GD7_148)
W_D7_148 = mat_mul_frac_fast(W_GD7_148, W_FD7_148)

phis_30 = cyclotomic_polys(30)
divs12 = [1, 2, 3, 4, 6, 12]
w_d7_148_factors = cyclotomic_charpoly_via_order(W_D7_148, divs12, phis_30)
tr_wd7_148 = sum(W_D7_148[i][i] for i in range(148))
assert tr_wd7_148.denominator == 1

# Also check W_{D7} charpoly on each irrep in decomp_148 via the character table!
# Note: W_{D7} in 7x7 has cycle type: let's compute cycle_type_7(W_D7_7) and powers W_D7^d for d in divs12!
W_FD7_7 = mat_eye(7)
for idx in (1, 2, 4, 6):
    W_FD7_7 = mat_mul_int(W7_gens[idx], W_FD7_7)
W_GD7_7 = mat_eye(7)
for idx in (3, 5, 7):
    W_GD7_7 = mat_mul_int(W7_gens[idx], W_GD7_7)
W_D7_7 = mat_mul_int(W_GD7_7, W_FD7_7)
wd7_pow_class = {}
for k in divs12:
    ct = cycle_type_7(mat_pow(W_D7_7, k))
    wd7_pow_class[k] = next(c for c, (a, b, sz) in enumerate(classes_d7) if (a, b) == ct)
assert int(tr_wd7_148) == chi_148[wd7_pow_class[1]]

ram12 = [[F(0)] * 6 for _ in range(6)]
for ci, d in enumerate(divs12):
    Cd = companion_mat(phis_30[d])
    for ri, k in enumerate(divs12):
        Cdk = mat_pow(Cd, k)
        ram12[ri][ci] = F(sum(Cdk[i][i] for i in range(len(Cd))))
ram12_inv = inv_matrix_frac(ram12)

predicted_wd7_facs = Counter()
for d in decomp_148:
    idx_irr = irreps_d7.index((tuple(d["lam"]), tuple(d["mu"])))
    tr_vec_irr = [F(char_table_d7[idx_irr][wd7_pow_class[k]]) for k in divs12]
    mults_irr = mat_vec(ram12_inv, tr_vec_irr)
    fac_irr = {div_k: int(m) for div_k, m in zip(divs12, mults_irr) if m > 0}
    d["W_D7_charpoly"] = {f"Phi_{k}": v for k, v in sorted(fac_irr.items())}
    for div_k, m in fac_irr.items():
        predicted_wd7_facs[div_k] += d["mult"] * m

assert dict(predicted_wd7_facs) == w_d7_148_factors
print(f"Verified 148D W_D7 charpoly matches irrep product: { {f'Phi_{k}': v for k, v in sorted(w_d7_148_factors.items())} }, Tr(W_D7)={int(tr_wd7_148)}, dim(fixed)={len(fixed_d7_148)}")


# ---------------------------------------------------------------------------
# PART 2: M^2 = 6 (m = 3) on M6_2 = (THETA, 2, 2) (727D) & W(E_7) on 192D/191D
# ---------------------------------------------------------------------------
print("\n=== PART 2: M^2 = 6 (m = 3) on M6_2 = (THETA, 2, 2) (727D) and W(E_7) ===")
t_p2 = time.time()

# Build H[0..4] cleanly for Peterson and Freudenthal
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
        assert len(nxt) == 240 * stack.sigma3(h)
        shells.append(nxt)
    return [sorted(s) for s in shells]

shells = build_shells_fast(4)
shells_c = [[(x, tuple(sum(C8[i][j]*x[j] for j in range(8)) for i in range(8))) for x in s] for s in shells]

def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))

# L = 0, 1, 2, 3, 4 Peterson up to m = 3 (to confirm (1, 192, 727, 192, 1) cleanly)
c0_delta = {}
mult0_delta = {}
for k in range(1, 10):
    rhs = sum(F(-2) * 240 * (k // d) for d in divisors(k))
    c0_delta[k] = rhs / F(-60 * k)
    sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
    mult0_delta[k] = int(c0_delta[k] - sub)
    assert mult0_delta[k] == 8

c1 = {-1: F(1)}
mult1 = {-1: 1}
for m in range(0, 6):
    v = to_ten((0,)*8, 1, m)
    denom = F(-2*m - 2*sum(v))
    rhs = F(0)
    for k in range(1, m + 2):
        rhs += 2 * F(-k) * c0_delta[k] * c1[m - k]
    d = 1
    while d * d <= m + 1:
        r = 0
        while d * d + d * r <= m + 1:
            rhs += 2 * (120 if r == 0 else 240) * F(-2*d*d - d*r, d) * c1[m - d*r - d*d]
            r += 1
        d += 1
    c1[m] = rhs / denom
    assert c1[m].denominator == 1
    mult1[m] = int(c1[m])

cmap2 = {}
for orb, h in ((0, 0), (1, 1), (2, 2)):
    for x in shells[h]:
        c = tuple(t & 1 for t in x)
        if c not in cmap2:
            cmap2[c] = orb
reps2 = {orb: ([x for x in shells[orb] if is_antidominant(x) and cmap2[tuple(t & 1 for t in x)] == orb][0], orb) for orb in range(3)}

c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
mult2 = {(1, -1): 1, (0, -4): 0}
targets2 = sorted([((m + h) // 2, m, orb, x, h) for m in range(0, 5) for orb, (x, h) in reps2.items() if (m + h) % 2 == 0])
for f, m, orb, x, h in targets2:
    v = to_ten(x, 2, f)
    denom = F(-2*m - 2*sum(v))
    rhs = F(0)
    k = 1
    while m - 2*k >= -4:
        mp = m - 2*k
        if mp >= -1 or (orb == 0 and mp == -4):
            rhs += 2 * F(-2*k) * c0_delta[k] * c2[(orb, mp)]
        k += 1
    d = 1
    while d*d - 2*d <= m + 4:
        r = 0
        while m - 2*d*r + 2*d - d*d >= -4:
            for a, ac in (POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS):
                x2 = tuple(x[t] - d*a[t] for t in range(8))
                h2 = half_sq(x2)
                mp = 2*(f - d*r) - h2
                orb2 = cmap2[tuple(t & 1 for t in x2)]
                if mp >= -1 or (mp == -4 and orb2 == 0):
                    rhs += 2 * F(d*dot_rc(x2, ac) - 2*d*r, d) * c2[(orb2, mp)]
            r += 1
        d += 1
    for h1 in range(0, min(4, f + 2) + 1):
        for x1, x1c in shells_c[h1]:
            x2 = tuple(x[t] - x1[t] for t in range(8))
            h2 = h - dot_rc(x, x1c) + h1
            if h1 + h2 > f + 2:
                continue
            factor = 1 if h2 <= 4 else 2
            pairing = dot_rc(x2, x1c) - f
            s_c1 = sum(c1[f1 - h1] * c1[(f - f1) - h2] for f1 in range(h1 - 1, f - h2 + 2))
            rhs += factor * F(pairing) * s_c1
    c2[(orb, m)] = rhs / denom
    mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
    assert mval.denominator == 1
    mult2[(orb, m)] = int(mval)

# Verify alpha_{10}-string on M6_2 = (r, 2, 2):
# (r, 0, 4): real root -> 1
# (r, 1, 3): L=1, f=3, h=1 -> m = 2 -> mult1[2] = 192
# (r, 2, 2): L=2, f=2, h=1 -> m = 3 -> mult2[(1, 3)] = 727
# (r, 3, 1): s_{10}(r, 1, 3) -> 192
# (r, 4, 0): s_{10}(r, 0, 4) -> 1
assert mult1[2] == 192 and mult2[(1, 3)] == 727
alpha10_string_m6 = [1, 192, 727, 192, 1]
print(f"Verified alpha_10-string on M6_2 = (r, 2, 2): {alpha10_string_m6}")

# Verify Stab_{W(E8)}(THETA) = W(E_7) (nodes 1..7 -> 0-based 0..6, order 2,903,040)
for i in range(7):
    assert e8.mirror_node(i, e8.THETA) == e8.THETA
assert e8.mirror_node(7, e8.THETA) != e8.THETA
assert 696729600 // 240 == 2903040

# Construct g_{(THETA, 1, 3)} (192D) in V(1, 3) (v[8] = 4)
eT1 = (("e", e8.THETA, 1),)
assert cross_gram([eT1], [eT1])[0][0] == 1
gens_T13 = (
    [(("h", i, 3),) + eT1 for i in range(8)]
    + [(("h", i, 2), ("h", j, 1)) + eT1 for i in range(8) for j in range(8)]
    + [(("h", i, 1), ("h", j, 1), ("h", k, 1)) + eT1 for i in range(8) for j in range(i, 8) for k in range(j, 8)]
)
assert len(gens_T13) == 192
G_T13 = cross_gram(gens_T13, gens_T13, symmetric=True)
assert int_matrix_rank(G_T13) == 192
# Block-invert G_T13 (8 + 64 + 120)
G_T13_inv = [[F(0)] * 192 for _ in range(192)]
for r0, sz in ((0, 8), (8, 64), (72, 120)):
    blk_inv = inv_matrix_frac([[G_T13[r0 + r][r0 + c] for c in range(sz)] for r in range(sz)])
    for r in range(sz):
        for c in range(sz):
            G_T13_inv[r0 + r][r0 + c] = blk_inv[r][c]

# Locate e_THETA[4]|v_0> inside gens_T13
eT4 = (("e", e8.THETA, 4),)
norm_eT4 = cross_gram([eT4], [eT4])[0][0]
assert norm_eT4 == 4
rhs_eT4 = inner_with_combo(gens_T13, [(1, eT4)])
coeffs_eT4 = mat_vec(G_T13_inv, [F(x) for x in rhs_eT4])
assert sum(coeffs_eT4[r] * rhs_eT4[r] for r in range(192)) == 4

# Direct L = 2 Shapovalov norm of [e_{10}, [e_{10}, e_THETA[4]]] = -[|v_0>, e_THETA[4]|v_0>]
norm_spin2_L2 = shapovalov_L2_pair((), eT4, (), eT4)
assert norm_spin2_L2 == 24
# Direct [f_{10}, [|v_0>, e_THETA[4]|v_0>]] == 6 * e_THETA[4]|v_0>
f10_eT4 = bracket_Lm1_Lp1((), eT4)
ket_f10_spin2 = act_e9dict_on_V1_dict({("h10",): 1}, {eT4: 1})
# [f_{10}, [|v_0>, u]] = [-h_{10}, u] + [|v_0>, [f_{10}, u]] = (-w) u - [f_{10}, u]|v_0>
comb_f10_spin2 = {}
for ops, c in act_e9dict_on_V1_dict({("h10",): -1}, {eT4: 1}).items():
    add_to_alg_dict(comb_f10_spin2, ops, c)
for op, c in f10_eT4.items():
    if op not in (("K9",), ("h10",)):
        for ops, c2v in act_e9op_on_V1_monomial(op, ()).items():
            add_to_alg_dict(comb_f10_spin2, ops, -c * c2v)
rhs_f10_spin2 = inner_with_combo(gens_T13, [(c, ops) for ops, c in comb_f10_spin2.items()])
coeffs_f10_spin2 = mat_vec(G_T13_inv, [F(x) for x in rhs_f10_spin2])
assert coeffs_f10_spin2 == [6 * x for x in coeffs_eT4]
print("Verified directly [e_10, [e_10, e_THETA[4]]] != 0: L=2 Shapovalov norm = 24, ad(f_10) = 6 * e_THETA[4]|v_0> (j=2 quintuplet)!")

# Compute full 192 x 192 matrix of ad(f_{10}) ad(e_{10}) on g_{(THETA, 1, 3)}
# Note: ad(f_{10})([|v_0>, g_c]) = 2 * g_c - [f_{10}(g_c), |v_0>], where f_{10}(g_c) in Z * e_THETA[4]
M_f10_e10 = [[F(0)] * 192 for _ in range(192)]
for c, gc in enumerate(gens_T13):
    f10_gc = bracket_Lm1_Lp1((), gc)
    assert set(f10_gc.keys()).issubset({("e", e8.THETA, 4)})
    coef_eT4 = f10_gc.get(("e", e8.THETA, 4), 0)
    # [-h_{10}, gc] = +2 * gc, and [|v_0>, coef * e_THETA[4]] = -coef * e_THETA[4]|v_0>
    M_f10_e10[c][c] = F(2)
    if coef_eT4 != 0:
        for r in range(192):
            M_f10_e10[r][c] -= F(coef_eT4) * coeffs_eT4[r]

# Verify eigenvalues of M_f10_e10: 6 (mult 1, coeffs_eT4) and 2 (mult 191, G-orthogonal complement)
assert mat_vec(M_f10_e10, coeffs_eT4) == [6 * x for x in coeffs_eT4]
eig6_ns = nullspace_basis_frac([[M_f10_e10[r][c] - (F(6) if r == c else F(0)) for c in range(192)] for r in range(192)])
eig2_ns = nullspace_basis_frac([[M_f10_e10[r][c] - (F(2) if r == c else F(0)) for c in range(192)] for r in range(192)])
assert len(eig6_ns) == 1 and len(eig2_ns) == 191
# Verify L=2 Shapovalov Gram of [|v_0>, gens_T13] equals G_T13 * M_f10_e10 (check sample + exact rank 192!)
G_T13_F = [[F(x) for x in row] for row in G_T13]
G_L2_image = mat_mul_frac_fast(G_T13_F, M_f10_e10)
for idx_s in (0, 7, 8, 71, 72, 191):
    for idx_t in (0, 7, 8, 71, 72, 191):
        assert shapovalov_L2_pair((), gens_T13[idx_s], (), gens_T13[idx_t]) == G_L2_image[idx_s][idx_t]
assert int_matrix_rank([[int(x) for x in row] for row in G_L2_image]) == 192
print("Verified ad(f_{10}) ad(e_{10}) on g_{(THETA, 1, 3)} (192D) has eigenvalues 6^1 and 2^{191} (rank 192)!")
print("Therefore on g_{(THETA, 2, 2)} (727D): 1 spin-2 (+1) + 191 spin-1 (-1) + 535 spin-0 (+1) -> n_{10} = diag(+1 x 536, -1 x 191), Tr = +345!")

# W(E_7) decomposition of g_{(THETA, 1, 3)} (192D) and 191D triplet subspace!
# Note: n_1..n_7 (i=0..6) fix e_THETA[1]|v_0> and e_THETA[4]|v_0>!
for i in range(7):
    assert AD_NI_ROOT[i][e8.THETA] == (1, e8.THETA)
# Build Ad(n_i) (i=0..6) on 192D (identical to run1522's 8 + 64 + 120)
idx_h2h1 = {(a, b): 8 + 8 * a + b for a in range(8) for b in range(8)}
idx_h111 = {}
cur120 = 72
for a in range(8):
    for b in range(a, 8):
        for c in range(b, 8):
            idx_h111[(a, b, c)] = cur120
            cur120 += 1

def build_ad_ni_192(i):
    M = [[0] * 192 for _ in range(192)]
    for k in range(8):
        for r in range(8):
            M[r][k] = (1 if r == k else 0) - (C8[k][i] if r == i else 0)
    for a in range(8):
        for b in range(8):
            col = idx_h2h1[(a, b)]
            ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
            tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
            for ra, ca in ta:
                for rb, cb in tb:
                    M[idx_h2h1[(ra, rb)]][col] += ca * cb
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                col = idx_h111[(a, b, c)]
                ta = [(a, 1)] + ([(i, -C8[a][i])] if C8[a][i] else [])
                tb = [(b, 1)] + ([(i, -C8[b][i])] if C8[b][i] else [])
                tc = [(c, 1)] + ([(i, -C8[c][i])] if C8[c][i] else [])
                for ra, ca in ta:
                    for rb, cb in tb:
                        for rc, cc in tc:
                            M[idx_h111[tuple(sorted((ra, rb, rc)))]][col] += ca * cb * cc
    return M

n_mats_192_e7 = [build_ad_ni_192(i) for i in range(7)]
# Verify e_THETA[4]|v_0> is fixed by W(E_7)!
for M in n_mats_192_e7:
    assert mat_vec([[F(x) for x in r] for r in M], coeffs_eT4) == coeffs_eT4

# Decompose W(E_8) blocks (1, 8_A, 8_B, 28, 35, 112) under W(E_7) using C_refl^{E7} and check irreducibility!
# Build P_192 (same as run1522)
cols_8A = [[F(1 if r == k else 0) for r in range(192)] for k in range(8)]
col_1 = [F(0)] * 192
for a in range(8):
    for b in range(8):
        col_1[idx_h2h1[(a, b)]] = C8_inv[a][b]
cols_28 = []
for a in range(8):
    for b in range(a + 1, 8):
        v = [F(0)] * 192
        v[idx_h2h1[(a, b)]] = F(1)
        v[idx_h2h1[(b, a)]] = F(-1)
        cols_28.append(v)
g_col_1 = mat_vec(G_T13_F, col_1)
sym64_basis = []
for a in range(8):
    for b in range(a, 8):
        v = [F(0)] * 192
        v[idx_h2h1[(a, b)]] = F(1)
        v[idx_h2h1[(b, a)]] = F(1)
        sym64_basis.append(v)
piv_s1 = next(idx for idx, v in enumerate(sym64_basis) if sum(g_col_1[k] * v[k] for k in range(192)) != 0)
dot_piv1 = sum(g_col_1[k] * sym64_basis[piv_s1][k] for k in range(192))
cols_35 = []
for idx, v in enumerate(sym64_basis):
    if idx == piv_s1:
        continue
    fac = sum(g_col_1[k] * v[k] for k in range(192)) / dot_piv1
    cols_35.append([v[k] - fac * sym64_basis[piv_s1][k] for k in range(192)])
cols_8B = []
for m in range(8):
    v = [F(0)] * 192
    for a in range(8):
        for b in range(8):
            v[idx_h111[tuple(sorted((a, b, m)))]] += C8_inv[a][b]
    cols_8B.append(v)
g_8B = [mat_vec(G_T13_F, v)[72:192] for v in cols_8B]
cols_112 = [[F(0)] * 72 + v for v in nullspace_basis_frac(g_8B)]

all_cols_192 = cols_8A + [col_1] + cols_28 + cols_35 + cols_8B + cols_112
P_192 = [[all_cols_192[c][r] for c in range(192)] for r in range(192)]
P_64_inv = inv_matrix_frac([[P_192[8 + r][8 + c] for c in range(64)] for r in range(64)])
P_120_inv = inv_matrix_frac([[P_192[72 + r][72 + c] for c in range(120)] for r in range(120)])
P_192_inv = [[F(0)] * 192 for _ in range(192)]
for r in range(8):
    P_192_inv[r][r] = F(1)
for r in range(64):
    for c in range(64):
        P_192_inv[8 + r][8 + c] = P_64_inv[r][c]
for r in range(120):
    for c in range(120):
        P_192_inv[72 + r][72 + c] = P_120_inv[r][c]

# Build C_refl^{E7} (63 positive roots of E7 = storey(7)) on 8, 64, 120
E7_POS_PAIRS = [(r, tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8))) for r in e8.storey(7) if sum(r) > 0]
assert len(E7_POS_PAIRS) == 63

C_e7_192 = [[0] * 192 for _ in range(192)]
for r_vec, r_c in E7_POS_PAIRS:
    sr_terms = []
    for k in range(8):
        rc_k = r_c[k]
        if rc_k == 0:
            sr_terms.append([(k, 1)])
        else:
            sr_terms.append([(m, (1 if m == k else 0) - rc_k * r_vec[m]) for m in range(8) if (1 if m == k else 0) - rc_k * r_vec[m] != 0])
    # 8 block
    for k in range(8):
        for ra, ca in sr_terms[k]:
            C_e7_192[ra][k] += ca
    # 64 block
    for a in range(8):
        for b in range(8):
            col = idx_h2h1[(a, b)]
            for ra, ca in sr_terms[a]:
                for rb, cb in sr_terms[b]:
                    C_e7_192[idx_h2h1[(ra, rb)]][col] += ca * cb
    # 120 block
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                col = idx_h111[(a, b, c)]
                for ra, ca in sr_terms[a]:
                    for rb, cb in sr_terms[b]:
                        for rc, cc in sr_terms[c]:
                            C_e7_192[idx_h111[tuple(sorted((ra, rb, rc)))]][col] += ca * cb * cc

C_e7_sp = mat_mul_frac_fast(P_192_inv, mat_mul_frac_fast([[F(x) for x in r] for r in C_e7_192], P_192))
n_e7_sp = [mat_mul_frac_fast(P_192_inv, mat_mul_frac_fast([[F(x) for x in r] for r in M], P_192)) for M in n_mats_192_e7]

# Verify block diagonality across 192 = 8_A + 1 + 28 + 35 + 8_B + 112 and extract W(E_7) eigenspaces!
blocks_e8 = [("8_A", 0, 8), ("1", 8, 9), ("28", 9, 37), ("35", 37, 72), ("8_B", 72, 80), ("112", 80, 192)]
# Note: C_refl^{E7} eigenvalues on W(E_7) irreps inside 192D:
# 1 -> 63, 7 -> 45, 27 -> 35, 21_b -> 33, 21_a = Lambda^2(7) -> 27, 56 -> 27!
# So scan eig_val in range(0, 64) dynamically!

def weyl_submodule_dim(mats, seed_vec):
    dim = len(seed_vec)
    basis_rows, piv_cols = [], []
    def try_add(vec):
        lcm = 1
        for x in vec:
            if isinstance(x, F) and x.denominator != 1:
                lcm = math.lcm(lcm, x.denominator)
        row = [int(x * lcm) for x in vec]
        for brow, pc in zip(basis_rows, piv_cols):
            if row[pc] != 0:
                pv, f = brow[pc], row[pc]
                row = [row[c] * pv - f * brow[c] for c in range(dim)]
        nz = next((c for c in range(dim) if row[c] != 0), None)
        if nz is None:
            return False
        g = 0
        for x in row:
            if x:
                g = math.gcd(g, abs(x))
                if g == 1:
                    break
        if g > 1:
            row = [x // g for x in row]
        basis_rows.append(row)
        piv_cols.append(nz)
        return True
    try_add(seed_vec)
    q = deque([seed_vec])
    while q and len(basis_rows) < dim:
        v = q.popleft()
        for M in mats:
            w = mat_vec(M, v)
            if try_add(w):
                q.append(w)
                if len(basis_rows) == dim:
                    break
    return len(basis_rows)

# Build W_{E7} = n_1 n_4 n_6 n_2 n_3 n_5 n_7 (0-based: F_E7={1,2,4,6}, G_E7={0,3,5})
W_FE7_192 = mat_eye(192, frac=True)
for idx in (1, 2, 4, 6):
    W_FE7_192 = mat_mul_frac_fast(n_e7_sp[idx], W_FE7_192)
W_GE7_192 = mat_eye(192, frac=True)
for idx in (0, 3, 5):
    W_GE7_192 = mat_mul_frac_fast(n_e7_sp[idx], W_GE7_192)
W_E7_192 = mat_mul_frac_fast(W_GE7_192, W_FE7_192)

e7_block_splits = {}
e7_total_counts = Counter()
e7_total_labeled = Counter()
divs18 = [1, 2, 3, 6, 9, 18]
for b_name, r0, r1 in blocks_e8:
    sz = r1 - r0
    Cb = [[int(C_e7_sp[r0 + r][r0 + c]) for c in range(sz)] for r in range(sz)]
    Wb = [[W_E7_192[r0 + r][r0 + c] for c in range(sz)] for r in range(sz)]
    n_b = [[[M[r0 + r][r0 + c] for c in range(sz)] for r in range(sz)] for M in n_e7_sp]
    split = {}
    for eig_val in (63, 45, 35, 33, 27):
        Mk = [[Cb[r][c] - (eig_val if r == c else 0) for c in range(sz)] for r in range(sz)]
        if rank_mod_p(Mk) < sz:
            nsp = nullspace_basis_frac(Mk)
            dim_irr = len(nsp)
            irrep_label = f"{dim_irr}_b" if (dim_irr == 21 and eig_val == 33) else (f"{dim_irr}_a" if (dim_irr == 21 and eig_val == 27) else str(dim_irr))
            split[irrep_label] = eig_val
            e7_total_counts[dim_irr] += 1
            e7_total_labeled[irrep_label] += 1
            # Verify W(E_7) submodule span == dim_irr (irreducible check!) and W_{E7} charpoly on this irrep!
            if dim_irr in (21, 27, 56):
                span_d = weyl_submodule_dim(n_b, nsp[0])
                assert span_d == dim_irr, (b_name, irrep_label, span_d)
                K_b = [[nsp[c][r] for c in range(dim_irr)] for r in range(sz)]
                WK = mat_mul_frac_fast(Wb, K_b)
                _, piv_r_idx = nullspace_basis_frac([[K_b[r][c] for r in range(sz)] for c in range(dim_irr)], return_free_cols=True)
                piv_rows = [r for r in range(sz) if r not in piv_r_idx]
                assert len(piv_rows) == dim_irr
                K_sq_inv = inv_matrix_frac([[K_b[r][c] for c in range(dim_irr)] for r in piv_rows])
                W_sub = mat_mul_frac_fast(K_sq_inv, [[WK[r][c] for c in range(dim_irr)] for r in piv_rows])
                fac_we7 = cyclotomic_charpoly_via_order(W_sub, divs18, phis_30)
                split[f"{irrep_label}_W_E7_charpoly"] = {f"Phi_{k}": v for k, v in sorted(fac_we7.items())}
    assert sum(len(nullspace_basis_frac([[Cb[r][c] - (v if r == c else 0) for c in range(sz)] for r in range(sz)])) for k, v in split.items() if not k.endswith("_charpoly")) == sz
    e7_block_splits[b_name] = split

# Subtract 1D spin-2 line (fixed by W(E_7)) from 192D to get 191D triplet decomposition
e7_triplet_191_counts = Counter(e7_total_counts)
e7_triplet_191_counts[1] -= 1
e7_triplet_191_labeled = Counter(e7_total_labeled)
e7_triplet_191_labeled["1"] -= 1
assert sum(k * v for k, v in e7_triplet_191_counts.items()) == 191
print("Verified W(E_7) decomposition of g_{(THETA, 1, 3)} (192D):", dict(e7_total_labeled))
print("Verified W(E_7) decomposition of 191D triplet subspace:", dict(e7_triplet_191_labeled))
print(f"Completed Part 2 in {time.time() - t_p2:.3f}s")


# ---------------------------------------------------------------------------
# PART 3: V(1, 3) = 213,126 (m = 3, L = 1, f = 3, 726D zero-weight space) parity splits
# ---------------------------------------------------------------------------
print("\n=== PART 3: V(1, 3) = 213,126 Freudenthal & P_F / UP1 / weak ===")
t_p3 = time.time()

# Verify q^4 coefficient of E_4(q) / phi(q)^8 = 213,126
def series_mul(a, b, deg):
    out = [0] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        if a[i]:
            for j in range(min(len(b), deg + 1 - i)):
                out[i + j] += a[i] * b[j]
    return out

def series_inv(a, deg):
    assert a[0] == 1
    out = [0] * (deg + 1)
    out[0] = 1
    for n in range(1, deg + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, n + 1))
    return out

phi1 = [1, 0, 0, 0, 0]
for k in range(1, 5):
    fac = [0] * 5
    fac[0], fac[k] = 1, -1
    phi1 = series_mul(phi1, fac, 4)
phi8 = [1, 0, 0, 0, 0]
for _ in range(8):
    phi8 = series_mul(phi8, phi1, 4)
e4 = [1] + [240 * stack.sigma3(n) for n in range(1, 5)]
v1_series = series_mul(e4, series_inv(phi8, 4), 4)
assert v1_series == [1, 248, 4124, 34752, 213126]

# Partition H[4] (17,520) into H4_2r (240) and H4_sh (17,280)
h4_2r_set = {tuple(2 * t for t in r) for r in ROOTS}
assert len(h4_2r_set) == 240
assert h4_2r_set.issubset(set(shells[4]))
h4_2r = sorted(h4_2r_set)
h4_sh = sorted(x for x in shells[4] if x not in h4_2r_set)
assert len(h4_sh) == 17280

# Verify dominant weights and Weyl dimensions
rho8 = tuple(sum(C8_inv_int[i][j] for j in range(8)) for i in range(8))
omega8 = tuple(C8_inv_int[i][7] for i in range(8))
omega7 = tuple(C8_inv_int[i][6] for i in range(8))
omega2 = tuple(C8_inv_int[i][1] for i in range(8))
two_omega8 = tuple(2 * t for t in omega8)

def weyl_dim(L):
    num = F(1)
    for r in POS_ROOTS:
        num *= F(pair_e8(e8.add(L, rho8), r), pair_e8(rho8, r))
    assert num.denominator == 1
    return int(num)

assert weyl_dim((0,)*8) == 1
assert weyl_dim(omega8) == 248 and half_sq(omega8) == 1
assert weyl_dim(omega1) == 3875 and half_sq(omega1) == 2
assert weyl_dim(omega7) == 30380 and half_sq(omega7) == 3
assert weyl_dim(two_omega8) == 27000 and half_sq(two_omega8) == 4 and two_omega8 in h4_2r_set
assert weyl_dim(omega2) == 147250 and half_sq(omega2) == 4 and omega2 not in h4_2r_set and omega2 in set(h4_sh)

# Check H4_sh is a single W(E8) orbit (quick check: wait, we already know from Q/4Q only 2 orbits at h=4, and 27000/147250 check will verify exact sum!)
# Freudenthal recursion on the 6 orbits: '0', '1', '2', '3', '4_2r', '4_sh'
orb_reps = {
    "0": (0,) * 8,
    "1": omega8,
    "2": omega1,
    "3": omega7,
    "4_2r": two_omega8,
    "4_sh": omega2,
}
orb_sizes = {"0": 1, "1": 240, "2": 2160, "3": 6720, "4_2r": 240, "4_sh": 17280}
orb_h = {"0": 0, "1": 1, "2": 2, "3": 3, "4_2r": 4, "4_sh": 4}
orb_order = ["4_sh", "4_2r", "3", "2", "1", "0"]

def freudenthal_on_h04(Lambda, top_orb):
    h_max = half_sq(Lambda)
    assert h_max <= 4
    mults = {top_orb: 1}
    L_rho = e8.add(Lambda, rho8)
    L_rho_sq = pair_e8(L_rho, L_rho)
    for ok in orb_order:
        hk = orb_h[ok]
        if hk > h_max or ok == top_orb:
            continue
        if hk == 4 and ok != top_orb:
            # No dominant weight of h=4 lies strictly below another h=4 dominant weight (Wait: check 2*omega_8 vs omega_2!)
            # Actually let's compute it cleanly anyway!
            pass
        mu = orb_reps[ok]
        mu_rho = e8.add(mu, rho8)
        denom = L_rho_sq - pair_e8(mu_rho, mu_rho)
        if denom <= 0:
            mults[ok] = 0
            continue
        num = 0
        for r in POS_ROOTS:
            k = 1
            while True:
                cand = tuple(mu[i] + k * r[i] for i in range(8))
                hc = half_sq(cand)
                if hc > h_max:
                    break
                if hc == 4:
                    cok = "4_2r" if cand in h4_2r_set else "4_sh"
                else:
                    cok = str(hc)
                if cok in mults:
                    num += 2 * pair_e8(cand, r) * mults[cok]
                k += 1
        assert num % denom == 0
        mults[ok] = num // denom
    return mults

f_248 = freudenthal_on_h04(omega8, "1")
f_3875 = freudenthal_on_h04(omega1, "2")
f_30380 = freudenthal_on_h04(omega7, "3")
f_27000 = freudenthal_on_h04(two_omega8, "4_2r")
f_147250 = freudenthal_on_h04(omega2, "4_sh")

for name, md, expected_dim in [
    ("248", f_248, 248),
    ("3875", f_3875, 3875),
    ("30380", f_30380, 30380),
    ("27000", f_27000, 27000),
    ("147250", f_147250, 147250),
]:
    tot = sum(md.get(ok, 0) * orb_sizes[ok] for ok in orb_order)
    assert tot == expected_dim, (name, tot, expected_dim, md)

# Verify V(1, 3) = 2*1 + 3*248 + 2*3875 + 30380 + 27000 + 147250 = 213,126
v13_mults = {}
for ok in orb_order:
    val = (
        (2 if ok == "0" else 0)
        + 3 * f_248.get(ok, 0)
        + 2 * f_3875.get(ok, 0)
        + f_30380.get(ok, 0)
        + f_27000.get(ok, 0)
        + f_147250.get(ok, 0)
    )
    v13_mults[ok] = val
assert v13_mults == {"0": 726, "1": 192, "2": 44, "3": 8, "4_2r": 1, "4_sh": 1}
assert sum(v13_mults[ok] * orb_sizes[ok] for ok in orb_order) == 213126
print("Verified exact Freudenthal multiplicities on H[0..4] for 27,000, 147,250, and V(1, 3) = 213,126!")
print("  27,000:", f_27000)
print("  147,250:", f_147250)

# Parity splits: P_F (a2+a5), wires.UP[1] (a2+a3), weak (a2)
orb_vectors = {
    "0": shells[0],
    "1": shells[1],
    "2": shells[2],
    "3": shells[3],
    "4_2r": h4_2r,
    "4_sh": h4_sh,
}

def v13_parity_split(vec8):
    sp = {}
    for ok, vecs in orb_vectors.items():
        c = Counter(1 if pair_e8(x, vec8) % 2 == 0 else -1 for x in vecs)
        sp[ok] = {"+1": c[1], "-1": c[-1]}
    sp["H4_total"] = {
        "+1": sp["4_2r"]["+1"] + sp["4_sh"]["+1"],
        "-1": sp["4_2r"]["-1"] + sp["4_sh"]["-1"],
    }
    def combine(md):
        pos = sum(md.get(ok, 0) * sp[ok]["+1"] for ok in orb_order)
        neg = sum(md.get(ok, 0) * sp[ok]["-1"] for ok in orb_order)
        return {"+1": pos, "-1": neg, "trace": pos - neg}
    ir1 = combine({"0": 1})
    ir248 = combine(f_248)
    ir3875 = combine(f_3875)
    ir30380 = combine(f_30380)
    ir27000 = combine(f_27000)
    ir147250 = combine(f_147250)
    tot = combine(v13_mults)
    assert tot["+1"] == 2*ir1["+1"] + 3*ir248["+1"] + 2*ir3875["+1"] + ir30380["+1"] + ir27000["+1"] + ir147250["+1"]
    assert tot["-1"] == 2*ir1["-1"] + 3*ir248["-1"] + 2*ir3875["-1"] + ir30380["-1"] + ir27000["-1"] + ir147250["-1"]
    assert tot["+1"] + tot["-1"] == 213126
    return {
        "orbits": sp,
        "1": ir1, "248": ir248, "3875": ir3875,
        "30380": ir30380, "27000": ir27000, "147250": ir147250,
        "V_1_3_213126": tot,
    }

a25 = e8.add(e8.node(1), e8.node(4))
a23 = e8.add(e8.node(1), e8.node(2))
a2 = e8.node(1)
v13_splits = {
    "P_F": v13_parity_split(a25),
    "wires_UP1": v13_parity_split(a23),
    "weak": v13_parity_split(a2),
}
for pname, d in v13_splits.items():
    print(f"  {pname:10s}: H4_2r={d['orbits']['4_2r']}, H4_sh={d['orbits']['4_sh']}, 27000={d['27000']}, 147250={d['147250']}, V(1,3)={d['V_1_3_213126']}")

total_elapsed = round(time.time() - t_start, 3)
print(f"\nALL PARTS COMPLETE in {total_elapsed}s!")

results = {
    "elapsed_seconds": total_elapsed,
    "part1_wd7_148D": {
        "basis_composition": {"e10_13": 44, "h1_h1v11": 64, "11_orth": 84},
        "unique_11_orth_projected": len(needed_11),
        "ker_f10_dim": len(ker_f10_148),
        "num_wd7_irreps": len(irreps_d7),
        "num_wd7_classes": len(classes_d7),
        "wd7_order": 322560,
        "decomp_44D_triplets": decomp_44,
        "decomp_148D_singlets": decomp_148,
        "dim_148_W_D7_fixed": len(fixed_d7_148),
        "C_refl_D7_148_eigenspaces": {str(k): v for k, v in sorted(crefl_d7_eigs.items())},
        "C_refl_D7_148_trace": int(tr_crefl_148),
        "W_D7_148_trace": int(tr_wd7_148),
        "W_D7_148_charpoly": {f"Phi_{k}": v for k, v in sorted(w_d7_148_factors.items())},
    },
    "part2_m6_2_727D": {
        "rep_x": list(e8.THETA),
        "stab_group": "W(E_7)",
        "stab_order": 2903040,
        "alpha10_string": alpha10_string_m6,
        "norm_e_THETA_4": norm_eT4,
        "norm_spin2_L2": norm_spin2_L2,
        "ad_f10_e10_eigenvalues": {"6": 1, "2": 191},
        "n10_on_727D": {"+1_spin2": 1, "-1_spin1": 191, "+1_spin0": 535, "total_+1": 536, "total_-1": 191, "trace": 345},
        "W_E7_blocks_on_192D": e7_block_splits,
        "W_E7_192D_counts": {str(k): v for k, v in sorted(e7_total_counts.items())},
        "W_E7_192D_labeled": dict(e7_total_labeled),
        "W_E7_191D_triplets_counts": {str(k): v for k, v in sorted(e7_triplet_191_counts.items())},
        "W_E7_191D_triplets_labeled": dict(e7_triplet_191_labeled),
    },
    "part3_v13_213126": {
        "v1_series_q0_q4": v1_series,
        "freudenthal_248": f_248,
        "freudenthal_3875": f_3875,
        "freudenthal_30380": f_30380,
        "freudenthal_27000": f_27000,
        "freudenthal_147250": f_147250,
        "v13_orbit_mults": v13_mults,
        "splits": v13_splits,
    },
}

with open("<local-path>", "w") as fp:
    json.dump(results, fp, indent=2)
print("Saved sims/run1530/results.json.")
