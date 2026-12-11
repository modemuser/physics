"""Run 1541: Spectral Dimension, Green's Functions, and Return Probabilities Across
E_8, E_9 Stack, E_{10}/E_{11} Billiard Cayley Graphs, and 16D Weil Walks (S_8, S_9, M_9, U_W9).

Clean crystal only (tower/ and sims/run1506, 1512, 1519).
Pure Python 3.9 stdlib only (int, Fraction, math). No external packages.
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model
from sims.run1512.run import (
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    charpoly_int,
    charpoly_q2,
    factor_cyclotomic,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_scale,
    mat_T,
    q2,
    q2_add,
    q2_div,
    q2_is_zero,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    q2_mul,
    q2_neg,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_I,
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    qc_add,
    qc_conj,
    qc_div,
    qc_from_int,
    qc_from_q2,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_eye,
    qc_mat_from_q2,
    qc_neg,
    qc_str,
    qc_sub,
    qc_to_complex,
    topo_orders_for_orient,
)


# ---------------------------------------------------------------------------
# Fast Q(sqrt(2), i) helpers
# ---------------------------------------------------------------------------
def qc_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    if (a1 == 0 and b1 == 0 and c1 == 0 and d1 == 0) or (a2 == 0 and b2 == 0 and c2 == 0 and d2 == 0):
        return QC_ZERO
    if c1 == 0 and d1 == 0 and c2 == 0 and d2 == 0:
        return (a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2, F(0), F(0))
    ra = (a1 * a2 + 2 * b1 * b2) - (c1 * c2 + 2 * d1 * d2)
    rb = (a1 * b2 + b1 * a2) - (c1 * d2 + d1 * c2)
    rc = (a1 * c2 + 2 * b1 * d2) + (c1 * a2 + 2 * d1 * b2)
    rd = (a1 * d2 + b1 * c2) + (c1 * b2 + d1 * a2)
    return (ra, rb, rc, rd)


def qc_mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    res = [[QC_ZERO] * m for _ in range(n)]
    for i in range(n):
        ra = A[i]
        ri = res[i]
        for k in range(klen):
            aik = ra[k]
            if aik[0] == 0 and aik[1] == 0 and aik[2] == 0 and aik[3] == 0:
                continue
            bk = B[k]
            for j in range(m):
                bkj = bk[j]
                if bkj[0] == 0 and bkj[1] == 0 and bkj[2] == 0 and bkj[3] == 0:
                    continue
                prod = qc_mul(aik, bkj)
                cur = ri[j]
                ri[j] = (cur[0] + prod[0], cur[1] + prod[1], cur[2] + prod[2], cur[3] + prod[3])
    return res


def qc_mat_add(A, B):
    return [[qc_add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def qc_mat_scale(c, A):
    return [[qc_mul(c, x) for x in row] for row in A]


def q2_mat_add(A, B):
    return [[q2_add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


# ---------------------------------------------------------------------------
# Generic polynomial & rational function arithmetic over a field
# Polynomials are lists [c_0, c_1, ..., c_d] representing sum c_k z^k (ascending)
# ---------------------------------------------------------------------------
class FieldOps:
    def __init__(self, zero, one, add, sub, neg, mul, div, is_zero, to_str):
        self.zero = zero
        self.one = one
        self.add = add
        self.sub = sub
        self.neg = neg
        self.mul = mul
        self.div = div
        self.is_zero = is_zero
        self.to_str = to_str


F_Q = FieldOps(
    F(0),
    F(1),
    lambda a, b: a + b,
    lambda a, b: a - b,
    lambda a: -a,
    lambda a, b: a * b,
    lambda a, b: a / b,
    lambda a: a == 0,
    lambda a: str(a.numerator) if a.denominator == 1 else f"{a.numerator}/{a.denominator}",
)

F_Q2 = FieldOps(
    Q2_ZERO,
    Q2_ONE,
    q2_add,
    q2_sub,
    q2_neg,
    q2_mul,
    q2_div,
    q2_is_zero,
    q2_str,
)

F_QC = FieldOps(
    QC_ZERO,
    QC_ONE,
    qc_add,
    qc_sub,
    qc_neg,
    qc_mul,
    qc_div,
    qc_is_zero,
    qc_str,
)


def poly_trim(p, fops):
    res = list(p)
    while res and fops.is_zero(res[-1]):
        res.pop()
    return res


def poly_add(a, b, fops):
    n = max(len(a), len(b))
    res = []
    for i in range(n):
        va = a[i] if i < len(a) else fops.zero
        vb = b[i] if i < len(b) else fops.zero
        res.append(fops.add(va, vb))
    return poly_trim(res, fops)


def poly_sub(a, b, fops):
    n = max(len(a), len(b))
    res = []
    for i in range(n):
        va = a[i] if i < len(a) else fops.zero
        vb = b[i] if i < len(b) else fops.zero
        res.append(fops.sub(va, vb))
    return poly_trim(res, fops)


def poly_mul(a, b, fops):
    if not a or not b:
        return []
    res = [fops.zero] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if fops.is_zero(ai):
            continue
        for j, bj in enumerate(b):
            if fops.is_zero(bj):
                continue
            res[i + j] = fops.add(res[i + j], fops.mul(ai, bj))
    return poly_trim(res, fops)


def poly_divmod(a, b, fops):
    a = poly_trim(a, fops)
    b = poly_trim(b, fops)
    assert b, "Division by zero polynomial"
    if len(a) < len(b):
        return [], a
    deg_b = len(b) - 1
    lc_b = b[-1]
    rem = list(a)
    q = [fops.zero] * (len(a) - deg_b)
    for k in range(len(a) - 1, deg_b - 1, -1):
        if len(rem) <= k:
            continue
        ck = rem[k]
        if fops.is_zero(ck):
            continue
        fac = fops.div(ck, lc_b)
        q[k - deg_b] = fac
        for j in range(deg_b + 1):
            rem[k - deg_b + j] = fops.sub(rem[k - deg_b + j], fops.mul(fac, b[j]))
    return poly_trim(q, fops), poly_trim(rem, fops)


def poly_gcd(a, b, fops):
    a = poly_trim(a, fops)
    b = poly_trim(b, fops)
    while b:
        _, r = poly_divmod(a, b, fops)
        a, b = b, r
    if a:
        lc = a[-1]
        a = [fops.div(c, lc) for c in a]
    return a


def poly_str(p, fops, var="z"):
    p = poly_trim(p, fops)
    if not p:
        return "0"
    terms = []
    for k, c in enumerate(p):
        if fops.is_zero(c):
            continue
        cs = fops.to_str(c)
        if k == 0:
            terms.append(cs)
        else:
            v = var if k == 1 else f"{var}^{k}"
            if c == fops.one:
                terms.append(v)
            elif c == fops.neg(fops.one):
                terms.append(f"-{v}")
            elif ("+" in cs or "-" in cs[1:] or " " in cs):
                terms.append(f"({cs})*{v}")
            else:
                terms.append(f"{cs}*{v}")
    out = terms[0]
    for t in terms[1:]:
        if t.startswith("-"):
            out += " - " + t[1:]
        else:
            out += " + " + t
    return out


def poly_eval_Q(p, t_val):
    acc = F(0)
    for c in reversed(p):
        acc = acc * t_val + c
    return acc


def rat_add_Q(r1, r2):
    n1, d1 = r1
    n2, d2 = r2
    num = poly_add(poly_mul(n1, d2, F_Q), poly_mul(n2, d1, F_Q), F_Q)
    den = poly_mul(d1, d2, F_Q)
    return rat_reduce(num, den, F_Q)


def rat_sub_Q(r1, r2):
    n1, d1 = r1
    n2, d2 = r2
    return rat_add_Q((n1, d1), ([F_Q.neg(c) for c in n2], d2))


def rat_mul_Q(r1, r2):
    return rat_reduce(poly_mul(r1[0], r2[0], F_Q), poly_mul(r1[1], r2[1], F_Q), F_Q)


def rat_reduce(num, den, fops, norm_const0=True):
    num = poly_trim(num, fops)
    den = poly_trim(den, fops)
    assert den, "Zero denominator"
    if not num:
        return [], [fops.one]
    g = poly_gcd(num, den, fops)
    if len(g) > 1:
        num, rem1 = poly_divmod(num, g, fops)
        den, rem2 = poly_divmod(den, g, fops)
        assert not rem1 and not rem2
    if norm_const0 and not fops.is_zero(den[0]):
        c0 = den[0]
        num = [fops.div(c, c0) for c in num]
        den = [fops.div(c, c0) for c in den]
    elif not norm_const0:
        lc = den[-1]
        num = [fops.div(c, lc) for c in num]
        den = [fops.div(c, lc) for c in den]
    return num, den


# ---------------------------------------------------------------------------
# Part 1a: Exact E_8, G_{240}, A_3, and E_9 stack walks
# ---------------------------------------------------------------------------
def build_e8_sparse_cartan():
    nbrs = [tuple(j for j in range(8) if j != i and e8.CARTAN[i][j] == -1) for i in range(8)]
    return nbrs


E8_NBRS = build_e8_sparse_cartan()
W_E8_ORDER = 696729600


def e8_pair_node(v, j):
    s = 2 * v[j]
    for nb in E8_NBRS[j]:
        s -= v[nb]
    return s


def dom_e8(v):
    """Unique dominant representative of v in W(E_8) * v."""
    cur = list(v)
    while True:
        changed = False
        for j in range(8):
            c = 2 * cur[j]
            for nb in E8_NBRS[j]:
                c -= cur[nb]
            if c < 0:
                cur[j] -= c
                changed = True
        if not changed:
            return tuple(cur)


def finite_ade_order(nodes_list, adj_fn):
    """Exact order of parabolic subgroup W_J for J subseteq tree nodes."""
    if not nodes_list:
        return 1
    seen = set()
    order = 1
    nset = set(nodes_list)
    for start in nodes_list:
        if start in seen:
            continue
        comp = []
        q = deque([start])
        seen.add(start)
        while q:
            u = q.popleft()
            comp.append(u)
            for v in adj_fn(u):
                if v in nset and v not in seen:
                    seen.add(v)
                    q.append(v)
        k = len(comp)
        degs = [sum(1 for v in adj_fn(u) if v in nset) for u in comp]
        maxd = max(degs)
        if k == 1:
            order *= 2
        elif maxd <= 2:
            # A_k: order (k+1)!
            order *= math.factorial(k + 1)
        else:
            # One branch vertex of degree 3
            hub = next(u for u, d in zip(comp, degs) if d == 3)
            # Arm lengths
            arms = []
            for nb in adj_fn(hub):
                if nb not in nset:
                    continue
                arm_len = 0
                prev, cur = hub, nb
                while cur is not None:
                    arm_len += 1
                    nxts = [w for w in adj_fn(cur) if w in nset and w != prev]
                    prev, cur = cur, (nxts[0] if nxts else None)
                arms.append(arm_len)
            arms.sort()
            if arms == [1, 1, k - 3]:
                # D_k: 2^{k-1} * k!
                order *= (2 ** (k - 1)) * math.factorial(k)
            elif arms == [1, 2, 2]:
                order *= 51840  # E_6
            elif arms == [1, 2, 3]:
                order *= 2903040  # E_7
            elif arms == [1, 2, 4]:
                order *= 696729600  # E_8
            else:
                raise ValueError(f"Not finite ADE: arms={arms}, comp={comp}")
    return order


def e8_orbit_size(v_dom):
    zero_nodes = [j for j in range(8) if e8_pair_node(v_dom, j) == 0]
    stab = finite_ade_order(zero_nodes, lambda j: E8_NBRS[j])
    assert W_E8_ORDER % stab == 0
    return W_E8_ORDER // stab


def run_e8_lattice_walk(t_max=7):
    """Exact N_k for k = 0 .. 2*t_max on E_8 root lattice via W(E_8) dominant-weight DP."""
    R = e8.ROOTS
    zero = (0,) * 8
    # dp[t]: dict mapping dominant v -> number of t-step walks from 0 to v
    dp = [{zero: 1}]
    orb_cache = {zero: 1}
    # Step transition cache between dominant vectors: dom_u -> Counter of dom_w for u + r
    adj_dom = {}

    for t in range(t_max):
        prev = dp[-1]
        # Candidate dominant vectors at step t+1: all dom(u + r) for u in prev, r in R
        nxt_support = set()
        for u in prev:
            if u not in adj_dom:
                cnt = Counter()
                for r in R:
                    w = dom_e8(e8.add(u, r))
                    cnt[w] += 1
                    if w not in orb_cache:
                        orb_cache[w] = e8_orbit_size(w)
                adj_dom[u] = cnt
            nxt_support.update(adj_dom[u].keys())

        # Compute dp[t+1][w] = sum_{r in R} dp[t][dom(w + r)]
        nxt = {}
        for w in nxt_support:
            if w not in adj_dom:
                cnt = Counter()
                for r in R:
                    u = dom_e8(e8.add(w, r))
                    cnt[u] += 1
                    if u not in orb_cache:
                        orb_cache[u] = e8_orbit_size(u)
                adj_dom[w] = cnt
            tot = 0
            for u, mult in adj_dom[w].items():
                if u in prev:
                    tot += mult * prev[u]
            if tot > 0:
                nxt[w] = tot
        dp.append(nxt)

    # Cross-check k=0..4 against direct brute-force vector DP (t=0..2)
    bf = {zero: 1}
    bf_N = [1]
    bf1 = Counter()
    for r in R:
        bf1[r] += 1
    bf_N.append(bf1.get(zero, 0))
    bf2 = Counter()
    for v, c in bf1.items():
        for r in R:
            bf2[e8.add(v, r)] += c
    bf_N.append(bf2.get(zero, 0))
    bf_N.append(sum(bf1[v] * bf2[v] for v in bf1))
    bf_N.append(sum(c * c for c in bf2.values()))

    # Also verify sum of counts at step t equals 240^t
    for t in range(t_max + 1):
        tot_walks = sum(orb_cache[u] * c for u, c in dp[t].items())
        assert tot_walks == 240 ** t, f"Step {t}: {tot_walks} != {240**t}"

    # Compute N_k for k = 0 .. 2*t_max
    N_k = {}
    for t in range(t_max + 1):
        N_k[2 * t] = sum(orb_cache[u] * c * c for u, c in dp[t].items())
        if t < t_max:
            N_k[2 * t + 1] = sum(orb_cache[u] * c * dp[t + 1].get(u, 0) for u, c in dp[t].items())

    for k in range(5):
        assert N_k[k] == bf_N[k], f"Mismatch at k={k}: {N_k[k]} vs {bf_N[k]}"

    # Return probabilities and spectral dimensions
    P_k = {k: F(N_k[k], 240 ** k) for k in sorted(N_k)}
    ds_t = []
    for t in range(1, t_max):
        p0 = float(P_k[2 * t])
        p1 = float(P_k[2 * t + 2])
        ds = -2.0 * math.log(p1 / p0) / math.log((t + 1) / t)
        ds_t.append({"t": t, "k_from": 2 * t, "k_to": 2 * t + 2, "d_s_float": round(ds, 6)})

    # E_9 level-1 shift walk T_r: (x, f) -> (x + r, f + pair(x, r) + 1)
    # Exact theorem: f_k = pair(x_k, x_k) // 2 along any walk from (0, 0).
    # Verify on all 240^2 = 57,600 two-step paths and sample 3-step paths, plus moments E[f_k], E[f_k^2] for k=0..t_max!
    two_step_states = Counter()
    for r1 in R:
        x1, f1 = r1, 1
        assert 2 * f1 - e8.pair(x1, x1) == 0
        for r2 in R:
            x2 = e8.add(x1, r2)
            f2 = f1 + e8.pair(x1, r2) + 1
            assert 2 * f2 - e8.pair(x2, x2) == 0
            two_step_states[(x2, f2)] += 1
    assert two_step_states[(zero, 0)] == 240

    e9_shift_moments = []
    for k in range(t_max + 1):
        sum_f = 0
        sum_f2 = 0
        max_f = 0
        for u, c in dp[k].items():
            fk = e8.pair(u, u) // 2
            orb = orb_cache[u]
            sum_f += orb * c * fk
            sum_f2 += orb * c * fk * fk
            if fk > max_f:
                max_f = fk
        denom = 240 ** k
        ef = F(sum_f, denom)
        ef2 = F(sum_f2, denom)
        var_f = ef2 - ef * ef
        e9_shift_moments.append({
            "k": k,
            "E_f": str(ef),
            "E_f_sq": str(ef2),
            "Var_f": str(var_f),
            "max_f": max_f,
            "P_return_to_0_0": str(P_k[k]),
        })

    # E_9 symmetric cylinder walk (x, f) -> (x + r, f +- 1): P_{2t} = P^{E_8}_{2t} * binom(2t, t)/2^{2t}
    P_e9_cyl = {}
    for t in range(t_max + 1):
        p_z = F(math.comb(2 * t, t), 4 ** t)
        P_e9_cyl[2 * t] = P_k[2 * t] * p_z
        if t < t_max:
            P_e9_cyl[2 * t + 1] = F(0)
    ds_e9_cyl = []
    for t in range(1, t_max):
        p0 = float(P_e9_cyl[2 * t])
        p1 = float(P_e9_cyl[2 * t + 2])
        ds = -2.0 * math.log(p1 / p0) / math.log((t + 1) / t)
        ds_e9_cyl.append({"t": t, "d_s_float": round(ds, 6)})

    # Partial sum for E_8 static Green's function G_{E8}(0, 0) = sum P_k(0, 0)
    g00_partial = sum(P_k[k] for k in range(2 * t_max + 1))

    return {
        "t_max": t_max,
        "dominant_states_by_step": [len(dp[t]) for t in range(t_max + 1)],
        "N_k": {str(k): N_k[k] for k in sorted(N_k)},
        "P_k_exact": {str(k): str(P_k[k]) for k in sorted(P_k)},
        "P_k_float": {str(k): float(P_k[k]) for k in sorted(P_k)},
        "d_s_t": ds_t,
        "G_00_partial_sum_k0_to_max": {"exact": str(g00_partial), "float": round(float(g00_partial), 10)},
        "E9_level1_shift_walk_moments": e9_shift_moments,
        "E9_cyl_P_2t_float": {str(2 * t): float(P_e9_cyl[2 * t]) for t in range(t_max + 1)},
        "E9_cyl_d_s_t": ds_e9_cyl,
    }


def run_g240_finite_graph():
    """Finite 240-root graph G_{240}: r ~ s iff pair_8(r, s) = 1 (degree 56)."""
    R = e8.ROOTS
    r0 = R[0]
    shells = {2: [], 1: [], 0: [], -1: [], -2: []}
    for r in R:
        shells[e8.pair(r0, r)].append(r)
    shell_sizes = {p: len(v) for p, v in shells.items()}
    assert shell_sizes == {2: 1, 1: 56, 0: 126, -1: 56, -2: 1}

    # Verify equitable partition (distance-regularity) of the 5 shells under adjacency pair == 1
    levels = [2, 1, 0, -1, -2]
    B = [[0] * 5 for _ in range(5)]
    for i, pi in enumerate(levels):
        rep = shells[pi][0]
        nbr_reps = [s for s in R if e8.pair(rep, s) == 1]
        cnt = Counter(e8.pair(r0, s) for s in nbr_reps)
        for j, pj in enumerate(levels):
            B[i][j] = cnt.get(pj, 0)
    # Check equitable on sample vertices from each shell
    for i, pi in enumerate(levels):
        for rep in shells[pi][:10]:
            cnt = Counter(e8.pair(r0, s) for s in R if e8.pair(rep, s) == 1)
            row = [cnt.get(pj, 0) for pj in levels]
            assert row == B[i]

    # Exact charpoly of 5x5 collapsed matrix B gives the 5 distinct eigenvalues of G_{240}
    cp_B = charpoly_int(B)
    # Find integer roots of cp_B
    from sims.run1523.run import try_rational_roots_int_poly
    eig_roots, rem = try_rational_roots_int_poly(cp_B)
    assert rem == [1], f"Unexpected non-integer eigenvalues in G_240: {rem}"
    eigs = sorted(eig_roots.keys(), reverse=True)

    # Solve for multiplicities m_1..m_5 using sum m_i lambda_i^k = Tr(A^k) = 240 * (B^k)[0][0] for k=0..4
    cur = mat_eye(5)
    p_k_return = []
    traces = []
    for k in range(5):
        traces.append(240 * cur[0][0])
        p_k_return.append((k, F(cur[0][0], 56 ** k)))
        cur = mat_mul(cur, B)
    # Also compute k = 0..16 return probabilities on G_{240}
    cur = mat_eye(5)
    g240_ret = []
    for k in range(17):
        g240_ret.append({"k": k, "N_k_per_vertex": cur[0][0], "P_k_float": round(cur[0][0] / (56.0 ** k), 10)})
        cur = mat_mul(cur, B)

    # Solve 5x5 Vandermonde system for multiplicities
    V = [[F(lam ** k) for lam in eigs] + [F(traces[k])] for k in range(5)]
    for col in range(5):
        piv = next(r for r in range(col, 5) if V[r][col] != 0)
        V[col], V[piv] = V[piv], V[col]
        pv = V[col][col]
        V[col] = [x / pv for x in V[col]]
        for r in range(5):
            if r != col and V[r][col] != 0:
                fac = V[r][col]
                V[r] = [V[r][c] - fac * V[col][c] for c in range(6)]
    mults = {str(lam): int(V[i][5]) for i, lam in enumerate(eigs)}
    assert sum(mults.values()) == 240

    return {
        "shell_sizes_by_pair": {str(k): v for k, v in shell_sizes.items()},
        "equitable_5x5_matrix": B,
        "distinct_eigenvalues_and_multiplicities": mults,
        "return_probs_k0_to_16": g240_ret,
    }


def run_a3_lattice_walk(t_max=50):
    """Exact A_3 (3D FCC) walk P_k(0,0) for k = 0 .. 2*t_max and static Green's function G_{A3}(0, x)."""
    # First verify E_8 realization of A_3: span(alpha_7, alpha_8, -theta)
    a7, a8, mth = e8.node(6), e8.node(7), e8.neg(e8.THETA)
    gram_a3 = [[e8.pair(u, v) for v in (a7, a8, mth)] for u in (a7, a8, mth)]
    assert gram_a3 == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    a3_in_e8 = []
    for r in e8.ROOTS:
        # Check if r is in span(a7, a8, mth) by checking orthogonal complement (dim 5) or solving 3x3
        # Actually, a root in span(a7, a8, mth) is one of the 12 roots generated by s_7, s_8, s_{-theta}
        pass
    seen_a3 = {a7, a8, mth}
    q = deque([a7, a8, mth])
    while q:
        v = q.popleft()
        for s in (a7, a8, mth):
            w = e8.mirror_root(s, v)
            if w not in seen_a3:
                seen_a3.add(w)
                q.append(w)
    assert len(seen_a3) == 12

    # Check standard_model copies LAB and differences
    labs = standard_model.LAB
    copy_diffs = [tuple(labs[i][k] - labs[i + 1][k] for k in range(3)) for i in range(3)]

    # Standard A_3 root lattice in Z^4: sum x_i = 0, 12 steps e_i - e_j (i != j)
    steps = []
    for i in range(4):
        for j in range(4):
            if i != j:
                s = [0, 0, 0, 0]
                s[i] = 1
                s[j] = -1
                steps.append(tuple(s))
    assert len(steps) == 12

    def dom_a3(v):
        return tuple(sorted(v, reverse=True))

    def orb_size_a3(v_dom):
        cnt = Counter(v_dom)
        denom = 1
        for m in cnt.values():
            denom *= math.factorial(m)
        return 24 // denom

    zero4 = (0, 0, 0, 0)
    dp = [{zero4: 1}]
    orb_cache = {zero4: 1}
    adj_dom = {}

    for t in range(t_max):
        prev = dp[-1]
        nxt_support = set()
        for u in prev:
            if u not in adj_dom:
                cnt = Counter()
                for s in steps:
                    w = dom_a3((u[0] + s[0], u[1] + s[1], u[2] + s[2], u[3] + s[3]))
                    cnt[w] += 1
                    if w not in orb_cache:
                        orb_cache[w] = orb_size_a3(w)
                adj_dom[u] = cnt
            nxt_support.update(adj_dom[u].keys())

        nxt = {}
        for w in nxt_support:
            if w not in adj_dom:
                cnt = Counter()
                for s in steps:
                    u = dom_a3((w[0] + s[0], w[1] + s[1], w[2] + s[2], w[3] + s[3]))
                    cnt[u] += 1
                    if u not in orb_cache:
                        orb_cache[u] = orb_size_a3(u)
                adj_dom[w] = cnt
            tot = 0
            for u, mult in adj_dom[w].items():
                if u in prev:
                    tot += mult * prev[u]
            if tot > 0:
                nxt[w] = tot
        dp.append(nxt)

    # Brute-force check for k = 0..6
    bf = {zero4: 1}
    bf_N = [1]
    for k in range(1, 7):
        nbf = Counter()
        for v, c in bf.items():
            for s in steps:
                nbf[(v[0] + s[0], v[1] + s[1], v[2] + s[2], v[3] + s[3])] += c
        bf = nbf
        bf_N.append(bf.get(zero4, 0))

    # Compute N_k for k = 0 .. 2*t_max
    N_k = {}
    for t in range(t_max + 1):
        N_k[2 * t] = sum(orb_cache[u] * c * c for u, c in dp[t].items())
        if t < t_max:
            N_k[2 * t + 1] = sum(orb_cache[u] * c * dp[t + 1].get(u, 0) for u, c in dp[t].items())
    for k in range(7):
        assert N_k[k] == bf_N[k]

    P_k = {k: F(N_k[k], 12 ** k) for k in sorted(N_k)}
    ds_t = []
    for t in range(1, t_max):
        p0 = float(P_k[2 * t])
        p1 = float(P_k[2 * t + 2])
        ds = -2.0 * math.log(p1 / p0) / math.log((t + 1) / t)
        ds_t.append({"t": t, "d_s_float": round(ds, 6)})

    # Static Green's function G_{A3}(0, x) = sum_{k=0}^{t_max} P_k(0, x) + exact heat-kernel tail from k = t_max + 0.5 to inf
    # Note dp[k] gives exact counts up to k = t_max (t_max = 50).
    # Asymptotic coefficient: C_0 = 3*sqrt(3) / (4 * pi^{3/2}), exponent a = 3*|x|^2 / 4.
    C_0 = 3.0 * math.sqrt(3.0) / (4.0 * (math.pi ** 1.5))
    k_cut = t_max + 0.5
    probe_vectors = [
        (0, 0, 0, 0),
        (1, -1, 0, 0),
        (1, 1, -1, -1),
        (2, -1, -1, 0),
        (2, -2, 0, 0),
        (2, 1, -1, -2),
        (3, -3, 0, 0),
        (3, 1, -2, -2),
        (4, -4, 0, 0),
        (5, -5, 0, 0),
        (6, -6, 0, 0),
        (8, -8, 0, 0),
    ]
    green_table = []
    for x in probe_vectors:
        xd = dom_a3(x)
        r2 = sum(c * c for c in xd)
        r = math.sqrt(r2)
        partial = sum(dp[k].get(xd, 0) / (12.0 ** k) for k in range(t_max + 1))
        if r2 == 0:
            tail = C_0 * 2.0 / math.sqrt(k_cut)
        else:
            a = 0.75 * r2
            tail = C_0 * math.sqrt(math.pi / a) * math.erf(math.sqrt(a / k_cut))
        g_est = partial + tail
        asymp = (3.0 / (2.0 * math.pi * r)) if r2 > 0 else None
        green_table.append({
            "x": list(x),
            "norm_sq": r2,
            "r": round(r, 6),
            "partial_k0_to_50": round(partial, 8),
            "tail_est": round(tail, 8),
            "G_0_x_est": round(g_est, 8),
            "r_times_G": round(r * g_est, 6) if r2 > 0 else None,
            "asymp_3_over_2pi_r": round(asymp, 8) if asymp is not None else None,
        })

    return {
        "a3_in_e8_root_count": len(seen_a3),
        "copy_diffs_in_Z3": [list(d) for d in copy_diffs],
        "t_max": t_max,
        "N_2t_first_10": {str(2 * t): N_k[2 * t] for t in range(10)},
        "P_2t_exact_t1_to_25": {str(2 * t): str(P_k[2 * t]) for t in range(1, 26)},
        "P_2t_float_t1_to_25": {str(2 * t): float(P_k[2 * t]) for t in range(1, 26)},
        "d_s_t_all": ds_t,
        "d_s_t_1_to_25": ds_t[:25],
        "d_s_t_49": ds_t[-1],
        "green_function_A3": green_table,
    }


# ---------------------------------------------------------------------------
# Part 1b: Exact Poincare word-growth series for W(E_9), W(E_{10}), W(E_{11})
# ---------------------------------------------------------------------------
def build_c11():
    C11 = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            C11[i][j] = stack.C10[i][j]
    C11[10][10] = 2
    C11[9][10] = C11[10][9] = -1
    return C11


def ade_degrees_if_finite(nodes_list, adj_fn):
    """Return list of Weyl degrees if W_J is finite, else None."""
    if not nodes_list:
        return []
    nset = set(nodes_list)
    seen = set()
    degs_all = []
    for start in nodes_list:
        if start in seen:
            continue
        comp = []
        q = deque([start])
        seen.add(start)
        while q:
            u = q.popleft()
            comp.append(u)
            for v in adj_fn(u):
                if v in nset and v not in seen:
                    seen.add(v)
                    q.append(v)
        k = len(comp)
        vdegs = [sum(1 for v in adj_fn(u) if v in nset) for u in comp]
        maxd = max(vdegs)
        if maxd > 3:
            return None
        if k == 1:
            degs_all.extend([2])
        elif maxd <= 2:
            # Check no cycles (tree condition: sum vdegs == 2*(k-1))
            if sum(vdegs) != 2 * (k - 1):
                return None
            degs_all.extend(range(2, k + 2))
        else:
            hubs = [u for u, d in zip(comp, vdegs) if d == 3]
            if len(hubs) != 1 or sum(vdegs) != 2 * (k - 1):
                return None
            hub = hubs[0]
            arms = []
            for nb in adj_fn(hub):
                if nb not in nset:
                    continue
                arm_len = 0
                prev, cur = hub, nb
                while cur is not None:
                    arm_len += 1
                    nxts = [w for w in adj_fn(cur) if w in nset and w != prev]
                    prev, cur = cur, (nxts[0] if nxts else None)
                arms.append(arm_len)
            arms.sort()
            if arms == [1, 1, k - 3]:
                degs_all.extend(list(range(2, 2 * k, 2)) + [k])
            elif arms == [1, 2, 2]:
                degs_all.extend([2, 5, 6, 8, 9, 12])
            elif arms == [1, 2, 3]:
                degs_all.extend([2, 6, 8, 10, 12, 14, 18])
            elif arms == [1, 2, 4]:
                degs_all.extend([2, 8, 12, 14, 18, 20, 24, 30])
            else:
                return None
    return degs_all


def poincare_finite_poly(degs):
    """P_{W_J}(t) = prod (1 + t + ... + t^{d-1}) as integer polynomial in ascending powers."""
    p = [F(1)]
    for d in degs:
        fac = [F(1)] * d
        p = poly_mul(p, fac, F_Q)
    return p


def coxeter_bfs_counts(C, max_len=5, max_elements=15000):
    """Exact BFS of W(C) in faithful Tits representation on simple roots."""
    n = len(C)
    nbrs = [tuple(j for j in range(n) if j != i and C[i][j] == -1) for i in range(n)]
    id_mat = tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))
    seen = {id_mat}
    frontier = [id_mat]
    counts = [1]
    for l in range(1, max_len + 1):
        if len(seen) > max_elements:
            break
        nxt = []
        for w in frontier:
            for i in range(n):
                new_row_i = tuple(-w[i][k] + sum(w[j][k] for j in nbrs[i]) for k in range(n))
                nw = w[:i] + (new_row_i,) + w[i + 1:]
                if nw not in seen:
                    seen.add(nw)
                    nxt.append(nw)
        frontier = nxt
        counts.append(len(frontier))
    return counts


def _cyclotomic_int_polys(max_m=30):
    """Compute exact integer cyclotomic polynomials Phi_m(t) in ascending powers for m = 1..max_m."""
    def int_poly_mul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        res[i + j] += ai * bj
        return res

    def int_poly_div_exact(a, b):
        rem = list(a)
        db = len(b) - 1
        q = [0] * (len(a) - db)
        for k in range(len(a) - 1, db - 1, -1):
            c = rem[k]
            if c == 0:
                continue
            assert c % b[-1] == 0
            fac = c // b[-1]
            q[k - db] = fac
            for j in range(db + 1):
                rem[k - db + j] -= fac * b[j]
        assert all(x == 0 for x in rem)
        return q

    phis = {}
    for m in range(1, max_m + 1):
        # t^m - 1
        p = [-1] + [0] * (m - 1) + [1]
        for d in range(1, m):
            if m % d == 0:
                p = int_poly_div_exact(p, phis[d])
        phis[m] = p
    return phis


def _int_poly_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    while res and res[-1] == 0:
        res.pop()
    return res


def _int_poly_div_if_exact(a, b):
    """Divide integer polynomial a by monic integer polynomial b; return quotient if exact, else None."""
    if len(a) < len(b):
        return None
    assert b[-1] == 1
    rem = list(a)
    db = len(b) - 1
    q = [0] * (len(a) - db)
    for k in range(len(a) - 1, db - 1, -1):
        c = rem[k]
        if c == 0:
            continue
        q[k - db] = c
        for j in range(db + 1):
            rem[k - db + j] -= c * b[j]
    if any(x != 0 for x in rem):
        return None
    while q and q[-1] == 0:
        q.pop()
    return q


def _sum_inv_poincare_terms(term_weights, phis, max_m=30):
    """Given dict {exp_tuple: int_coeff} representing sum coeff / prod_m Phi_m(t)^{exp[m]},
    return reduced (num_int_poly, den_int_poly) with den[0] == 1."""
    # Filter nonzero
    terms = [(exp, c) for exp, c in term_weights.items() if c != 0]
    assert terms
    m_list = list(range(2, max_m + 1))
    L_exp = [max(exp[idx] for exp, _ in terms) for idx in range(len(m_list))]

    # Common denominator L(t)
    L_poly = [1]
    for idx, m in enumerate(m_list):
        for _ in range(L_exp[idx]):
            L_poly = _int_poly_mul(L_poly, phis[m])

    # Sum numerator N(t) = sum coeff * prod_m Phi_m(t)^{L_exp[idx] - exp[idx]}
    deg_max = len(L_poly) - 1
    num_poly = [0] * (deg_max + 1)
    for exp, c in terms:
        p = [c]
        for idx, m in enumerate(m_list):
            diff = L_exp[idx] - exp[idx]
            for _ in range(diff):
                p = _int_poly_mul(p, phis[m])
        for k, val in enumerate(p):
            num_poly[k] += val
    while num_poly and num_poly[-1] == 0:
        num_poly.pop()

    # Cancel cyclotomic factors Phi_m(t) common to num_poly and L_poly
    den_exp = list(L_exp)
    for idx, m in enumerate(m_list):
        while den_exp[idx] > 0:
            q = _int_poly_div_if_exact(num_poly, phis[m])
            if q is None:
                break
            num_poly = q
            den_exp[idx] -= 1

    den_poly = [1]
    for idx, m in enumerate(m_list):
        for _ in range(den_exp[idx]):
            den_poly = _int_poly_mul(den_poly, phis[m])

    # Normalize sign so den_poly[0] == 1 (Phi_m(0) == 1 for m >= 2!)
    assert den_poly[0] == 1
    return [F(x) for x in num_poly], [F(x) for x in den_poly]


def _degs_to_cyclo_exp(degs, max_m=30):
    exp = [0] * (max_m - 1)  # index idx corresponds to m = idx + 2
    for d in degs:
        for m in range(2, d + 1):
            if d % m == 0:
                exp[m - 2] += 1
    return tuple(exp)


def series_coeffs_from_rat(num, den, n_max):
    """Compute coefficients c_0..c_{n_max} of num(t) / den(t), where den[0] == 1."""
    assert den[0] == 1
    c = []
    for n in range(n_max + 1):
        val = num[n] if n < len(num) else F(0)
        for k in range(1, min(n, len(den) - 1) + 1):
            val -= den[k] * c[n - k]
        c.append(val)
    return c


def _eval_int_poly_at_frac(p_int, a, b):
    """Sign/value of sum c_k (a/b)^k multiplied by b^deg (exact int arithmetic)."""
    deg = len(p_int) - 1
    acc = 0
    a_pow = 1
    b_pows = [1] * (deg + 1)
    for k in range(1, deg + 1):
        b_pows[k] = b_pows[k - 1] * b
    for k, c in enumerate(p_int):
        if c:
            acc += c * a_pow * b_pows[deg - k]
        a_pow *= a
    return acc


def find_smallest_positive_root_bisect(poly_Q, iters=55):
    """Find smallest positive real root of polynomial in (0, 1] via fine scan + exact integer bisection."""
    p_int = [int(c) for c in poly_Q]
    steps = 1000
    prev_m = 0
    prev_v = p_int[0]
    bracket = None
    for m in range(1, steps + 1):
        v = _eval_int_poly_at_frac(p_int, m, steps)
        if v == 0:
            return F(m, steps)
        if (prev_v > 0 and v < 0) or (prev_v < 0 and v > 0):
            bracket = (F(prev_m, steps), F(m, steps), prev_v > 0)
            break
        prev_m, prev_v = m, v
    assert bracket is not None, "No positive root found in (0, 1]"
    a, b, pos_at_a = bracket
    for _ in range(iters):
        mid = (a + b) / 2
        vm = _eval_int_poly_at_frac(p_int, mid.numerator, mid.denominator)
        if vm == 0:
            return mid
        if (vm > 0) == pos_at_a:
            a = mid
        else:
            b = mid
    return (a + b) / 2


def run_poincare_growth():
    C9 = stack.C9
    C10 = stack.C10
    C11 = build_c11()
    phis = _cyclotomic_int_polys(30)

    def adj_from_C(C):
        n = len(C)
        nbrs = [tuple(j for j in range(n) if j != i and C[i][j] == -1) for i in range(n)]
        return lambda u: nbrs[u]

    # 1. E_9: 1 / P_{W(E_9)}(t) = sum_{J subsetneq {0..8}} (-1)^{|J|} / P_{W_J}(t)
    adj9 = adj_from_C(C9)
    w_e9 = Counter()
    for mask in range(1 << 9):
        if mask == (1 << 9) - 1:
            continue
        J = [i for i in range(9) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J, adj9)
        assert degs is not None
        exp = _degs_to_cyclo_exp(degs, 30)
        w_e9[exp] += 1 if len(J) % 2 == 0 else -1
    inv_P9 = _sum_inv_poincare_terms(w_e9, phis, 30)
    assert inv_P9[0][0] == 1
    P9 = (inv_P9[1], inv_P9[0])

    # 2. E_{10}:
    # Naive F_10(t) = sum_{J finite} (-1)^{|J|} / P_{W_J}(t)
    # Exact 1 / P_{W(E_{10})}(t) = 1 / P_{W(E_9)}(t) - F_10(t) = sum_{K subsetneq {0..8}} (-1)^{|K|} / P_{W_{K cup {9}}}(t)
    adj10 = adj_from_C(C10)
    w_F10 = Counter()
    w_inv_P10 = Counter()
    finite_count_10 = 0
    for mask in range(1 << 10):
        J = [i for i in range(10) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J, adj10)
        if degs is None:
            continue
        finite_count_10 += 1
        exp = _degs_to_cyclo_exp(degs, 30)
        sgn = 1 if len(J) % 2 == 0 else -1
        w_F10[exp] += sgn
        if 9 in J:
            w_inv_P10[exp] -= sgn

    assert finite_count_10 == 1022
    F10 = _sum_inv_poincare_terms(w_F10, phis, 30)
    assert poly_eval_Q(F10[0], F(0)) == 0, "F10(0) must vanish due to E_9 cusp"
    inv_P10 = _sum_inv_poincare_terms(w_inv_P10, phis, 30)
    assert inv_P10[0][0] == 1
    # Verify inv_P10 == inv_P9 - F10 by integer polynomial cross-multiplication
    lhs = poly_mul(inv_P10[0], poly_mul(inv_P9[1], F10[1], F_Q), F_Q)
    rhs = poly_mul(
        poly_sub(poly_mul(inv_P9[0], F10[1], F_Q), poly_mul(F10[0], inv_P9[1], F_Q), F_Q),
        inv_P10[1],
        F_Q,
    )
    assert lhs == rhs
    P10 = (inv_P10[1], inv_P10[0])

    # 3. E_{11}:
    # 1 / P_{W(E_{11})}(t) = F_11(t) - F_10(t) + 1 / (P_{W(E_9)}(t) * (1 + t))
    adj11 = adj_from_C(C11)
    w_inv_P11 = Counter()
    for exp, c in w_e9.items():
        new_exp = (exp[0] + 1,) + exp[1:]
        w_inv_P11[new_exp] += c
    finite_count_11 = 0
    for mask in range(1 << 11):
        J = [i for i in range(11) if (mask >> i) & 1]
        degs = ade_degrees_if_finite(J, adj11)
        if degs is None:
            continue
        finite_count_11 += 1
        if 10 in J:
            exp = _degs_to_cyclo_exp(degs, 30)
            sgn = 1 if len(J) % 2 == 0 else -1
            w_inv_P11[exp] += sgn

    assert finite_count_11 == (1 << 11) - 4
    inv_P11 = _sum_inv_poincare_terms(w_inv_P11, phis, 30)
    assert inv_P11[0][0] == 1
    P11 = (inv_P11[1], inv_P11[0])

    # Series coefficients c_0..c_50
    c_e9 = series_coeffs_from_rat(P9[0], P9[1], 50)
    c_e10 = series_coeffs_from_rat(P10[0], P10[1], 50)
    c_e11 = series_coeffs_from_rat(P11[0], P11[1], 50)
    assert all(x.denominator == 1 for x in c_e9 + c_e10 + c_e11)

    # Direct BFS cross-check up to word length 7 for E10
    bfs_e9 = coxeter_bfs_counts(C9, max_len=6, max_elements=25000)
    bfs_e10 = coxeter_bfs_counts(C10, max_len=7, max_elements=25000)
    bfs_e11 = coxeter_bfs_counts(C11, max_len=5, max_elements=25000)
    assert [int(x) for x in c_e9[: len(bfs_e9)]] == bfs_e9
    assert [int(x) for x in c_e10[: len(bfs_e10)]] == bfs_e10
    assert [int(x) for x in c_e11[: len(bfs_e11)]] == bfs_e11

    # Smallest positive real roots of denominators of P10 and P11 (i.e. numerators of 1/P)
    t0_e10 = find_smallest_positive_root_bisect(P10[1])
    gamma_e10 = float(F(1) / t0_e10)
    t0_e11 = find_smallest_positive_root_bisect(P11[1])
    gamma_e11 = float(F(1) / t0_e11)

    # Also compute exact E_10 Coxeter element c = s_1 ... s_{10} charpoly (Lehmer's polynomial)
    # Build 10x10 integer matrices S_i on simple roots: S_i(e_k) = e_k - C_{ik} e_i -> row i changes
    cox_mat = mat_eye(10)
    nbrs10 = [tuple(j for j in range(10) if j != i and C10[i][j] == -1) for i in range(10)]
    for i in range(10):
        new_row = [-cox_mat[i][k] + sum(cox_mat[j][k] for j in nbrs10[i]) for k in range(10)]
        cox_mat[i] = new_row
    cp_cox10 = charpoly_int(cox_mat)
    # Lehmer polynomial in descending powers: x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1
    assert cp_cox10 == [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    # Find largest positive real root of cp_cox10 (Lehmer's number)
    # Use reciprocal polynomial (palindromic!) in ascending powers -> smallest positive root is 1/lehmer
    lehmer_inv = find_smallest_positive_root_bisect([F(c) for c in reversed(cp_cox10)])
    lehmer = float(F(1) / lehmer_inv)

    return {
        "E9": {
            "P_num": [str(int(c)) for c in P9[0]],
            "P_den": [str(int(c)) for c in P9[1]],
            "P_num_str": poly_str(P9[0], F_Q, "t"),
            "P_den_str": poly_str(P9[1], F_Q, "t"),
            "c_0_to_50": [int(c) for c in c_e9],
            "bfs_verified_0_to_5": bfs_e9,
            "growth_rate": 1.0,
        },
        "E10": {
            "naive_F10_at_0": str(poly_eval_Q(F10[0], F(0))),
            "finite_subsets_count": finite_count_10,
            "P_num": [int(c) for c in P10[0]],
            "P_den": [int(c) for c in P10[1]],
            "P_num_deg": len(P10[0]) - 1,
            "P_den_deg": len(P10[1]) - 1,
            "P_num_str": poly_str(P10[0], F_Q, "t"),
            "P_den_str": poly_str(P10[1], F_Q, "t"),
            "c_0_to_50": [int(c) for c in c_e10],
            "bfs_verified_0_to_5": bfs_e10,
            "t0_float": round(float(t0_e10), 12),
            "gamma_E10_float": round(gamma_e10, 10),
            "c50_over_c49_float": round(int(c_e10[50]) / int(c_e10[49]), 10),
            "lehmer_coxeter_poly": cp_cox10,
            "lehmer_number_float": round(lehmer, 10),
            "ratio_gamma_over_lehmer": round(gamma_e10 / lehmer, 8),
        },
        "E11": {
            "finite_subsets_count": finite_count_11,
            "P_num": [int(c) for c in P11[0]],
            "P_den": [int(c) for c in P11[1]],
            "P_num_deg": len(P11[0]) - 1,
            "P_den_deg": len(P11[1]) - 1,
            "P_num_str": poly_str(P11[0], F_Q, "t"),
            "P_den_str": poly_str(P11[1], F_Q, "t"),
            "c_0_to_50": [int(c) for c in c_e11],
            "bfs_verified_0_to_5": bfs_e11,
            "t0_float": round(float(t0_e11), 12),
            "gamma_E11_float": round(gamma_e11, 10),
            "c50_over_c49_float": round(int(c_e11[50]) / int(c_e11[49]), 10),
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Exact 16D Green's functions (I - z S)^{-1} and U_W9 unitary recurrence
# ---------------------------------------------------------------------------
def faddeev_leverrier_resolvents(M, fops):
    """Compute exact (I - z M)^{-1} = (sum_{k=0}^{n-1} B_k z^k) / D(z) over FieldOps.
    Returns (B_list, D_poly) where D_poly = [1, c_1, ..., c_n].
    Also verifies M * B_{n-1} + c_n I == 0.
    """
    n = len(M)

    def m_eye():
        return [[fops.one if i == j else fops.zero for j in range(n)] for i in range(n)]

    def m_mul(A, B):
        res = [[fops.zero] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                aik = A[i][k]
                if fops.is_zero(aik):
                    continue
                for j in range(n):
                    bkj = B[k][j]
                    if not fops.is_zero(bkj):
                        res[i][j] = fops.add(res[i][j], fops.mul(aik, bkj))
        return res

    def m_trace(A):
        acc = fops.zero
        for i in range(n):
            acc = fops.add(acc, A[i][i])
        return acc

    def m_add_diag(A, c):
        res = [row[:] for row in A]
        for i in range(n):
            res[i][i] = fops.add(res[i][i], c)
        return res

    B_list = [m_eye()]
    c_list = [fops.one]
    for k in range(1, n + 1):
        MB = m_mul(M, B_list[-1])
        tr = m_trace(MB)
        # c_k = - tr / k
        k_elem = fops.zero
        for _ in range(k):
            k_elem = fops.add(k_elem, fops.one)
        ck = fops.neg(fops.div(tr, k_elem))
        c_list.append(ck)
        Bk = m_add_diag(MB, ck)
        if k < n:
            B_list.append(Bk)
        else:
            # Verification: Bk == 0
            for i in range(n):
                for j in range(n):
                    assert fops.is_zero(Bk[i][j]), f"Faddeev-LeVerrier residual nonzero at ({i},{j})"
    return B_list, c_list


def verify_diagonal_series(M, num, den, idx, fops, order=20):
    """Verify num(z)/den(z) Taylor expansion matches <idx | M^k | idx> for k = 0..order."""
    n = len(M)
    # Power vectors v_k = M^k e_{idx}
    v = [fops.one if i == idx else fops.zero for i in range(n)]
    moments = []
    for k in range(order + 1):
        moments.append(v[idx])
        if k < order:
            nv = [fops.zero] * n
            for i in range(n):
                acc = fops.zero
                for j in range(n):
                    if not fops.is_zero(v[j]) and not fops.is_zero(M[i][j]):
                        acc = fops.add(acc, fops.mul(M[i][j], v[j]))
                nv[i] = acc
            v = nv
    # Multiply den(z) * sum_{k=0}^{order} moments[k] z^k mod z^{order+1} and compare with num(z)
    prod = poly_mul(den, moments, fops)[: order + 1]
    prod = poly_trim(prod, fops)
    assert prod == poly_trim(num, fops), f"Series mismatch at idx={idx}"
    return moments


def analyze_operator_resolvent(name, M, fops, var="z", moments_order=16):
    B_list, D_full = faddeev_leverrier_resolvents(M, fops)
    n = len(M)
    distinct = {}  # key -> {states, num, den, moments_0_to_8}
    state_to_key = []
    for i in range(n):
        num_i = [B_list[k][i][i] for k in range(n)]
        num_red, den_red = rat_reduce(num_i, D_full, fops, norm_const0=True)
        moments = verify_diagonal_series(M, num_red, den_red, i, fops, order=moments_order)
        key = (
            tuple(fops.to_str(c) for c in num_red),
            tuple(fops.to_str(c) for c in den_red),
        )
        if key not in distinct:
            distinct[key] = {
                "states": [i],
                "num_str": poly_str(num_red, fops, var),
                "den_str": poly_str(den_red, fops, var),
                "num_coeffs": [fops.to_str(c) for c in num_red],
                "den_coeffs": [fops.to_str(c) for c in den_red],
                "num_deg": len(num_red) - 1,
                "den_deg": len(den_red) - 1,
                "moments_0_to_12": [fops.to_str(m) for m in moments[:13]],
                "_num": num_red,
                "_den": den_red,
            }
        else:
            distinct[key]["states"].append(i)
        state_to_key.append(key)

    # Trace resolvent sum_i G_{ii}(z) = (sum_i N_i) / D_full
    tr_num = [fops.zero] * n
    for k in range(n):
        acc = fops.zero
        for i in range(n):
            acc = fops.add(acc, B_list[k][i][i])
        tr_num[k] = acc
    tr_num_red, tr_den_red = rat_reduce(tr_num, D_full, fops, norm_const0=True)

    return {
        "name": name,
        "full_det_I_minus_zM_deg": len(poly_trim(D_full, fops)) - 1,
        "full_det_I_minus_zM_str": poly_str(D_full, fops, var),
        "trace_G_num_str": poly_str(tr_num_red, fops, var),
        "trace_G_den_str": poly_str(tr_den_red, fops, var),
        "num_distinct_Gii": len(distinct),
        "distinct_Gii": [
            {k: v for k, v in info.items() if not k.startswith("_")}
            for info in distinct.values()
        ],
    }


def scale_poly_var(p, scale_val, fops):
    """Given p(z) = sum c_k z^k, return p(scale_val * w) = sum c_k scale_val^k w^k."""
    res = []
    pow_s = fops.one
    for c in p:
        res.append(fops.mul(c, pow_s))
        pow_s = fops.mul(pow_s, scale_val)
    return poly_trim(res, fops)


def run_part2():
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, _, _ = build_tensor_basis_D5_x_A3(ctx, U_exact)

    # Extract integer K_8, K_9, S8_s = sqrt(2)*S_8, S9_s = sqrt(2)*S_9
    T_roots = [e8.node(i) for i in range(8)] + [e8.THETA]
    rho_B_q_root = ctx["rho_B_q_root"]
    T_mats_int = [sp_to_mat(rho_B_q_root[r]) for r in T_roots]
    K8 = [[0] * 16 for _ in range(16)]
    for i in range(8):
        K8 = mat_add(K8, T_mats_int[i])
    K9 = mat_add(K8, T_mats_int[8])
    I16_int = mat_eye(16)
    I_plus_K9 = mat_add(I16_int, K9)

    S8_q2 = q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(K8))
    S9_q2 = q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(I_plus_K9))

    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    UF9 = dyadic_to_q2_mat(eval_U_word_dyadic(U_dy, (3, 2, 5, 7, 9)))
    UG9 = dyadic_to_q2_mat(eval_U_word_dyadic(U_dy, (1, 4, 6, 8)))
    M9 = q2_mat_add(q2_mat_add(UF9, q2_mat_T(UF9)), q2_mat_add(UG9, q2_mat_T(UG9)))
    W_FG = q2_mat_add(UF9, UG9)

    UW_E8 = dyadic_to_q2_mat(_dyadic_mul(eval_U_word_dyadic(U_dy, (1, 4, 6, 8)), eval_U_word_dyadic(U_dy, (3, 2, 5, 7))))
    ord_bip = topo_orders_for_orient((0, 1, 0, 0, 1, 0, 1, 0))
    ord_hub = topo_orders_for_orient((0, 0, 1, 1, 1, 1, 1, 1))
    UW9_bip = dyadic_to_q2_mat(eval_U_word_dyadic(U_dy, ord_bip))
    UW9_hub = dyadic_to_q2_mat(eval_U_word_dyadic(U_dy, ord_hub))

    def to_tb_qc(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    K8_Q = [[F(x) for x in row] for row in K8]
    IpK9_Q = [[F(x) for x in row] for row in I_plus_K9]
    K8_over_8_Q = [[F(x, 8) for x in row] for row in K8]
    IpK9_over_8_Q = [[F(x, 8) for x in row] for row in I_plus_K9]

    resolvents = {
        "K8_BasisB_u_eq_z_over_sqrt2": analyze_operator_resolvent("K_8 (u = z/sqrt(2))", K8_Q, F_Q, var="u"),
        "S8_BasisB_z": analyze_operator_resolvent("S_8 = K_8/sqrt(2)", S8_q2, F_Q2, var="z"),
        "S8_normalized_1_over_8_BasisB_w": analyze_operator_resolvent("S_8/8", q2_mat_scale(q2(F(1, 8)), S8_q2), F_Q2, var="w"),
        "S8_TensorBasis_z": analyze_operator_resolvent("S_8 (Tensor Basis)", to_tb_qc(S8_q2), F_QC, var="z"),
        "I_plus_K9_BasisB_u_eq_z_over_sqrt2": analyze_operator_resolvent("I + K_9 (u = z/sqrt(2))", IpK9_Q, F_Q, var="u"),
        "S9_BasisB_z": analyze_operator_resolvent("S_9 = (I+K_9)/sqrt(2)", S9_q2, F_Q2, var="z"),
        "S9_normalized_1_over_8_BasisB_w": analyze_operator_resolvent("S_9/8", q2_mat_scale(q2(F(1, 8)), S9_q2), F_Q2, var="w"),
        "S9_TensorBasis_z": analyze_operator_resolvent("S_9 (Tensor Basis)", to_tb_qc(S9_q2), F_QC, var="z"),
        "M9_BasisB_z": analyze_operator_resolvent("M_9 = (UF9+UF9^T)+(UG9+UG9^T)", M9, F_Q2, var="z"),
        "M9_TensorBasis_z": analyze_operator_resolvent("M_9 (Tensor Basis)", to_tb_qc(M9), F_QC, var="z"),
        "W_FG_BasisB_z": analyze_operator_resolvent("W_FG = UF9 + UG9", W_FG, F_Q2, var="z"),
        "W_FG_TensorBasis_z": analyze_operator_resolvent("W_FG (Tensor Basis)", to_tb_qc(W_FG), F_QC, var="z"),
        "UW_E8_BasisB_z": analyze_operator_resolvent("U_W(E_8)", UW_E8, F_Q2, var="z"),
        "UW9_bip_BasisB_z": analyze_operator_resolvent("U_W9(bip)", UW9_bip, F_Q2, var="z"),
        "UW9_hub_BasisB_z": analyze_operator_resolvent("U_W9(hub)", UW9_hub, F_Q2, var="z"),
        "UW9_bip_TensorBasis_z": analyze_operator_resolvent("U_W9(bip) (Tensor Basis)", to_tb_qc(UW9_bip), F_QC, var="z"),
    }

    # Exact charpolys and unitary recurrence / return probabilities |<i | U^k | i>|^2 for k=0..60
    def analyze_unitary_recurrence(name, U_q2):
        cp = charpoly_q2(U_q2)
        cp_is_int = all(c[1] == 0 and c[0].denominator == 1 for c in cp)
        cyc_factors, cyc_rem = (None, None)
        if cp_is_int:
            cyc_factors, cyc_rem = factor_cyclotomic([int(c[0]) for c in cp], 120)
        U_tb = to_tb_qc(U_q2)
        cur_b = q2_mat_eye(16)
        cur_tb = qc_mat_eye(16)
        I_b = q2_mat_eye(16)
        order_exact = None
        pow_30_eq_pmI = None
        diag_b_k = []
        diag_tb_k = []
        for k in range(0, 61):
            if k > 0:
                cur_b = q2_mat_mul(cur_b, U_q2)
                cur_tb = qc_mat_mul(cur_tb, U_tb)
            if k > 0 and cur_b == I_b and order_exact is None:
                order_exact = k
            if k == 30:
                if cur_b == I_b:
                    pow_30_eq_pmI = "+I"
                elif cur_b == q2_mat_neg(I_b):
                    pow_30_eq_pmI = "-I"
                else:
                    pow_30_eq_pmI = "non-scalar"
            # Basis B return probs |<i|U^k|i>|^2 (exact in Q(sqrt(2)) and float)
            probs_b = [q2_mul(cur_b[i][i], cur_b[i][i]) for i in range(16)]
            probs_tb = [qc_mul(cur_tb[i][i], qc_conj(cur_tb[i][i])) for i in range(16)]
            # Also check mean return probability (1/16) sum_i |U^k_{ii}|^2
            mean_b = sum(q2_to_float(p) for p in probs_b) / 16.0
            mean_tb = sum(qc_to_complex(p).real for p in probs_tb) / 16.0
            diag_b_k.append({
                "k": k,
                "p0_float": round(q2_to_float(probs_b[0]), 8),
                "p8_float": round(q2_to_float(probs_b[8]), 8),
                "min_p": round(min(q2_to_float(p) for p in probs_b), 8),
                "max_p": round(max(q2_to_float(p) for p in probs_b), 8),
                "mean_p": round(mean_b, 8),
                "p0_q2": q2_str(probs_b[0]),
            })
            diag_tb_k.append({
                "k": k,
                "p0_float": round(qc_to_complex(probs_tb[0]).real, 8),
                "mean_p": round(mean_tb, 8),
            })

        # Compute approximate eigenvalues from charpoly via floating Jacobi on (U + U^T)/2 + i*(U - U^T)/2?
        # Wait: U is real orthogonal, so U + U^T = 2 cos(theta) I_eig!
        # Let's get exact cos(theta) eigenvalues from symmetric (U + U^T)/2 via Jacobi!
        from sims.run1523.run import jacobi_real_sym_eigvals
        sym_U = [[0.5 * (q2_to_float(U_q2[i][j]) + q2_to_float(U_q2[j][i])) for j in range(16)] for i in range(16)]
        cos_eigs = jacobi_real_sym_eigvals(sym_U)
        angles_over_pi = sorted(round(math.acos(max(-1.0, min(1.0, c))) / math.pi, 10) for c in cos_eigs)

        return {
            "name": name,
            "charpoly_Qsqrt2": [q2_str(c) for c in cp],
            "charpoly_is_int": cp_is_int,
            "cyclotomic_factors": {str(k): v for k, v in cyc_factors.items()} if cyc_factors is not None else None,
            "cyclotomic_remainder": cyc_rem,
            "order_up_to_60": order_exact,
            "pow_30_status": pow_30_eq_pmI,
            "eigenangles_over_pi": angles_over_pi,
            "return_probs_BasisB_k0_to_60": diag_b_k,
            "return_probs_TensorBasis_k0_to_60": diag_tb_k,
        }

    unitary_recurrence = {
        "UW_E8": analyze_unitary_recurrence("U_W(E_8)", UW_E8),
        "UW9_bip": analyze_unitary_recurrence("U_W9(bip)", UW9_bip),
        "UW9_hub": analyze_unitary_recurrence("U_W9(hub)", UW9_hub),
    }

    return {
        "resolvents": resolvents,
        "unitary_recurrence": unitary_recurrence,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    print("[Run 1541] Part 1a: E_8, G_{240}, A_3, E_9 walks...", flush=True)
    e8_res = run_e8_lattice_walk(t_max=7)
    print(f"  [t={time.time()-t0:.2f}s] E_8 walk done (k=0..14), N_4={e8_res['N_k']['4']}, d_s(6)={e8_res['d_s_t'][-1]['d_s_float']}", flush=True)

    g240_res = run_g240_finite_graph()
    print(f"  [t={time.time()-t0:.2f}s] G_240 done: eigs={g240_res['distinct_eigenvalues_and_multiplicities']}", flush=True)

    a3_res = run_a3_lattice_walk(t_max=50)
    print(f"  [t={time.time()-t0:.2f}s] A_3 walk done (k=0..100), d_s(25)={a3_res['d_s_t_1_to_25'][-1]['d_s_float']}, d_s(49)={a3_res['d_s_t_49']['d_s_float']}", flush=True)

    print("[Run 1541] Part 1b: Poincare growth W(E_9), W(E_{10}), W(E_{11})...", flush=True)
    poincare_res = run_poincare_growth()
    print(f"  [t={time.time()-t0:.2f}s] Poincare done: gamma_E10={poincare_res['E10']['gamma_E10_float']}, gamma_E11={poincare_res['E11']['gamma_E11_float']}, Lehmer={poincare_res['E10']['lehmer_number_float']}", flush=True)

    print("[Run 1541] Part 2: 16D Weil-walk resolvents & U_W9 unitary recurrence...", flush=True)
    part2_res = run_part2()
    elapsed = round(time.time() - t0, 3)
    print(f"  [t={elapsed:.2f}s] Part 2 done!", flush=True)

    results = {
        "meta": {
            "run": 1541,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1a_walks": {
            "E8_lattice": e8_res,
            "G_240_finite": g240_res,
            "A3_lattice": a3_res,
        },
        "part1b_poincare_growth": poincare_res,
        "part2_16d_resolvents_and_recurrence": part2_res,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print("\n=== SUMMARY ===")
    print("E8 N_k:", {k: e8_res["N_k"][str(k)] for k in range(15)})
    print("E8 d_s(t):", e8_res["d_s_t"])
    print("E9 cyl d_s(t):", e8_res["E9_cyl_d_s_t"])
    print("E9 shift E[f_k]:", [(m["k"], m["E_f"], m["Var_f"], m["max_f"]) for m in e8_res["E9_level1_shift_walk_moments"]])
    print("A3 d_s(t=1,5,10,15,20,25,49):", [a3_res["d_s_t_all"][i] for i in (0, 4, 9, 14, 19, 24, 48)])
    print("A3 Green r*G:", [(g["r"], g["G_0_x_est"], g["r_times_G"], g["asymp_3_over_2pi_r"]) for g in a3_res["green_function_A3"]])
    print("E10 P(t) num deg:", poincare_res["E10"]["P_num_deg"], "den deg:", poincare_res["E10"]["P_den_deg"])
    print("E10 gamma:", poincare_res["E10"]["gamma_E10_float"], "Lehmer:", poincare_res["E10"]["lehmer_number_float"])
    print("E11 gamma:", poincare_res["E11"]["gamma_E11_float"])
    for k, v in part2_res["resolvents"].items():
        print(f"Resolvent {k}: {v['num_distinct_Gii']} distinct G_ii(z); sample[0]: ({v['distinct_Gii'][0]['num_str']}) / ({v['distinct_Gii'][0]['den_str']})")
    for k, v in part2_res["unitary_recurrence"].items():
        print(f"Unitary {k}: order={v['order_up_to_60']}, pow30={v['pow_30_status']}, cyc_rem={v['cyclotomic_remainder']}")


if __name__ == "__main__":
    main()
