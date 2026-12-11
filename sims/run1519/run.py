"""Run 1519: All 256 lifted EDGES9 cuts in SO(16), exact C^4 tensor C^2 tensor basis,
U_6 entanglement across (P_F, D_5) | A_3 and {1..4} | {6,7,8,9}, and 2O -> S_4 on A_3.

Pure Python 3.9 stdlib only (integers, Fractions, Q(sqrt(2)), Q(sqrt(2), i)). Clean crystal only.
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

from tower import e8, standard_model
from sims.run1512.run import (
    Q2_INV_SQRT2,
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    _dyadic_trace_q2,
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
    pair_mod2,
    q2,
    q2_add,
    q2_div,
    q2_is_zero,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_scale,
    q2_mat_T,
    q2_mat_trace,
    q2_mul,
    q2_neg,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_to_mat,
)
from sims.run1506.run import apply_word, invert_word


# ---------------------------------------------------------------------------
# Exact Q(sqrt(2), i) arithmetic: (a, b, c, d) = a + b*sqrt(2) + c*i + d*sqrt(2)*i
# ---------------------------------------------------------------------------
QC_ZERO = (F(0), F(0), F(0), F(0))
QC_ONE = (F(1), F(0), F(0), F(0))
QC_I = (F(0), F(0), F(1), F(0))
QC_SQRT2 = (F(0), F(1), F(0), F(0))
QC_INV_SQRT2 = (F(0), F(1, 2), F(0), F(0))


def qc_from_q2(x):
    return (x[0], x[1], F(0), F(0))


def qc_from_int(n):
    return (F(n), F(0), F(0), F(0))


def qc_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def qc_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def qc_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def qc_conj(x):
    return (x[0], x[1], -x[2], -x[3])


def qc_mul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    # Real part in Q(sqrt(2)): (a1+b1 s)(a2+b2 s) - (c1+d1 s)(c2+d2 s)
    ra = (a1 * a2 + 2 * b1 * b2) - (c1 * c2 + 2 * d1 * d2)
    rb = (a1 * b2 + b1 * a2) - (c1 * d2 + d1 * c2)
    # Imag part in Q(sqrt(2)): (a1+b1 s)(c2+d2 s) + (c1+d1 s)(a2+b2 s)
    rc = (a1 * c2 + 2 * b1 * d2) + (c1 * a2 + 2 * d1 * b2)
    rd = (a1 * d2 + b1 * c2) + (c1 * b2 + d1 * a2)
    return (ra, rb, rc, rd)


def qc_div(x, y):
    # y * conj(y) = u + v*sqrt(2) in Q(sqrt(2))
    a, b, c, d = y
    u = a * a + 2 * b * b + c * c + 2 * d * d
    v = 2 * (a * b + c * d)
    den_q2 = u * u - 2 * v * v
    assert den_q2 != 0
    inv_norm_q2 = (u / den_q2, -v / den_q2, F(0), F(0))
    return qc_mul(qc_mul(x, qc_conj(y)), inv_norm_q2)


def qc_is_zero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


def qc_to_q2(x):
    assert x[2] == 0 and x[3] == 0
    return (x[0], x[1])


def qc_to_complex(x):
    s2 = math.sqrt(2.0)
    return complex(float(x[0]) + float(x[1]) * s2, float(x[2]) + float(x[3]) * s2)


def qc_str(x):
    s = ""
    parts = []
    re_s = q2_str((x[0], x[1]))
    im_s = q2_str((x[2], x[3]))
    if re_s != "0":
        parts.append(re_s)
    if im_s != "0":
        if im_s == "1":
            parts.append("i")
        elif im_s == "-1":
            parts.append("-i")
        elif "+" in im_s or ("-" in im_s[1:]):
            parts.append(f"({im_s})*i")
        else:
            parts.append(f"{im_s}*i")
    if not parts:
        return "0"
    if len(parts) == 1:
        return parts[0]
    if parts[1].startswith("-"):
        return f"{parts[0]} - {parts[1][1:]}"
    return f"{parts[0]} + {parts[1]}"


# ---------------------------------------------------------------------------
# Q(sqrt(2), i) matrix & linear algebra helpers
# ---------------------------------------------------------------------------
def qc_mat_from_q2(M):
    return [[qc_from_q2(x) for x in row] for row in M]


def qc_mat_from_int(M):
    return [[qc_from_int(x) for x in row] for row in M]


def qc_mat_eye(n):
    return [[QC_ONE if i == j else QC_ZERO for j in range(n)] for i in range(n)]


def qc_mat_conj_T(A):
    return [[qc_conj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]


def qc_mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    res = [[QC_ZERO] * m for _ in range(n)]
    for i in range(n):
        ra = A[i]
        for k in range(klen):
            aik = ra[k]
            if qc_is_zero(aik):
                continue
            bk = B[k]
            for j in range(m):
                res[i][j] = qc_add(res[i][j], qc_mul(aik, bk[j]))
    return res


def qc_mat_vec(M, v):
    out = []
    for row in M:
        acc = QC_ZERO
        for a, b in zip(row, v):
            if not qc_is_zero(a) and not qc_is_zero(b):
                acc = qc_add(acc, qc_mul(a, b))
        out.append(acc)
    return out


def qc_vec_inner(u, v):
    acc = QC_ZERO
    for a, b in zip(u, v):
        acc = qc_add(acc, qc_mul(qc_conj(a), b))
    return acc


def qc_vec_scale(c, v):
    return [qc_mul(c, x) for x in v]


def qc_vec_add(u, v):
    return [qc_add(a, b) for a, b in zip(u, v)]


def qc_vec_sub(u, v):
    return [qc_sub(a, b) for a, b in zip(u, v)]


def qc_nullspace(M):
    """Exact nullspace basis of M over Q(sqrt(2), i)."""
    m = len(M)
    n = len(M[0])
    A = [row[:] for row in M]
    pivots = []
    r = 0
    for c in range(n):
        p = next((rr for rr in range(r, m) if not qc_is_zero(A[rr][c])), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [qc_div(x, pv) for x in A[r]]
        for rr in range(m):
            if rr != r and not qc_is_zero(A[rr][c]):
                fac = A[rr][c]
                A[rr] = [qc_sub(A[rr][k], qc_mul(fac, A[r][k])) for k in range(n)]
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        vec = [QC_ZERO] * n
        vec[fc] = QC_ONE
        for pr, pc in enumerate(pivots):
            vec[pc] = qc_neg(A[pr][fc])
        basis.append(vec)
    return basis


def qc_rank(M):
    """Exact matrix rank over Q(sqrt(2), i)."""
    m = len(M)
    n = len(M[0])
    A = [row[:] for row in M]
    r = 0
    for c in range(n):
        p = next((rr for rr in range(r, m) if not qc_is_zero(A[rr][c])), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [qc_div(x, pv) for x in A[r]]
        for rr in range(r + 1, m):
            if not qc_is_zero(A[rr][c]):
                fac = A[rr][c]
                A[rr] = [qc_sub(A[rr][k], qc_mul(fac, A[r][k])) for k in range(n)]
        r += 1
    return r


def qc_mat_key(M):
    return tuple(x for row in M for x in row)


def qc_mat_trace(A):
    acc = QC_ZERO
    for i in range(len(A)):
        acc = qc_add(acc, A[i][i])
    return acc


def qc_charpoly_q2_hermitian(R):
    """For Hermitian matrix R over Q(sqrt(2), i), traces Tr(R^k) lie in Q(sqrt(2)),
    so the characteristic polynomial lies in Q(sqrt(2))[x]. Compute via Newton identities.
    """
    n = len(R)
    p = []
    cur = qc_mat_eye(n)
    for _ in range(1, n + 1):
        cur = qc_mat_mul(cur, R)
        p.append(qc_to_q2(qc_mat_trace(cur)))
    e = [Q2_ONE]
    for k in range(1, n + 1):
        s = Q2_ZERO
        for i in range(1, k + 1):
            term = q2_mul(e[k - i], p[i - 1])
            s = q2_add(s, term) if (i - 1) % 2 == 0 else q2_sub(s, term)
        e.append(q2_div(s, q2(k)))
    return [e[k] if k % 2 == 0 else q2_neg(e[k]) for k in range(n + 1)]


# ---------------------------------------------------------------------------
# Build U_1..U_9 exactly from clean crystal
# ---------------------------------------------------------------------------
def build_U1_to_U9(ctx):
    tilde_T = ctx["tilde_T"]
    p0 = ctx["p0"]
    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    UB_s = ctx["UB_s"]

    # Lift n_9 (THETA) as in run 1512
    eps_n9 = {}
    for u in e8.ROOTS:
        su = e8.mirror_root(e8.THETA, u)
        w_conj = invert_word(tilde_T(su)) + [(8, -1)] + tilde_T(u) + [(8, 1)]
        ro, so = apply_word(
            __import__("sims.run1506.run", fromlist=["C10"]).C10, w_conj, p0, 1
        )
        assert ro == p0
        eps_n9[u] = so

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
    assert v_9 == (0,) * 8

    U_exact = [q2_mat_scale(Q2_INV_SQRT2, q2_mat_from_int(M)) for M in UB_s + [U9_s]]
    for j in range(9):
        assert q2_mat_mul(U_exact[j], q2_mat_T(U_exact[j])) == q2_mat_eye(16)
        assert q2_mat_det(U_exact[j]) == Q2_ONE
    return U_exact


# ---------------------------------------------------------------------------
# Part 1: All 256 acyclic orientations (cuts) of EDGES9 in SO(16)
# ---------------------------------------------------------------------------
# Node indexing 1..9: nodes 1..8 are E8 nodes, node 9 is closing node (THETA)
EDGES9_1BASED = e8.EDGES + [(8, 9)]


def topo_orders_for_orient(orient, reverse_tie=False):
    """Topological order in evaluation order (node u before node w if edge is u -> w).
    Note: matches run 1516 where orient bit o=1 means a -> b and o=0 means b -> a (for EDGES9_1BASED).
    """
    nodes = list(range(1, 10))
    succ = defaultdict(list)
    indeg = {n: 0 for n in nodes}
    for (a, b), o in zip(EDGES9_1BASED, orient):
        u, w = (a, b) if o == 1 else (b, a)
        succ[u].append(w)
        indeg[w] += 1
    order = []
    ready = sorted((n for n in nodes if indeg[n] == 0), reverse=reverse_tie)
    while ready:
        n = ready.pop(0)
        order.append(n)
        for w in succ[n]:
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(w)
                ready.sort(reverse=reverse_tie)
    assert len(order) == 9
    return tuple(order)


def eval_U_word_dyadic(U_dy, order_1based):
    """Evaluation order: order_1based[0] applied first (rightmost), order_1based[-1] last (leftmost)."""
    cur = U_dy[order_1based[0] - 1]
    for j in order_1based[1:]:
        cur = _dyadic_mul(U_dy[j - 1], cur)
    return cur


def dyadic_pow(M, k):
    d = len(M[1])
    res = _dyadic_from_q2(q2_mat_eye(d))
    base = M
    e = k
    while e > 0:
        if e & 1:
            res = _dyadic_mul(res, base)
        base = _dyadic_mul(base, base)
        e >>= 1
    return res


def dyadic_to_q2_mat(m):
    s, A, B = m
    den = 1 << s
    d = len(A)
    return [[(F(A[i][j], den), F(B[i][j], den)) for j in range(d)] for i in range(d)]


def dyadic_charpoly_q2(m):
    """Exact characteristic polynomial over Q(sqrt(2)) via Newton identities using fast dyadic multiplication."""
    d = len(m[1])
    p = []
    cur = _dyadic_from_q2(q2_mat_eye(d))
    for _ in range(1, d + 1):
        cur = _dyadic_mul(cur, m)
        p.append(_dyadic_trace_q2(cur))
    e = [Q2_ONE]
    for k in range(1, d + 1):
        s = Q2_ZERO
        for i in range(1, k + 1):
            term = q2_mul(e[k - i], p[i - 1])
            s = q2_add(s, term) if (i - 1) % 2 == 0 else q2_sub(s, term)
        e.append(q2_div(s, q2(k)))
    return [e[k] if k % 2 == 0 else q2_neg(e[k]) for k in range(d + 1)]


def run_part1(U_exact):
    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    I16_dy = _dyadic_from_q2(q2_mat_eye(16))
    negI16_dy = _dyadic_from_q2(q2_mat_neg(q2_mat_eye(16)))

    # 1a. Verify ALL non-adjacent pairs in {1..9} commute with +1, and adjacent pairs braid
    adj_set = {tuple(sorted(e)) for e in EDGES9_1BASED}
    nonadj_comm_signs = Counter()
    adj_braid_signs = {}
    for i in range(9):
        for j in range(i + 1, 9):
            pair_1 = (i + 1, j + 1)
            if pair_1 not in adj_set:
                ab = _dyadic_mul(U_dy[i], U_dy[j])
                ba = _dyadic_mul(U_dy[j], U_dy[i])
                if ab == ba:
                    nonadj_comm_signs["+1"] += 1
                else:
                    neg_ba = _dyadic_mul(negI16_dy, ba)
                    nonadj_comm_signs["-1" if ab == neg_ba else "noncomm"] += 1
            else:
                aba = _dyadic_mul(U_dy[i], _dyadic_mul(U_dy[j], U_dy[i]))
                bab = _dyadic_mul(U_dy[j], _dyadic_mul(U_dy[i], U_dy[j]))
                if aba == bab:
                    adj_braid_signs[f"{pair_1}"] = "+1"
                elif aba == _dyadic_mul(negI16_dy, bab):
                    adj_braid_signs[f"{pair_1}"] = "-1"
                else:
                    adj_braid_signs[f"{pair_1}"] = "other"

    assert nonadj_comm_signs == {"+1": 28}  # C(9,2) - 8 = 36 - 8 = 28

    # 1b. Sweep all 256 orientations
    orient_to_mat = {}
    distinct_mats = set()
    topo_tie_break_matches = 0
    orders_counter = Counter()
    pow15_counter = Counter()
    pow30_counter = Counter()
    charpoly_counter = Counter()
    traces_1_to_6_counter = Counter()

    # Expected charpoly Phi_15 * Phi_30 from run 1512
    expected_cp = [
        q2(c) for c in [1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1]
    ]

    for orient in itertools.product((0, 1), repeat=8):
        ord_min = topo_orders_for_orient(orient, reverse_tie=False)
        ord_max = topo_orders_for_orient(orient, reverse_tie=True)
        M_min = eval_U_word_dyadic(U_dy, ord_min)
        M_max = eval_U_word_dyadic(U_dy, ord_max)
        if M_min == M_max:
            topo_tie_break_matches += 1
        assert M_min == M_max

        orient_to_mat[orient] = M_min
        distinct_mats.add(M_min)

        # Check exact order among divisors of 30 and check U^30
        p15 = dyadic_pow(M_min, 15)
        p30 = _dyadic_mul(p15, p15)
        pow15_counter["+I" if p15 == I16_dy else ("-I" if p15 == negI16_dy else "other")] += 1
        pow30_counter["+I" if p30 == I16_dy else ("-I" if p30 == negI16_dy else "other")] += 1

        # Exact order (check divisors of 30 if p30 == I, else scan up to 60)
        if p30 == I16_dy:
            ord_val = None
            for d in (1, 2, 3, 5, 6, 10, 15, 30):
                if dyadic_pow(M_min, d) == I16_dy:
                    ord_val = d
                    break
        else:
            cur = M_min
            ord_val = None
            for k in range(1, 61):
                if cur == I16_dy:
                    ord_val = k
                    break
                cur = _dyadic_mul(cur, M_min)
        orders_counter[ord_val] += 1

        cp = tuple(q2_str(c) for c in dyadic_charpoly_q2(M_min))
        charpoly_counter[cp] += 1

        # Also check first 6 traces
        trs = []
        cur = I16_dy
        for _ in range(6):
            cur = _dyadic_mul(cur, M_min)
            trs.append(q2_str(_dyadic_trace_q2(cur)))
        traces_1_to_6_counter[tuple(trs)] += 1

    # 1c. Verify source-to-sink conjugation graph connects ALL 256 orientations in SO(16)
    # Also check how flipping each edge conjugates or changes U_W9
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 1)  # wait: check EDGES9_1BASED=(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9)
    # In bip: F9={3,2,5,7,9} -> G9={1,4,6,8}:
    # (1,3): 3->1 (o=0); (3,4): 3->4 (o=1); (4,2): 2->4 (o=0); (4,5): 5->4 (o=0);
    # (5,6): 5->6 (o=1); (6,7): 7->6 (o=0); (7,8): 7->8 (o=1); (8,9): 9->8 (o=0)!
    # Note: in run 1516 edge 7 was (0, 8), so 0->8 was o=1; here edge 7 is (8, 9), so 9->8 is o=0!
    bip_orient_19 = (0, 1, 0, 0, 1, 0, 1, 0)
    ord_bip = topo_orders_for_orient(bip_orient_19)
    # Verify ord_bip matches {3,2,5,7,9} before {1,4,6,8} as an operator (after commuting non-adjacent nodes)
    UF9_dy_chk = eval_U_word_dyadic(U_dy, (3, 2, 5, 7, 9))
    UG9_dy_chk = eval_U_word_dyadic(U_dy, (1, 4, 6, 8))
    assert orient_to_mat[bip_orient_19] == _dyadic_mul(UG9_dy_chk, UF9_dy_chk)

    # BFS over source/sink flips from bip_orient_19
    visited_conj = {bip_orient_19}
    q_conj = deque([bip_orient_19])
    while q_conj:
        cur_o = q_conj.popleft()
        # Find sources (indeg == 0) and sinks (outdeg == 0)
        indeg = {n: 0 for n in range(1, 10)}
        outdeg = {n: 0 for n in range(1, 10)}
        inc_edges = defaultdict(list)
        for idx, ((a, b), bit) in enumerate(zip(EDGES9_1BASED, cur_o)):
            u, w = (a, b) if bit == 1 else (b, a)
            outdeg[u] += 1
            indeg[w] += 1
            inc_edges[u].append(idx)
            inc_edges[w].append(idx)
        M_cur = orient_to_mat[cur_o]
        for node in range(1, 10):
            if indeg[node] == 0 or outdeg[node] == 0:
                nxt_o = list(cur_o)
                for e_idx in inc_edges[node]:
                    nxt_o[e_idx] ^= 1
                nxt_o = tuple(nxt_o)
                # Verify exact conjugation by U_node in SO(16):
                # If node is source (indeg==0), node is rightmost in M_cur, so U_node * M_cur * U_node^T moves it to sink (leftmost)
                # If node is sink (outdeg==0), U_node^T * M_cur * U_node moves it to source
                M_nxt = orient_to_mat[nxt_o]
                Un = U_dy[node - 1]
                UnT = _dyadic_from_q2(q2_mat_T(U_exact[node - 1]))
                if indeg[node] == 0:
                    conj_M = _dyadic_mul(Un, _dyadic_mul(M_cur, UnT))
                else:
                    conj_M = _dyadic_mul(UnT, _dyadic_mul(M_cur, Un))
                assert conj_M == M_nxt
                if nxt_o not in visited_conj:
                    visited_conj.add(nxt_o)
                    q_conj.append(nxt_o)

    # 1d. Analyze U_F9 = U_3 U_2 U_5 U_7 U_9 and U_G9 = U_1 U_4 U_6 U_8
    UF9_dy = eval_U_word_dyadic(U_dy, (3, 2, 5, 7, 9))
    UG9_dy = eval_U_word_dyadic(U_dy, (1, 4, 6, 8))
    UF9 = dyadic_to_q2_mat(UF9_dy)
    UG9 = dyadic_to_q2_mat(UG9_dy)

    def analyze_unitary_q2(M, M_dy, name):
        # Order
        ord_m = None
        cur = I16_dy
        pow_info = {}
        for k in range(1, 17):
            cur = _dyadic_mul(cur, M_dy)
            if k in (1, 2, 4, 8):
                pow_info[f"pow_{k}_eq_plusI"] = (cur == I16_dy)
                pow_info[f"pow_{k}_eq_negI"] = (cur == negI16_dy)
                pow_info[f"pow_{k}_trace"] = q2_str(_dyadic_trace_q2(cur))
            if cur == I16_dy and ord_m is None:
                ord_m = k
                break
        # Finish powers up to 8 if ord_m < 8
        for k in (1, 2, 4, 8):
            if f"pow_{k}_trace" not in pow_info:
                pk = dyadic_pow(M_dy, k)
                pow_info[f"pow_{k}_eq_plusI"] = (pk == I16_dy)
                pow_info[f"pow_{k}_eq_negI"] = (pk == negI16_dy)
                pow_info[f"pow_{k}_trace"] = q2_str(_dyadic_trace_q2(pk))
        cp = charpoly_q2(M)
        # Check integer polynomial if all imaginary sqrt(2) coeffs are 0
        cp_is_int = all(c[1] == 0 and c[0].denominator == 1 for c in cp)
        cp_cyc = None
        if cp_is_int:
            cyc, rem = factor_cyclotomic([int(c[0]) for c in cp], 60)
            if rem == [1]:
                cp_cyc = {str(k): v for k, v in cyc.items()}
        return {
            "name": name,
            "order": ord_m,
            "powers": pow_info,
            "charpoly_Qsqrt2": [q2_str(c) for c in cp],
            "charpoly_cyclotomic_if_int": cp_cyc,
        }

    # Check UF9 and UG9 action on V_+ and V_-
    return {
        "EDGES9_1based": [list(e) for e in EDGES9_1BASED],
        "nonadjacent_pairs_all_plus1_commute": nonadj_comm_signs["+1"] == 28,
        "adjacent_pairs_braid_signs": adj_braid_signs,
        "all_256_topo_orders_invariant": topo_tie_break_matches == 256,
        "distinct_UW9_matrices_count": len(distinct_mats),
        "orders_across_256_cuts": dict(orders_counter),
        "UW9_pow15_across_256_cuts": dict(pow15_counter),
        "UW9_pow30_across_256_cuts": dict(pow30_counter),
        "charpoly_distinct_count": len(charpoly_counter),
        "charpoly_all_equal_Phi15_Phi30": list(charpoly_counter.keys()) == [tuple(q2_str(c) for c in expected_cp)],
        "traces_1_to_6_all_identical": len(traces_1_to_6_counter) == 1,
        "source_sink_conjugation_graph_reached": len(visited_conj),
        "UF9": analyze_unitary_q2(UF9, UF9_dy, "UF9 = U3*U2*U5*U7*U9"),
        "UG9": analyze_unitary_q2(UG9, UG9_dy, "UG9 = U1*U4*U6*U8"),
        "_UF9": UF9,
        "_UG9": UG9,
        "_UW9_bip": dyadic_to_q2_mat(orient_to_mat[bip_orient_19]),
    }


# ---------------------------------------------------------------------------
# Part 2: Exact tensor bases & Schmidt ranks / singular values
# ---------------------------------------------------------------------------
def build_tensor_basis_D5_x_A3(ctx, U_exact):
    """Build exact 16x16 unitary change-of-basis matrix P (columns = new basis states)
    from Basis B to (|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3} over Q(sqrt(2), i).
    """
    rho_B_q_coset = ctx["rho_B_q_coset"]
    rho_B_q_root = ctx["rho_B_q_root"]
    c_PF = ctx["c_PF"]

    PF_mat = sp_to_mat(rho_B_q_coset[c_PF])
    plus_idx = [i for i in range(16) if PF_mat[i][i] == 1]
    minus_idx = [i for i in range(16) if PF_mat[i][i] == -1]
    assert len(plus_idx) == 8 and len(minus_idx) == 8

    def restrict8(M_int, idxs):
        return qc_mat_from_int([[M_int[i][j] for j in idxs] for i in idxs])

    # D_5 elements on 16D:
    # Let's pick Z_D (q=0), X_D (q=0, anticommutes with Z_D), i_D (q=1), j_D (q=1, anticommutes with i_D)
    # inside span(alpha_1..alpha_5) \ {0, c_PF}
    a1, a2, a3, a4, a5 = [e8.node(i) for i in range(5)]
    c_ZD = tuple((a1[k] + a4[k]) % 2 for k in range(8))
    c_XD = tuple((a1[k] + a2[k] + a3[k]) % 2 for k in range(8))
    # Verify c_ZD and c_XD commute with {a7, a8, THETA} and c_PF, have q=0, and anticommute with each other
    from sims.run1512.run import q_e8
    assert q_e8(c_ZD) == 0 and q_e8(c_XD) == 0 and pair_mod2(c_ZD, c_XD) == 1
    assert pair_mod2(c_ZD, c_PF) == 0 and pair_mod2(c_XD, c_PF) == 0

    # Find (c_iD, c_jD) in span(a1..a5) commuting with c_ZD, c_XD, c_PF, with q=1 and anticommuting
    d5_span = []
    for mask in range(32):
        v = [0] * 8
        for b in range(5):
            if (mask >> b) & 1:
                nb = e8.node(b)
                for k in range(8):
                    v[k] ^= nb[k]
        d5_span.append(tuple(v))
    d5_span = sorted(set(d5_span))
    cent_ZX = [
        c for c in d5_span
        if any(c) and c != c_PF
        and pair_mod2(c, c_ZD) == 0 and pair_mod2(c, c_XD) == 0
    ]
    c_iD = next(c for c in cent_ZX if q_e8(c) == 1)
    c_jD = next(c for c in cent_ZX if q_e8(c) == 1 and pair_mod2(c, c_iD) == 1)

    ZD_16 = sp_to_mat(rho_B_q_coset[c_ZD])
    XD_16 = sp_to_mat(rho_B_q_coset[c_XD])
    iD_16 = sp_to_mat(rho_B_q_coset[c_iD])
    jD_16 = sp_to_mat(rho_B_q_coset[c_jD])

    A7_16 = sp_to_mat(rho_B_q_root[e8.node(6)])
    A8_16 = sp_to_mat(rho_B_q_root[e8.node(7)])

    # Check exact squares & anticommutation on 16D
    I16 = mat_eye(16)
    assert mat_mul(ZD_16, ZD_16) == I16 and mat_mul(XD_16, XD_16) == I16
    assert mat_mul(iD_16, iD_16) == mat_neg(I16) and mat_mul(jD_16, jD_16) == mat_neg(I16)
    # Check if iD_16 and jD_16 commute with ZD_16, XD_16
    assert mat_mul(iD_16, ZD_16) == mat_mul(ZD_16, iD_16)
    assert mat_mul(iD_16, XD_16) == mat_mul(XD_16, iD_16)
    assert mat_mul(jD_16, ZD_16) == mat_mul(ZD_16, jD_16)
    assert mat_mul(jD_16, XD_16) == mat_mul(XD_16, jD_16)

    def build_half_basis(idxs):
        ZD = restrict8(ZD_16, idxs)
        XD = restrict8(XD_16, idxs)
        iD = restrict8(iD_16, idxs)
        jD = restrict8(jD_16, idxs)
        A7 = restrict8(A7_16, idxs)
        A8 = restrict8(A8_16, idxs)

        I8 = qc_mat_eye(8)
        # Joint (+1, +i, +i) eigenspace of (ZD, iD, A7):
        # (ZD - I) v = 0, (iD - i I) v = 0, (A7 - i I) v = 0
        rows = []
        for M, lam in [(ZD, QC_ONE), (iD, QC_I), (A7, QC_I)]:
            for r in range(8):
                row = [qc_sub(M[r][c], lam if r == c else QC_ZERO) for c in range(8)]
                rows.append(row)
        ns = qc_nullspace(rows)
        assert len(ns) == 1
        v0 = ns[0]
        # Normalize v0 over Q(sqrt(2), i): check norm^2
        n2 = qc_vec_inner(v0, v0)
        assert n2[2] == 0 and n2[3] == 0 and n2[1] == 0  # rational norm^2!
        # Let's check what n2[0] is so we can normalize cleanly!
        # Usually n2[0] is a power of 2 or 2^k; let's normalize by exact sqrt if needed
        #Wait: if n2[0] is 2 or 4 or 8 or 1/2, etc.:
        num_sq = n2[0]
        # Write num_sq = r^2 or 2 * r^2
        def exact_sqrt_q2(frac):
            assert frac > 0
            # Check if rational square
            rn = math.isqrt(frac.numerator)
            rd = math.isqrt(frac.denominator)
            if rn * rn == frac.numerator and rd * rd == frac.denominator:
                return (F(rn, rd), F(0), F(0), F(0))
            # Check 2 * frac rational square
            f2 = frac * 2
            rn2 = math.isqrt(f2.numerator)
            rd2 = math.isqrt(f2.denominator)
            if rn2 * rn2 == f2.numerator and rd2 * rd2 == f2.denominator:
                # sqrt(frac) = sqrt(f2) / sqrt(2) = (rn2 / (2*rd2)) * sqrt(2)
                return (F(0), F(rn2, 2 * rd2), F(0), F(0))
            raise ValueError(f"Non-Q(sqrt(2)) norm: {frac}")

        norm_v0 = exact_sqrt_q2(num_sq)
        v0 = qc_vec_scale(qc_div(QC_ONE, norm_v0), v0)
        assert qc_vec_inner(v0, v0) == QC_ONE

        cols = []
        for a0 in (0, 1):
            for a1 in (0, 1):
                for b in (0, 1):
                    w = v0
                    if b:
                        w = qc_mat_vec(A8, w)
                    if a1:
                        w = qc_mat_vec(jD, w)
                    if a0:
                        w = qc_mat_vec(XD, w)
                    cols.append(w)

        # Embed into 16D (columns of 16x8 matrix)
        emb = [[QC_ZERO] * 8 for _ in range(16)]
        for local_r, global_r in enumerate(idxs):
            for c_idx in range(8):
                emb[global_r][c_idx] = cols[c_idx][local_r]
        return emb

    emb_plus = build_half_basis(plus_idx)
    emb_minus = build_half_basis(minus_idx)

    # Full 16x16 unitary P: columns 0..7 = V_+ (|0>|a>|b>), columns 8..15 = V_- (|1>|a>|b>)
    P = [emb_plus[r] + emb_minus[r] for r in range(16)]
    PH = qc_mat_conj_T(P)
    assert qc_mat_mul(PH, P) == qc_mat_eye(16)
    assert qc_mat_mul(P, PH) == qc_mat_eye(16)
    return P, PH, plus_idx, minus_idx


def extract_tensor_factor(M8, dimA, dimB):
    """Given 8x8 matrix on C^{dimA} tensor C^{dimB}, verify if M8 == A tensor I_B or I_A tensor B."""
    # Check A tensor I_B: M8[a1*dimB + b1][a2*dimB + b2] == A[a1][a2] * delta(b1, b2)
    is_A_only = True
    A = [[QC_ZERO] * dimA for _ in range(dimA)]
    for a1 in range(dimA):
        for a2 in range(dimA):
            val = M8[a1 * dimB][a2 * dimB]
            A[a1][a2] = val
            for b1 in range(dimB):
                for b2 in range(dimB):
                    expected = val if b1 == b2 else QC_ZERO
                    if M8[a1 * dimB + b1][a2 * dimB + b2] != expected:
                        is_A_only = False
    is_B_only = True
    B = [[QC_ZERO] * dimB for _ in range(dimB)]
    for b1 in range(dimB):
        for b2 in range(dimB):
            val = M8[b1][b2]
            B[b1][b2] = val
            for a1 in range(dimA):
                for a2 in range(dimA):
                    expected = val if a1 == a2 else QC_ZERO
                    if M8[a1 * dimB + b1][a2 * dimB + b2] != expected:
                        is_B_only = False
    return (A if is_A_only else None), (B if is_B_only else None)


def build_tensor_basis_14_x_69(ctx):
    """Build exact 16x16 unitary change-of-basis matrix P_44 from Basis B to C^4_{1..4} tensor C^4_{6..9}."""
    from sims.run1512.run import q_e8
    rho_B_q_coset = ctx["rho_B_q_coset"]

    def get_quadruple(node_indices):
        span = []
        for mask in range(16):
            v = [0] * 8
            for b, nidx in enumerate(node_indices):
                if (mask >> b) & 1:
                    nb = e8.node(nidx) if nidx < 8 else e8.THETA
                    for k in range(8):
                        v[k] ^= (nb[k] & 1)
            span.append(tuple(v))
        span = sorted(set(span))
        assert len(span) == 16
        # Pick Z (q=0), X (q=0, anticommuting), and iQ, jQ (q=1, anticommuting) in centralizer of {Z, X}
        q0s = [c for c in span if any(c) and q_e8(c) == 0]
        cZ = q0s[0]
        cX = next(c for c in q0s if pair_mod2(c, cZ) == 1)
        cent = [c for c in span if any(c) and pair_mod2(c, cZ) == 0 and pair_mod2(c, cX) == 0]
        c_iQ = next(c for c in cent if q_e8(c) == 1)
        c_jQ = next(c for c in cent if q_e8(c) == 1 and pair_mod2(c, c_iQ) == 1)
        return (
            qc_mat_from_int(sp_to_mat(rho_B_q_coset[cZ])),
            qc_mat_from_int(sp_to_mat(rho_B_q_coset[cX])),
            qc_mat_from_int(sp_to_mat(rho_B_q_coset[c_iQ])),
            qc_mat_from_int(sp_to_mat(rho_B_q_coset[c_jQ])),
        )

    Z1, X1, iQ1, jQ1 = get_quadruple([0, 1, 2, 3])
    Z2, X2, iQ2, jQ2 = get_quadruple([5, 6, 7, 8])

    rows = []
    for M, lam in [(Z1, QC_ONE), (iQ1, QC_I), (Z2, QC_ONE), (iQ2, QC_I)]:
        for r in range(16):
            rows.append([qc_sub(M[r][c], lam if r == c else QC_ZERO) for c in range(16)])
    ns = qc_nullspace(rows)
    assert len(ns) == 1
    v0 = ns[0]
    n2 = qc_vec_inner(v0, v0)
    assert n2[2] == 0 and n2[3] == 0 and n2[1] == 0
    frac = n2[0]
    rn = math.isqrt(frac.numerator)
    rd = math.isqrt(frac.denominator)
    if rn * rn == frac.numerator and rd * rd == frac.denominator:
        norm_v0 = (F(rn, rd), F(0), F(0), F(0))
    else:
        f2 = frac * 2
        rn2 = math.isqrt(f2.numerator)
        rd2 = math.isqrt(f2.denominator)
        assert rn2 * rn2 == f2.numerator and rd2 * rd2 == f2.denominator
        norm_v0 = (F(0), F(rn2, 2 * rd2), F(0), F(0))
    v0 = qc_vec_scale(qc_div(QC_ONE, norm_v0), v0)

    cols = []
    for a0 in (0, 1):
        for a1 in (0, 1):
            for b0 in (0, 1):
                for b1 in (0, 1):
                    w = v0
                    if b1:
                        w = qc_mat_vec(jQ2, w)
                    if b0:
                        w = qc_mat_vec(X2, w)
                    if a1:
                        w = qc_mat_vec(jQ1, w)
                    if a0:
                        w = qc_mat_vec(X1, w)
                    cols.append(w)
    P44 = [[cols[c][r] for c in range(16)] for r in range(16)]
    P44H = qc_mat_conj_T(P44)
    assert qc_mat_mul(P44H, P44) == qc_mat_eye(16)
    return P44, P44H


def state_schmidt_analysis(vec16, dA, dB, label=""):
    """Compute exact Schmidt rank and exact eigenvalues of reduced density matrix rho_min over Q(sqrt(2), i)."""
    assert len(vec16) == dA * dB
    # Reshape vec16[a * dB + b] -> Psi[a][b]
    Psi = [[vec16[a * dB + b] for b in range(dB)] for a in range(dA)]
    rank = qc_rank(Psi)
    if dA <= dB:
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
    else:
        R = qc_mat_mul(qc_mat_conj_T(Psi), Psi)
    cp = qc_charpoly_q2_hermitian(R)
    # Also compute floating-point eigenvalues for readable entropy
    # Using trace of R = 1 check
    tr = sum(qc_to_complex(R[i][i]).real for i in range(len(R)))
    assert abs(tr - 1.0) < 1e-12
    # Exact algebraic check for 2x2 or simple 4x4 spectra
    return {
        "label": label,
        "dims": [dA, dB],
        "schmidt_rank": rank,
        "rho_charpoly_Qsqrt2": [q2_str(c) for c in cp],
    }


def op_schmidt_analysis(M16, dA, dB, label=""):
    """Exact operator Schmidt rank and squared singular values of 16x16 operator M across A | B."""
    assert len(M16) == dA * dB
    # Reshape M16[(a1*dB + b1)][(a2*dB + b2)] -> Op[(a1, a2)][(b1, b2)]
    Op = []
    for a1 in range(dA):
        for a2 in range(dA):
            row = []
            for b1 in range(dB):
                for b2 in range(dB):
                    row.append(M16[a1 * dB + b1][a2 * dB + b2])
            Op.append(row)
    rank = qc_rank(Op)
    if len(Op) <= len(Op[0]):
        G = qc_mat_mul(Op, qc_mat_conj_T(Op))
    else:
        G = qc_mat_mul(qc_mat_conj_T(Op), Op)
    cp = qc_charpoly_q2_hermitian(G)
    return {
        "label": label,
        "dims": [dA, dB],
        "op_schmidt_rank": rank,
        "gram_charpoly_Qsqrt2": [q2_str(c) for c in cp],
    }


def permute_tensor_factors_2_4_2_to_4_4(M_pf_d5_a3):
    """Reorder basis (pf, a, b) [idx = 8*pf + 2*a + b] -> (a, pf, b) [idx = 4*a + 2*pf + b]
    so we can directly inspect D_5 | (P_F, A_3) bipartition!
    """
    perm = [8 * pf + 2 * a + b for a in range(4) for pf in range(2) for b in range(2)]
    return [[M_pf_d5_a3[perm[i]][perm[j]] for j in range(16)] for i in range(16)]


def permute_vec_2_4_2_to_4_4(v_pf_d5_a3):
    perm = [8 * pf + 2 * a + b for a in range(4) for pf in range(2) for b in range(2)]
    return [v_pf_d5_a3[perm[i]] for i in range(16)]


def run_part2(ctx, U_exact, p1):
    rho_B_q_root = ctx["rho_B_q_root"]
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    def split_blocks(M16):
        Vpp = [row[:8] for row in M16[:8]]
        Vpm = [row[8:] for row in M16[:8]]
        Vmp = [row[:8] for row in M16[8:]]
        Vmm = [row[8:] for row in M16[8:]]
        return Vpp, Vpm, Vmp, Vmm

    # 2a. Verify U_1..U_5 and hat{T}_{1..5} act as M_D5 tensor I_2 on BOTH V_+ and V_-
    #     and U_7, U_8, U_9 and hat{T}_{7,8,THETA} act as I_4 tensor M_A3 on BOTH V_+ and V_-!
    d5_check = {}
    for idx in range(5):
        U_tb = to_tb(U_exact[idx])
        T_tb = to_tb(q2_mat_from_int(sp_to_mat(rho_B_q_root[e8.node(idx)])))
        for tag, M in [(f"U_{idx+1}", U_tb), (f"T_{idx+1}", T_tb)]:
            pp, pm, mp, mm = split_blocks(M)
            assert all(qc_is_zero(x) for r in pm for x in r)
            assert all(qc_is_zero(x) for r in mp for x in r)
            Ap, _ = extract_tensor_factor(pp, 4, 2)
            Am, _ = extract_tensor_factor(mm, 4, 2)
            assert Ap is not None and Am is not None
            d5_check[tag] = {"Vplus_eq_Vminus": (Ap == Am)}

    a3_check = {}
    a3_mats_plus = {}
    a3_mats_minus = {}
    for idx, r_e8 in [(6, e8.node(6)), (7, e8.node(7)), (8, e8.THETA)]:
        U_tb = to_tb(U_exact[idx])
        T_tb = to_tb(q2_mat_from_int(sp_to_mat(rho_B_q_root[r_e8])))
        for tag, M in [(f"U_{idx+1}", U_tb), (f"T_{idx+1 if idx < 8 else 9}", T_tb)]:
            pp, pm, mp, mm = split_blocks(M)
            assert all(qc_is_zero(x) for r in pm for x in r)
            assert all(qc_is_zero(x) for r in mp for x in r)
            _, Bp = extract_tensor_factor(pp, 4, 2)
            _, Bm = extract_tensor_factor(mm, 4, 2)
            assert Bp is not None and Bm is not None
            a3_check[tag] = {"Vplus_eq_Vminus": (Bp == Bm)}
            a3_mats_plus[tag] = Bp
            a3_mats_minus[tag] = Bm

    # 2b. Express U_6 and hat{T}_6 and U_W9 in the tensor basis!
    U6_tb = to_tb(U_exact[5])
    T6_tb = to_tb(q2_mat_from_int(sp_to_mat(rho_B_q_root[e8.node(5)])))
    UW9_tb = to_tb(p1["_UW9_bip"])

    # Check operator Schmidt ranks of U_6, T_6, U_W9 across:
    # (1) (P_F, D_5) | A_3  (dims 8 x 2)
    # (2) D_5 | (P_F, A_3)  (dims 4 x 4)
    # (3) P_F | (D_5, A_3)  (dims 2 x 8)
    U6_perm_44 = permute_tensor_factors_2_4_2_to_4_4(U6_tb)
    T6_perm_44 = permute_tensor_factors_2_4_2_to_4_4(T6_tb)
    UW9_perm_44 = permute_tensor_factors_2_4_2_to_4_4(UW9_tb)

    op_schmidt = {
        "U6_PF_D5_vs_A3": op_schmidt_analysis(U6_tb, 8, 2, "U6 across (PF,D5)|A3"),
        "U6_D5_vs_PF_A3": op_schmidt_analysis(U6_perm_44, 4, 4, "U6 across D5|(PF,A3)"),
        "U6_PF_vs_D5_A3": op_schmidt_analysis(U6_tb, 2, 8, "U6 across PF|(D5,A3)"),
        "T6_PF_D5_vs_A3": op_schmidt_analysis(T6_tb, 8, 2, "T6 across (PF,D5)|A3"),
        "T6_D5_vs_PF_A3": op_schmidt_analysis(T6_perm_44, 4, 4, "T6 across D5|(PF,A3)"),
        "UW9_PF_D5_vs_A3": op_schmidt_analysis(UW9_tb, 8, 2, "UW9 across (PF,D5)|A3"),
        "UW9_D5_vs_PF_A3": op_schmidt_analysis(UW9_perm_44, 4, 4, "UW9 across D5|(PF,A3)"),
    }

    # Check T6_tb off-diagonal blocks V_- <- V_+ (`mp` block) as D_5 tensor A_3!
    _, T6_pm, T6_mp, _ = split_blocks(T6_tb)
    T6_mp_op = op_schmidt_analysis(T6_mp, 4, 2, "T6(V+ -> V-) across D5|A3")

    # Apply U_6 to all 8 product states |+> |a> |b> (cols 0..7 of identity in tensor basis)
    # and all 8 product states |-> |a> |b> (cols 8..15)
    # Measure Schmidt rank across (PF, D5) | A3 AND D5 | (PF, A3), AND also check V_+ and V_- pieces!
    prod_state_ranks_PFD5_A3 = Counter()
    prod_state_ranks_D5_PFA3 = Counter()
    prod_state_rhos_PFD5_A3 = Counter()
    sample_U6_on_00 = None
    for idx in range(16):
        col = [U6_tb[r][idx] for r in range(16)]
        s1 = state_schmidt_analysis(col, 8, 2, f"U6|{idx}> (PF,D5)|A3")
        s2 = state_schmidt_analysis(permute_vec_2_4_2_to_4_4(col), 4, 4, f"U6|{idx}> D5|(PF,A3)")
        prod_state_ranks_PFD5_A3[s1["schmidt_rank"]] += 1
        prod_state_ranks_D5_PFA3[s2["schmidt_rank"]] += 1
        prod_state_rhos_PFD5_A3[tuple(s1["rho_charpoly_Qsqrt2"])] += 1
        if idx == 0:
            sample_U6_on_00 = {
                "nonzero_components_in_tensor_basis": [
                    {"idx_pf_a_b": [r >> 3, (r >> 1) & 3, r & 1], "amp": qc_str(col[r])}
                    for r in range(16) if not qc_is_zero(col[r])
                ],
                "PFD5_vs_A3": s1,
                "D5_vs_PFA3": s2,
            }

    # Also test U_6 on generic equal superposition in C^4 x C^2: |+> tensor ((|0>+|1>)/sqrt(2)) tensor ((|0>+|1>)/sqrt(2))
    # wait: (|0>+|1>) needs 1/2 factor: |+> tensor ((|0>+|1>)/sqrt(2)) tensor ((|0>+|1>)/sqrt(2)) = (1/2) sum
    half = (F(1, 2), F(0), F(0), F(0))
    psi_had = [QC_ZERO] * 16
    for a in (0, 1):
        for b in (0, 1):
            psi_had[2 * a + b] = half
    u6_had = qc_mat_vec(U6_tb, psi_had)
    u6_had_s1 = state_schmidt_analysis(u6_had, 8, 2, "U6(|+> (|0>+|1>)/s2 (|0>+|1>)/s2) (PF,D5)|A3")
    u6_had_s2 = state_schmidt_analysis(permute_vec_2_4_2_to_4_4(u6_had), 4, 4, "U6(|+> (|0>+|1>)/s2 (|0>+|1>)/s2) D5|(PF,A3)")

    # 2c. {1..4} | {6,7,8,9} ("D_4 | A_4" of run 1514) tensor basis, U_6, and |12> vs U_6 |12>
    P44, P44H = build_tensor_basis_14_x_69(ctx)

    def to_44(M_q2):
        return qc_mat_mul(P44H, qc_mat_mul(qc_mat_from_q2(M_q2), P44))

    # Verify U_1..U_4 act as M_4 tensor I_4, and U_6..U_9 act as I_4 tensor N_4!
    fac14_ok = []
    for idx in range(4):
        A4_l, _ = extract_tensor_factor(to_44(U_exact[idx]), 4, 4)
        assert A4_l is not None
        fac14_ok.append(idx + 1)
    fac69_ok = []
    for idx in (5, 6, 7, 8):
        _, B4_r = extract_tensor_factor(to_44(U_exact[idx]), 4, 4)
        assert B4_r is not None
        fac69_ok.append(idx + 1)

    U5_44 = to_44(U_exact[4])
    U6_44 = to_44(U_exact[5])
    UW9_44 = to_44(p1["_UW9_bip"])

    op_schmidt_44 = {
        "U6_14_vs_69": op_schmidt_analysis(U6_44, 4, 4, "U6 across {1..4}|{6..9}"),
        "U5_14_vs_69": op_schmidt_analysis(U5_44, 4, 4, "U5 across {1..4}|{6..9}"),
        "UW9_14_vs_69": op_schmidt_analysis(UW9_44, 4, 4, "UW9 across {1..4}|{6..9}"),
    }

    # Check Basis B state |12> and U_6 |12> across BOTH (PF, D5)|A3, D5|(PF, A3), and {1..4}|{6..9}!
    e12_B = [QC_ONE if i == 12 else QC_ZERO for i in range(16)]
    u6_e12_B = qc_mat_vec(qc_mat_from_q2(U_exact[5]), e12_B)

    e12_tb = qc_mat_vec(PH, e12_B)
    u6_e12_tb = qc_mat_vec(PH, u6_e12_B)
    e12_44 = qc_mat_vec(P44H, e12_B)
    u6_e12_44 = qc_mat_vec(P44H, u6_e12_B)

    ket12_analysis = {
        "ket12_PFD5_vs_A3": state_schmidt_analysis(e12_tb, 8, 2, "|12> (PF,D5)|A3"),
        "ket12_D5_vs_PFA3": state_schmidt_analysis(permute_vec_2_4_2_to_4_4(e12_tb), 4, 4, "|12> D5|(PF,A3)"),
        "ket12_14_vs_69": state_schmidt_analysis(e12_44, 4, 4, "|12> {1..4}|{6..9}"),
        "U6_ket12_PFD5_vs_A3": state_schmidt_analysis(u6_e12_tb, 8, 2, "U6|12> (PF,D5)|A3"),
        "U6_ket12_D5_vs_PFA3": state_schmidt_analysis(permute_vec_2_4_2_to_4_4(u6_e12_tb), 4, 4, "U6|12> D5|(PF,A3)"),
        "U6_ket12_14_vs_69": state_schmidt_analysis(u6_e12_44, 4, 4, "U6|12> {1..4}|{6..9}"),
    }

    # Also check ALL 16 Basis B computational states |0>..|15> and U_6 |t> across {1..4}|{6..9} and (PF, D5)|A3
    all_t_14_69 = Counter(
        state_schmidt_analysis(qc_mat_vec(P44H, [QC_ONE if i == t else QC_ZERO for i in range(16)]), 4, 4)["schmidt_rank"]
        for t in range(16)
    )
    all_t_PFD5_A3 = Counter(
        state_schmidt_analysis(qc_mat_vec(PH, [QC_ONE if i == t else QC_ZERO for i in range(16)]), 8, 2)["schmidt_rank"]
        for t in range(16)
    )
    all_U6t_PFD5_A3 = Counter(
        state_schmidt_analysis(qc_mat_vec(PH, qc_mat_vec(qc_mat_from_q2(U_exact[5]), [QC_ONE if i == t else QC_ZERO for i in range(16)])), 8, 2)["schmidt_rank"]
        for t in range(16)
    )

    # Also inspect UF9 and UG9 on V_+ vs V_-
    def block_frob_norm_sq(blk):
        tot = Q2_ZERO
        for row in blk:
            for x in row:
                nx = qc_mul(qc_conj(x), x)
                tot = q2_add(tot, qc_to_q2(nx))
        return q2_str(tot)

    def half_block_info(M8, name):
        # Exact trace, order, and charpoly over Q(sqrt(2), i) -> traces in Q(sqrt(2))
        I8 = qc_mat_eye(8)
        negI8 = [[qc_neg(x) for x in r] for r in I8]
        cur = I8
        ord_h = None
        sq_info = None
        for k in range(1, 17):
            cur = qc_mat_mul(cur, M8)
            if k == 2:
                sq_info = "+I" if cur == I8 else ("-I" if cur == negI8 else "other")
            if cur == I8 and ord_h is None:
                ord_h = k
                break
        tr = qc_mat_trace(M8)
        # Charpoly over Q(sqrt(2))? Wait: M8 is unitary over Q(sqrt(2), i), check if traces lie in Q(sqrt(2))
        traces8 = []
        cur = I8
        for _ in range(8):
            cur = qc_mat_mul(cur, M8)
            traces8.append(qc_str(qc_mat_trace(cur)))
        return {
            "name": name,
            "order": ord_h,
            "square": sq_info,
            "trace": qc_str(tr),
            "traces_1_to_8": traces8,
        }

    UF9_tb = to_tb(p1["_UF9"])
    UG9_tb = to_tb(p1["_UG9"])
    uf_pp, uf_pm, uf_mp, uf_mm = split_blocks(UF9_tb)
    ug_pp, ug_pm, ug_mp, ug_mm = split_blocks(UG9_tb)
    uf9_ug9_halves = {
        "UF9_block_norms_sq": {
            "pp": block_frob_norm_sq(uf_pp),
            "pm": block_frob_norm_sq(uf_pm),
            "mp": block_frob_norm_sq(uf_mp),
            "mm": block_frob_norm_sq(uf_mm),
        },
        "UG9_block_norms_sq": {
            "pp": block_frob_norm_sq(ug_pp),
            "pm": block_frob_norm_sq(ug_pm),
            "mp": block_frob_norm_sq(ug_mp),
            "mm": block_frob_norm_sq(ug_mm),
        },
        "UF9_on_Vplus": half_block_info(uf_pp, "UF9|_V+"),
        "UF9_on_Vminus": half_block_info(uf_mm, "UF9|_V-"),
    }

    return {
        "UF9_and_UG9_on_Vplus_Vminus": uf9_ug9_halves,
        "D5_factors_as_M_tensor_I2_on_both_halves": d5_check,
        "A3_factors_as_I4_tensor_M_on_both_halves": a3_check,
        "A3_2x2_generators_Vplus": {k: [[qc_str(x) for x in r] for r in v] for k, v in a3_mats_plus.items()},
        "A3_2x2_generators_Vminus": {k: [[qc_str(x) for x in r] for r in v] for k, v in a3_mats_minus.items()},
        "operator_schmidt_D5_A3": op_schmidt,
        "T6_Vplus_to_Vminus_op_schmidt": T6_mp_op,
        "U6_on_all_16_product_basis_states": {
            "ranks_PFD5_vs_A3": dict(prod_state_ranks_PFD5_A3),
            "ranks_D5_vs_PFA3": dict(prod_state_ranks_D5_PFA3),
            "rho_charpolys_PFD5_vs_A3": {str(list(k)): v for k, v in prod_state_rhos_PFD5_A3.items()},
            "sample_U6_on_plus_0_0": sample_U6_on_00,
            "U6_on_hadamard_product_state": {"PFD5_vs_A3": u6_had_s1, "D5_vs_PFA3": u6_had_s2},
        },
        "factorization_1to4_vs_6to9": {
            "U1_to_U4_act_as_M4_tensor_I4": fac14_ok,
            "U6_to_U9_act_as_I4_tensor_N4": fac69_ok,
            "operator_schmidt": op_schmidt_44,
        },
        "BasisB_ket12_and_U6_ket12": ket12_analysis,
        "all_16_BasisB_states_ranks": {
            "t_across_14_vs_69": dict(all_t_14_69),
            "t_across_PFD5_vs_A3": dict(all_t_PFD5_A3),
            "U6t_across_PFD5_vs_A3": dict(all_U6t_PFD5_A3),
        },
        "_a3_mats_plus": a3_mats_plus,
        "_a3_mats_minus": a3_mats_minus,
    }


# ---------------------------------------------------------------------------
# Part 3: 2O -> S_4 on C^2_{A_3} vs E8's 4 matter copies
# ---------------------------------------------------------------------------
def run_part3(p2):
    # 3a. Enumerate 2O = <U_7, U_8, U_9> on C^2_{A_3} (V_+ and V_-)
    def enum_2O(mats_dict):
        I2 = qc_mat_eye(2)
        negI2 = [[qc_neg(x) for x in row] for row in I2]
        gens = [mats_dict["U_7"], mats_dict["U_8"], mats_dict["U_9"]]
        gens_all = gens + [qc_mat_conj_T(g) for g in gens]
        elems = {qc_mat_key(I2): I2}
        words = {qc_mat_key(I2): ()}
        q = deque([I2])
        while q:
            cur = q.popleft()
            cw = words[qc_mat_key(cur)]
            for idx, g in enumerate(gens_all):
                nxt = qc_mat_mul(g, cur)
                k = qc_mat_key(nxt)
                if k not in elems:
                    elems[k] = nxt
                    lbl = ("U7", "U8", "U9", "U7^-1", "U8^-1", "U9^-1")[idx]
                    words[k] = cw + (lbl,)
                    q.append(nxt)
        assert len(elems) == 48
        # Verify det == +1 for all 48 elements (2O subset SU(2))
        for M in elems.values():
            det = qc_sub(qc_mul(M[0][0], M[1][1]), qc_mul(M[0][1], M[1][0]))
            assert det == QC_ONE

        # Compute conjugacy classes, element orders, traces
        keys = list(elems.keys())
        seen = set()
        classes = []
        for k in keys:
            if k in seen:
                continue
            M = elems[k]
            orb = set()
            for gk in keys:
                G = elems[gk]
                GH = qc_mat_conj_T(G)
                C = qc_mat_mul(G, qc_mat_mul(M, GH))
                ck = qc_mat_key(C)
                orb.add(ck)
            seen |= orb
            # Order of M
            ord_m = 1
            cur = M
            while cur != I2:
                cur = qc_mat_mul(cur, M)
                ord_m += 1
            tr = qc_add(M[0][0], M[1][1])
            classes.append({
                "size": len(orb),
                "order": ord_m,
                "trace": qc_str(tr),
                "rep_word": list(reversed(words[k])),  # eval order
                "members": orb,
            })

        # Compute exact homomorphism 2O -> S_4 by conjugation on the 4 Sylow-3 subgroups!
        # Find all elements of order 3; pair g and g^{-1} to get the 4 Sylow-3 subgroups
        ord3 = [k for k in keys if qc_mat_mul(elems[k], qc_mat_mul(elems[k], elems[k])) == I2 and elems[k] != I2]
        assert len(ord3) == 8
        sylow3 = []
        used3 = set()
        for k in ord3:
            if k in used3:
                continue
            inv_k = qc_mat_key(qc_mat_conj_T(elems[k]))
            sylow3.append(frozenset([k, inv_k]))
            used3.add(k)
            used3.add(inv_k)
        assert len(sylow3) == 4

        def to_s4(M):
            MH = qc_mat_conj_T(M)
            perm = []
            for s3 in sylow3:
                rep = elems[next(iter(s3))]
                img = qc_mat_key(qc_mat_mul(M, qc_mat_mul(rep, MH)))
                idx = next(i for i, t in enumerate(sylow3) if img in t)
                perm.append(idx + 1)
            return tuple(perm)

        def cycle_type(perm):
            seen_p = set()
            lens = []
            for i in range(4):
                if i + 1 in seen_p:
                    continue
                cur = i + 1
                ln = 0
                while cur not in seen_p:
                    seen_p.add(cur)
                    cur = perm[cur - 1]
                    ln += 1
                lens.append(ln)
            return tuple(sorted(lens, reverse=True))

        # Verify homomorphism property and kernel {+-I}
        s4_images = set()
        kernel = []
        for k, M in elems.items():
            p = to_s4(M)
            s4_images.add(p)
            if p == (1, 2, 3, 4):
                kernel.append("I" if M == I2 else ("-I" if M == negI2 else "other"))
        assert len(s4_images) == 24 and sorted(kernel) == ["-I", "I"]

        class_table = []
        for cls in sorted(classes, key=lambda c: (c["order"], c["trace"])):
            rep_k = next(iter(cls["members"]))
            p = to_s4(elems[rep_k])
            ct = cycle_type(p)
            class_table.append({
                "size": cls["size"],
                "order_in_2O": cls["order"],
                "trace_on_C2": cls["trace"],
                "S4_cycle_type": list(ct),
                "sample_eval_word": cls["rep_word"],
            })

        # Images of U7, U8, U9, T7, T8, T9, and U7*U8*U7
        special = {}
        for name, M in [
            ("U_7", mats_dict["U_7"]),
            ("U_8", mats_dict["U_8"]),
            ("U_9", mats_dict["U_9"]),
            ("T_7", mats_dict["T_7"]),
            ("T_8", mats_dict["T_8"]),
            ("T_9", mats_dict["T_9"]),
            ("U_7*U_8*U_7", qc_mat_mul(mats_dict["U_7"], qc_mat_mul(mats_dict["U_8"], mats_dict["U_7"]))),
            ("U_8*U_9", qc_mat_mul(mats_dict["U_8"], mats_dict["U_9"])),
        ]:
            p = to_s4(M)
            special[name] = {
                "S4_perm_on_4_Sylow3": list(p),
                "S4_cycle_type": list(cycle_type(p)),
                "trace_on_C2": qc_str(qc_add(M[0][0], M[1][1])),
            }

        return {
            "group_order": len(elems),
            "kernel_size": len(kernel),
            "kernel_elements": sorted(kernel),
            "conjugacy_classes": class_table,
            "special_elements_in_S4": special,
        }

    r_plus = enum_2O(p2["_a3_mats_plus"])
    r_minus = enum_2O(p2["_a3_mats_minus"])

    # 3b. In E8, check how W(A_3) = <s_7, s_8, s_THETA> permutes the 4 matter copies LAB!
    sm = standard_model.build()
    LAB = standard_model.LAB

    def copy_perm_of(fn):
        perm = []
        for idx_c, t in enumerate(LAB, 1):
            roots_t = [v for v in e8.ROOTS if sm["COPY"].get(v) == t]
            img_copies = {sm["COPY"].get(fn(v)) for v in roots_t}
            assert len(img_copies) == 1
            img_t = next(iter(img_copies))
            assert img_t in LAB
            perm.append(LAB.index(img_t) + 1)
        return tuple(perm)

    e8_s7_perm = copy_perm_of(lambda v: e8.mirror_node(6, v))
    e8_s8_perm = copy_perm_of(lambda v: e8.mirror_node(7, v))
    e8_sTH_perm = copy_perm_of(lambda v: e8.mirror_root(e8.THETA, v))

    # Enumerate group <s_7, s_8, s_THETA> on E8 and its action on LAB
    s4_e8_gens = [e8_s7_perm, e8_s8_perm, e8_sTH_perm]
    seen_s4 = {tuple(range(1, 5))}
    q_s4 = deque([tuple(range(1, 5))])
    while q_s4:
        cur = q_s4.popleft()
        for g in s4_e8_gens:
            nxt = tuple(g[cur[i] - 1] for i in range(4))
            if nxt not in seen_s4:
                seen_s4.add(nxt)
                q_s4.append(nxt)

    return {
        "V_plus_2O_to_S4": r_plus,
        "V_minus_2O_to_S4": r_minus,
        "E8_WA3_on_4_matter_copies": {
            "LAB": [list(t) for t in LAB],
            "s7_perm_on_copies_1to4": list(e8_s7_perm),
            "s8_perm_on_copies_1to4": list(e8_s8_perm),
            "sTHETA_perm_on_copies_1to4": list(e8_sTH_perm),
            "generated_group_order": len(seen_s4),
        },
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    print(f"[t={time.time()-t0:.2f}s] Built Basis B and U_1..U_9", flush=True)

    p1 = run_part1(U_exact)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 1 (all 256 cuts)", flush=True)

    p2 = run_part2(ctx, U_exact, p1)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 2 (tensor basis & U_6 entanglement)", flush=True)

    p3 = run_part3(p2)
    print(f"[t={time.time()-t0:.2f}s] Finished Part 3 (2O -> S_4 vs E8 4 copies)", flush=True)

    p1_clean = {k: v for k, v in p1.items() if not k.startswith("_")}
    p2_clean = {k: v for k, v in p2.items() if not k.startswith("_")}

    elapsed = round(time.time() - t0, 3)
    results = {
        "meta": {
            "run": 1519,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_all_256_cuts_SO16": p1_clean,
        "part2_tensor_basis_and_U6_entanglement": p2_clean,
        "part3_2O_to_S4_vs_E8_4_copies": p3,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\nRun 1519 completed in {elapsed}s")
    print("=== PART 1: 256 cuts in SO(16) ===")
    print("  nonadj commute +1:", p1_clean["nonadjacent_pairs_all_plus1_commute"])
    print("  adj braid signs:", p1_clean["adjacent_pairs_braid_signs"])
    print("  topo order invariant:", p1_clean["all_256_topo_orders_invariant"])
    print("  distinct UW9 matrices:", p1_clean["distinct_UW9_matrices_count"])
    print("  orders:", p1_clean["orders_across_256_cuts"])
    print("  pow15:", p1_clean["UW9_pow15_across_256_cuts"], "| pow30:", p1_clean["UW9_pow30_across_256_cuts"])
    print("  charpoly all Phi15*Phi30:", p1_clean["charpoly_all_equal_Phi15_Phi30"], "| conj graph reached:", p1_clean["source_sink_conjugation_graph_reached"])
    print("  UF9:", p1_clean["UF9"])
    print("  UG9:", p1_clean["UG9"])

    print("\n=== PART 2: Tensor basis & U6 entanglement ===")
    print("  UF9 & UG9 on V+/V-:", json.dumps(p2_clean["UF9_and_UG9_on_Vplus_Vminus"], indent=2))
    print("  D5 V+ == V-:", p2_clean["D5_factors_as_M_tensor_I2_on_both_halves"])
    print("  A3 V+ == V-:", p2_clean["A3_factors_as_I4_tensor_M_on_both_halves"])
    print("  Operator Schmidt (D5, A3):", json.dumps(p2_clean["operator_schmidt_D5_A3"], indent=2))
    print("  T6(V+->V-) op Schmidt:", p2_clean["T6_Vplus_to_Vminus_op_schmidt"])
    print("  U6 on product basis states:", json.dumps(p2_clean["U6_on_all_16_product_basis_states"], indent=2))
    print("  1..4 | 6..9 factorization:", json.dumps(p2_clean["factorization_1to4_vs_6to9"], indent=2))
    print("  |12> and U6|12>:", json.dumps(p2_clean["BasisB_ket12_and_U6_ket12"], indent=2))
    print("  All 16 Basis B states:", p2_clean["all_16_BasisB_states_ranks"])

    print("\n=== PART 3: 2O -> S_4 vs E8 4 copies ===")
    print("  V_+ 2O classes:", p3["V_plus_2O_to_S4"]["conjugacy_classes"])
    print("  V_+ special elements:", p3["V_plus_2O_to_S4"]["special_elements_in_S4"])
    print("  V_- special elements:", p3["V_minus_2O_to_S4"]["special_elements_in_S4"])
    print("  E8 W(A3) on 4 copies:", p3["E8_WA3_on_4_matter_copies"])


if __name__ == "__main__":
    main()
