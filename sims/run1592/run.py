"""Run 1592 (Wave 26B / Phase 3A, Pre-Registered Trial #20):
Clean-Crystal Gauge Structure, Exact Anomaly Cancellation, sin^2(theta_W),
& Anti-Numerology Coupling Audit (CRY-109, 344, 345, 352).

100% pure clean crystal ONLY (tower/ + pure Python 3.9 stdlib + clean-crystal
sims/run1512 helper). ZERO old-map imports or reads.
ZERO curve-fitting or parameter-tuning to chase measured values.
ZERO long dashes (no U+2014 or U+2013) anywhere.
"""
import decimal
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, sixteen, stack, standard_model, wires
from sims.run1512.run import (
    build_basis_B_and_U1_to_8,
    mat_add,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)

decimal.getcontext().prec = 65
D = decimal.Decimal


def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def dec_str(x, digits=20):
    fmt = f"{{:.{digits}f}}"
    return fmt.format(+x)


# ---------------------------------------------------------------------------
# Exact linear algebra over Fraction / int
# ---------------------------------------------------------------------------

def inv_matrix_frac(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][j] - fac * aug[c][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def mat_vec(M, v):
    return tuple(sum(M[i][j] * F(v[j]) for j in range(len(v))) for i in range(len(M)))


def vec_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vec_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vec_scale(c, a):
    return tuple(c * x for x in a)


def pair8_frac(a, b):
    return sum(F(a[i]) * F(e8.CARTAN[i][j]) * F(b[j]) for i in range(8) for j in range(8))


def closure_from_roots(gens):
    seen = {tuple(g) for g in gens} | {tuple(-x for x in g) for g in gens}
    todo = list(seen)
    while todo:
        v = todo.pop()
        for g in gens:
            w = e8.mirror_root(g, v)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return sorted(seen)


def faddeev_leverrier_charpoly_int(A):
    """Exact characteristic polynomial det(xI - A) = sum_{k=0}^n c_k x^k (descending/ascending)."""
    n = len(A)
    # Use c_n = 1; trace recursion: B_k = A B_{k-1} + c_{n-k+1} I, c_{n-k} = -Tr(B_k)/k
    # Here return ascending [c_0, c_1, ..., c_n]
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    coeffs_desc = [1]
    for k in range(1, n + 1):
        AB = [[sum(A[i][m] * B[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AB[i][i] for i in range(n))
        ck = -tr // k
        assert ck * k == -tr
        coeffs_desc.append(ck)
        if k < n:
            B = [[AB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return list(reversed(coeffs_desc))


# ---------------------------------------------------------------------------
# PART 20a: E_8 -> D_5 -> (A_4 & Pati-Salam A_3 x A_1 x A_1) -> SM & Anomalies
# ---------------------------------------------------------------------------

def run_part20a():
    t0 = time.perf_counter()
    print("=== PART 20a: E_8 -> D_5 -> (A_4 & Pati-Salam) -> SM & Anomaly Cancellation ===")
    R = e8.ROOTS
    assert len(R) == 240

    # 1. E_8 -> D_5 x A_3 decomposition in tower/e8.py and tower/standard_model.py
    D5_roots = e8.storey(5)
    A3_fam_roots = e8.blind(5)
    assert len(D5_roots) == 40
    assert len(A3_fam_roots) == 12

    # Check A_3 = blind(5) simple roots & Cartan
    # Positive roots of A_3_fam: height > 0
    A3_fam_pos = [r for r in A3_fam_roots if e8.height(r) > 0]
    A3_fam_pos_set = set(A3_fam_pos)
    A3_fam_simple = [
        r for r in A3_fam_pos
        if not any(tuple(r[i] - s[i] for i in range(8)) in A3_fam_pos_set for s in A3_fam_pos)
    ]
    assert len(A3_fam_simple) == 3
    # Order as chain A_3
    adj_fam = {i: [j for j in range(3) if j != i and e8.pair(A3_fam_simple[i], A3_fam_simple[j]) == -1] for i in range(3)}
    ends_fam = [i for i in range(3) if len(adj_fam[i]) == 1]
    chain_fam = [ends_fam[0]]
    while len(chain_fam) < 3:
        chain_fam.append(next(j for j in adj_fam[chain_fam[-1]] if j not in chain_fam))
    A3_fam_simple = [A3_fam_simple[i] for i in chain_fam]
    A3_fam_cartan = [[e8.pair(a, b) for b in A3_fam_simple] for a in A3_fam_simple]
    assert A3_fam_cartan == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

    # Group all 240 roots by (v[5], v[6], v[7]) triple
    by_triple = defaultdict(list)
    for r in R:
        by_triple[(r[5], r[6], r[7])].append(r)
    triple_size_hist = dict(sorted(Counter(len(v) for v in by_triple.values()).items()))
    assert triple_size_hist == {1: 12, 10: 6, 16: 8, 40: 1}
    assert set(by_triple[(0, 0, 0)]) == set(D5_roots)
    assert set(t for t, v in by_triple.items() if len(v) == 1) == {(r[5], r[6], r[7]) for r in A3_fam_roots}
    roots_60 = [r for t, v in by_triple.items() if len(v) == 10 for r in v]
    roots_128 = [r for t, v in by_triple.items() if len(v) == 16 for r in v]
    assert len(roots_60) == 60 and len(roots_128) == 128

    # Verify slab 6 copy (1, 0, 0) == sixteen.UP
    copy1 = by_triple[(1, 0, 0)]
    assert set(copy1) == set(sixteen.UP) and all(e8.top(r) == 6 for r in copy1)

    # 2. Inside D_5: Georgi-Glashow A_4 = SU(5) (20 roots) & Pati-Salam A_3 x A_1_L x A_1_R
    A4_roots = e8.storey(4)
    assert len(A4_roots) == 20
    SU3c_roots = e8.storey(3)  # wait: storey(3) has node 2 too! Let's filter nodes {1, 3} only!
    SU3c_roots = [r for r in R if r[1] == 0 and all(r[k] == 0 for k in range(3, 8))]
    SU2L_roots = [r for r in R if r[0] == 0 and all(r[k] == 0 for k in range(2, 8))]
    SU2R_roots = [r for r in R if all(r[k] == 0 for k in range(8) if k != 4)]
    assert len(SU3c_roots) == 6 and len(SU2L_roots) == 2 and len(SU2R_roots) == 2

    # Highest root of D_5 = storey(5)
    theta_D5 = max(D5_roots, key=lambda r: (e8.height(r), r))
    assert theta_D5 == (1, 1, 2, 2, 1, 0, 0, 0)
    assert [e8.pair(theta_D5, e8.node(i)) for i in range(5)] == [0, 0, 1, 0, 0]
    neg_theta_D5 = e8.neg(theta_D5)

    # Pati-Salam A_3_PS = <alpha_1, alpha_3, -theta_D5>, A_1_L = <alpha_2>, A_1_R = <alpha_5>
    PS_A3_simple = [e8.node(0), e8.node(2), neg_theta_D5]
    PS_A3_cartan = [[e8.pair(a, b) for b in PS_A3_simple] for a in PS_A3_simple]
    assert PS_A3_cartan == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
    A3_PS_roots = closure_from_roots(PS_A3_simple)
    assert len(A3_PS_roots) == 12
    assert set(SU3c_roots).issubset(set(A3_PS_roots))
    # Verify exact mutual orthogonality of A_3_PS, A_1_L, A_1_R
    assert all(e8.pair(a, b) == 0 for a in A3_PS_roots for b in SU2L_roots + SU2R_roots)
    assert all(e8.pair(a, b) == 0 for a in SU2L_roots for b in SU2R_roots)
    # Check remaining 24 roots of D_5 form (6, 2, 2) under A_3_PS x A_1_L x A_1_R
    D5_rem24 = [r for r in D5_roots if r not in set(A3_PS_roots) | set(SU2L_roots) | set(SU2R_roots)]
    assert len(D5_rem24) == 24
    assert all(abs(e8.pair(r, e8.node(1))) == 1 and abs(e8.pair(r, e8.node(4))) == 1 for r in D5_rem24)

    # Cross-check ForkIsAHand.lean (CRY-232) on ALL 8 copies (128 roots)
    for r in roots_128:
        p2 = e8.pair(r, e8.node(1))
        p5 = e8.pair(r, e8.node(4))
        assert (abs(p2) == 1 and p5 == 0) or (p2 == 0 and abs(p5) == 1)

    # 3. Exact 8D Cartan vectors (Fraction exact)
    C8_inv = inv_matrix_frac(e8.CARTAN)
    C5_inv = inv_matrix_frac([row[:5] for row in e8.CARTAN[:5]])

    # Linear forms f(v) -> Cartan vector h = C8_inv * f so pair(h, v) = f . v
    f_T3L = (0, 1, 0, F(-1, 2), 0, 0, 0, 0)
    f_Y = (0, 0, 0, F(-5, 6), 1, 0, 0, 0)
    f_Q = tuple(a + b for a, b in zip(f_T3L, f_Y))

    h_T3L = mat_vec(C8_inv, f_T3L)
    h_Y = mat_vec(C8_inv, f_Y)
    h_Q = mat_vec(C8_inv, f_Q)
    h_T3R = (F(0), F(0), F(0), F(0), F(1, 2), F(0), F(0), F(0))
    h_BL2 = vec_sub(h_Y, h_T3R)  # (B - L) / 2
    h_Z = vec_scale(F(1, 8), vec_sub(vec_scale(5, h_T3L), vec_scale(3, h_Y)))
    h_T3c = (F(1, 2), F(0), F(0), F(0), F(0), F(0), F(0), F(0))
    h_H8c = (F(1), F(0), F(2), F(0), F(0), F(0), F(0), F(0))

    # SU(5) X-charge vector inside D_5: orthogonal to nodes 1..4, pairing +1 with node 5
    h_X_5 = mat_vec(C5_inv, (0, 0, 0, 0, 1))
    h_X = h_X_5 + (F(0), F(0), F(0))

    assert h_T3L == (F(0), F(1, 2), F(0), F(0), F(0), F(0), F(0), F(0))
    assert h_Y == (F(-1, 3), F(-1, 2), F(-2, 3), F(-1), F(0), F(0), F(0), F(0))
    assert h_BL2 == (F(-1, 3), F(-1, 2), F(-2, 3), F(-1), F(-1, 2), F(0), F(0), F(0))
    assert h_Q == (F(-1, 3), F(0), F(-2, 3), F(-1), F(0), F(0), F(0), F(0))
    assert h_X == (F(1, 2), F(3, 4), F(1), F(3, 2), F(5, 4), F(0), F(0), F(0))

    # Check exact identities on ALL 240 E_8 roots
    for v in R:
        assert pair8_frac(h_T3L, v) == charges.weak(v)
        assert pair8_frac(h_Y, v) == charges.hyper_A(v)
        assert pair8_frac(h_Q, v) == charges.electric(v)
        assert pair8_frac(h_T3R, v) == F(v[4]) - F(v[3], 2) - F(v[5], 2)
        assert pair8_frac(h_BL2, v) == -F(v[3], 3) + F(v[5], 2)
        assert pair8_frac(h_Y, v) == pair8_frac(h_T3R, v) + pair8_frac(h_BL2, v)
        c1, c2 = charges.colour(v)
        assert pair8_frac(h_T3c, v) == F(c1, 2)
        assert pair8_frac(h_H8c, v) == F(c1 + 2 * c2)

    # Check Cartan inner products
    ip = {
        "<T3L, T3L>": pair8_frac(h_T3L, h_T3L),
        "<T3R, T3R>": pair8_frac(h_T3R, h_T3R),
        "<(B-L)/2, (B-L)/2>": pair8_frac(h_BL2, h_BL2),
        "<Y, Y>": pair8_frac(h_Y, h_Y),
        "<Q, Q>": pair8_frac(h_Q, h_Q),
        "<Z_GUT, Z_GUT>": pair8_frac(h_Z, h_Z),
        "<T3c, T3c>": pair8_frac(h_T3c, h_T3c),
        "<T8c, T8c>": pair8_frac(h_H8c, h_H8c) / 12,
        "<T3L, Y>": pair8_frac(h_T3L, h_Y),
        "<T3L, T3R>": pair8_frac(h_T3L, h_T3R),
        "<T3L, (B-L)/2>": pair8_frac(h_T3L, h_BL2),
        "<T3R, (B-L)/2>": pair8_frac(h_T3R, h_BL2),
        "<T3c, H8c>": pair8_frac(h_T3c, h_H8c),
        "<X, X>": pair8_frac(h_X, h_X),
    }
    assert ip["<T3L, T3L>"] == F(1, 2)
    assert ip["<T3R, T3R>"] == F(1, 2)
    assert ip["<(B-L)/2, (B-L)/2>"] == F(1, 3)
    assert ip["<Y, Y>"] == F(5, 6)
    assert ip["<Q, Q>"] == F(4, 3)
    assert ip["<Z_GUT, Z_GUT>"] == F(5, 16)
    assert ip["<T3c, T3c>"] == F(1, 2)
    assert ip["<T8c, T8c>"] == F(1, 2)
    assert ip["<T3L, Y>"] == 0 and ip["<T3L, T3R>"] == 0 and ip["<T3L, (B-L)/2>"] == 0 and ip["<T3R, (B-L)/2>"] == 0
    assert ip["<Y, Y>"] / ip["<T3L, T3L>"] == F(5, 3)
    assert ip["<T3L, T3L>"] / ip["<Q, Q>"] == F(3, 8)
    # Check h_BL2 lies strictly in A_3_PS Cartan span and orthogonal to SU(3)_c, SU(2)_L, SU(2)_R
    assert all(pair8_frac(h_BL2, r) == 0 for r in SU3c_roots + SU2L_roots + SU2R_roots)
    assert pair8_frac(h_BL2, neg_theta_D5) == F(2, 3)
    # Check h_Y lies inside A_4 = SU(5) Cartan span (h_Y[4..7] == 0)
    assert all(h_Y[k] == 0 for k in range(4, 8))
    # Check all D_5 Cartan vectors commute with blind(5) = A_3_fam
    for vec in (h_T3L, h_T3R, h_BL2, h_Y, h_Q, h_T3c, h_H8c, h_X):
        assert all(pair8_frac(vec, r) == 0 for r in A3_fam_roots)

    # Check A_4 = SU(5) & Pati-Salam decomposition of D_5 (40 roots) and 16 (copy 1)
    d5_su5_X = Counter(int(4 * pair8_frac(h_X, r)) for r in D5_roots)
    assert dict(d5_su5_X) == {0: 20, 4: 10, -4: 10}
    c1_su5_X = Counter(int(4 * pair8_frac(h_X, r)) for r in copy1)
    assert dict(c1_su5_X) == {-5: 1, -1: 10, 3: 5}

    # Check charges.bl3 vs true Pati-Salam B - L across copies C_1..C_4
    SM = standard_model.build()
    bl_copy_check = {}
    for t in standard_model.LAB:
        vs = [r for r in R if SM["COPY"].get(r) == t]
        ps_bl = sorted(str(2 * pair8_frac(h_BL2, r)) for r in vs)
        old_bl3 = sorted(str(F(charges.bl3(r), 3)) for r in vs)
        bl_copy_check[str(t)] = {
            "true_PS_B_minus_L_counts": dict(Counter(ps_bl)),
            "charges_bl3_over_3_counts": dict(Counter(old_bl3)),
        }
    # True PS B-L is identical across all 4 copies: 6 of +1/3, 6 of -1/3, 2 of -1, 2 of +1
    expected_bl = {"1/3": 6, "-1/3": 6, "-1": 2, "1": 2}
    for t in standard_model.LAB:
        assert bl_copy_check[str(t)]["true_PS_B_minus_L_counts"] == expected_bl

    # 4. Full 16-root table for copy (1, 0, 0) in slab 6
    copy1_table = []
    for r in sorted(copy1, key=lambda v: (
        {"nu": 0, "e": 1, "u": 2, "d": 3, "nu^c": 4, "e^c": 5, "u^c": 6, "d^c": 7}[SM["member"](v)],
        v,
    )):
        c1, c2 = charges.colour(r)
        if (c1, c2) == (0, 0):
            su3_dim = "1"
        elif (c1, c2) in ((1, 0), (-1, 1), (0, -1)):
            su3_dim = "3"
        else:
            su3_dim = "3bar"
        t3l = pair8_frac(h_T3L, r)
        t3r = pair8_frac(h_T3R, r)
        bl2 = pair8_frac(h_BL2, r)
        y = pair8_frac(h_Y, r)
        q = pair8_frac(h_Q, r)
        su2l_dim = 2 if t3l != 0 else 1
        su2r_dim = 2 if t3r != 0 else 1
        x4 = int(4 * pair8_frac(h_X, r))
        copy1_table.append({
            "index": e8.INDEX[r],
            "member": SM["member"](r),
            "root": list(r),
            "colour_weights": [c1, c2],
            "SU3c_dim": su3_dim,
            "SU2L_dim": su2l_dim,
            "SU2R_dim": su2r_dim,
            "T3L": fr(t3l),
            "T3R": fr(t3r),
            "B_minus_L_half": fr(bl2),
            "B_minus_L": fr(2 * bl2),
            "Y": fr(y),
            "Q": fr(q),
            "SU5_X4": x4,
        })

    # Verify exact SM quantum number assignments
    qn_counts = Counter((row["SU3c_dim"], row["SU2L_dim"], row["T3L"], row["Y"], row["Q"], row["member"]) for row in copy1_table)
    assert qn_counts == Counter({
        ("1", 2, "1/2", "-1/2", "0", "nu"): 1,
        ("1", 2, "-1/2", "-1/2", "-1", "e"): 1,
        ("3", 2, "1/2", "1/6", "2/3", "u"): 3,
        ("3", 2, "-1/2", "1/6", "-1/3", "d"): 3,
        ("1", 1, "0", "0", "0", "nu^c"): 1,
        ("1", 1, "0", "1", "1", "e^c"): 1,
        ("3bar", 1, "0", "-2/3", "-2/3", "u^c"): 3,
        ("3bar", 1, "0", "1/3", "1/3", "d^c"): 3,
    })

    # 5. Exact anomaly traces on 16 vs 15 (16 minus nu^c)
    def compute_anomalies(root_subset):
        def _t3l(v): return pair8_frac(h_T3L, v)
        def _t3r(v): return pair8_frac(h_T3R, v)
        def _bl(v): return 2 * pair8_frac(h_BL2, v)
        def _y(v): return pair8_frac(h_Y, v)
        def _t3c(v): return pair8_frac(h_T3c, v)
        def _h8c(v): return pair8_frac(h_H8c, v)
        def _c2c(v):
            c1, c2 = charges.colour(v)
            return F(c1 * c1 + c1 * c2 + c2 * c2, 3)

        sm_traces = {
            "Tr_Y": sum((_y(v) for v in root_subset), F(0)),
            "Tr_Y3": sum((_y(v) ** 3 for v in root_subset), F(0)),
            "Tr_T3L2_Y": sum(((_t3l(v) ** 2) * _y(v) for v in root_subset), F(0)),
            "Tr_C2col_Y": sum((_c2c(v) * _y(v) for v in root_subset), F(0)),
            "Tr_T3c2_Y": sum(((_t3c(v) ** 2) * _y(v) for v in root_subset), F(0)),
            "Tr_H8c2_Y": sum(((_h8c(v) ** 2) * _y(v) for v in root_subset), F(0)),
            "Tr_T3L": sum((_t3l(v) for v in root_subset), F(0)),
            "Tr_T3L3": sum((_t3l(v) ** 3 for v in root_subset), F(0)),
            "Tr_T3c": sum((_t3c(v) for v in root_subset), F(0)),
            "Tr_H8c": sum((_h8c(v) for v in root_subset), F(0)),
            "Tr_T3c3": sum((_t3c(v) ** 3 for v in root_subset), F(0)),
            "Tr_T3c2_H8c": sum(((_t3c(v) ** 2) * _h8c(v) for v in root_subset), F(0)),
            "Tr_T3c_H8c2": sum((_t3c(v) * (_h8c(v) ** 2) for v in root_subset), F(0)),
            "Tr_H8c3": sum((_h8c(v) ** 3 for v in root_subset), F(0)),
        }
        d5_traces = {
            "Tr_BL": sum((_bl(v) for v in root_subset), F(0)),
            "Tr_BL3": sum((_bl(v) ** 3 for v in root_subset), F(0)),
            "Tr_T3R": sum((_t3r(v) for v in root_subset), F(0)),
            "Tr_T3R3": sum((_t3r(v) ** 3 for v in root_subset), F(0)),
            "Tr_T3R2_BL": sum(((_t3r(v) ** 2) * _bl(v) for v in root_subset), F(0)),
            "Tr_BL2_T3R": sum(((_bl(v) ** 2) * _t3r(v) for v in root_subset), F(0)),
            "Tr_T3L2_BL": sum(((_t3l(v) ** 2) * _bl(v) for v in root_subset), F(0)),
            "Tr_C2col_BL": sum((_c2c(v) * _bl(v) for v in root_subset), F(0)),
        }
        return {
            "count": len(root_subset),
            "SM_anomalies": {k: fr(val) for k, val in sm_traces.items()},
            "D5_PS_anomalies": {k: fr(val) for k, val in d5_traces.items()},
        }

    nu_c_root = sixteen.BY_NAME["nu^c"][0]
    assert nu_c_root == (0, 0, 0, 0, 0, 1, 0, 0)
    copy1_15 = [r for r in copy1 if r != nu_c_root]
    assert len(copy1_15) == 15

    anom_16 = compute_anomalies(copy1)
    anom_15 = compute_anomalies(copy1_15)

    # All SM + D5 traces vanish on 16
    assert all(v == "0" for v in anom_16["SM_anomalies"].values())
    assert all(v == "0" for v in anom_16["D5_PS_anomalies"].values())
    # All SM traces vanish on 15, while D5/PS traces FAIL
    assert all(v == "0" for v in anom_15["SM_anomalies"].values())
    assert anom_15["D5_PS_anomalies"]["Tr_BL"] == "-1"
    assert anom_15["D5_PS_anomalies"]["Tr_BL3"] == "-1"
    assert anom_15["D5_PS_anomalies"]["Tr_T3R"] == "1/2"
    assert anom_15["D5_PS_anomalies"]["Tr_T3R2_BL"] == "-1/4"
    assert anom_15["D5_PS_anomalies"]["Tr_BL2_T3R"] == "1/2"

    # Also verify across C_2, C_3, C_4 and Witten SU(2)_L doublet count
    other_copies_anom = {}
    for t in standard_model.LAB:
        vs = [r for r in R if SM["COPY"].get(r) == t]
        a = compute_anomalies(vs)
        assert all(v == "0" for v in a["SM_anomalies"].values())
        assert all(v == "0" for v in a["D5_PS_anomalies"].values())
        other_copies_anom[str(t)] = "all_zero"

    # Witten SU(2)_L doublet count in 16: 4 (3 quark doublets + 1 lepton doublet), even!
    n_doublets_16 = sum(1 for row in copy1_table if row["SU2L_dim"] == 2) // 2
    assert n_doublets_16 == 4 and n_doublets_16 % 2 == 0

    print(f"  [20a] Verified E8 -> D5(40) x A3(12) + (10,6)(60) + 128; GG A4(20); PS A3xA1xA1(12+2+2+24).")
    print(f"  [20a] Exact Cartan norms: <T3L>^2={fr(ip['<T3L, T3L>'])}, <Y>^2={fr(ip['<Y, Y>'])}, "
          f"<(B-L)/2>^2={fr(ip['<(B-L)/2, (B-L)/2>'])}, <Y>^2/<T3L>^2={fr(ip['<Y, Y>']/ip['<T3L, T3L>'])}.")
    print(f"  [20a] 16-plet: ALL 14 SM & 8 D5/PS anomaly traces == 0; 15-plet: SM == 0, "
          f"D5/PS FAILS (Tr_BL=-1, Tr_BL3=-1, Tr_T3R=1/2).")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "E8_to_D5xA3": {
            "total_roots": len(R),
            "D5_roots": len(D5_roots),
            "A3_fam_roots": len(A3_fam_roots),
            "A3_fam_simple_roots": [list(x) for x in A3_fam_simple],
            "triple_size_hist": {str(k): v for k, v in triple_size_hist.items()},
            "roots_in_60": len(roots_60),
            "roots_in_128": len(roots_128),
        },
        "D5_subgroups": {
            "A4_SU5_roots": len(A4_roots),
            "D5_under_SU5_4X_roots": {str(k): v for k, v in sorted(d5_su5_X.items())},
            "copy1_under_SU5_4X": {str(k): v for k, v in sorted(c1_su5_X.items())},
            "theta_D5": list(theta_D5),
            "PS_A3_simple_roots": [list(x) for x in PS_A3_simple],
            "PS_A3_roots": len(A3_PS_roots),
            "PS_A1L_roots": len(SU2L_roots),
            "PS_A1R_roots": len(SU2R_roots),
            "PS_rem_6_2_2_roots": len(D5_rem24),
        },
        "cartan_vectors_8D": {
            "h_T3L": [fr(x) for x in h_T3L],
            "h_T3R": [fr(x) for x in h_T3R],
            "h_BL_half": [fr(x) for x in h_BL2],
            "h_Y": [fr(x) for x in h_Y],
            "h_Q": [fr(x) for x in h_Q],
            "h_T3c": [fr(x) for x in h_T3c],
            "h_H8c": [fr(x) for x in h_H8c],
            "h_X_SU5": [fr(x) for x in h_X],
            "h_Z_GUT": [fr(x) for x in h_Z],
        },
        "cartan_inner_products": {k: fr(v) for k, v in ip.items()},
        "bl_copy_comparison": bl_copy_check,
        "copy1_slab6_16_table": copy1_table,
        "anomalies_16": anom_16,
        "anomalies_15_without_nuc": anom_15,
        "all_4_copies_verified": other_copies_anom,
        "witten_SU2L_doublets_in_16": n_doublets_16,
    }


# ---------------------------------------------------------------------------
# PART 20b: Tree-level sin^2(theta_W) = 3/8 & Honest 1-Loop RG Running
# ---------------------------------------------------------------------------

def run_part20b(part20a_ctx):
    t0 = time.perf_counter()
    print("\n=== PART 20b: Tree-Level sin^2(theta_W) = 3/8 & 1-Loop RG Running ===")
    R = e8.ROOTS
    SM = standard_model.build()
    C8_inv = inv_matrix_frac(e8.CARTAN)
    h_T3L = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_T3L"])
    h_Y = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_Y"])
    h_Q = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_Q"])
    h_T3c = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_T3c"])

    def tree_traces(roots_list):
        tr_t3 = sum((pair8_frac(h_T3L, v) ** 2 for v in roots_list), F(0))
        tr_y = sum((pair8_frac(h_Y, v) ** 2 for v in roots_list), F(0))
        tr_q = sum((pair8_frac(h_Q, v) ** 2 for v in roots_list), F(0))
        tr_c = sum((pair8_frac(h_T3c, v) ** 2 for v in roots_list), F(0))
        return {
            "count": len(roots_list),
            "Tr_T3L2": fr(tr_t3),
            "Tr_Y2": fr(tr_y),
            "Tr_Q2": fr(tr_q),
            "Tr_T3c2": fr(tr_c),
            "k_Y": fr(tr_y / tr_t3),
            "sin2_thetaW_tree": fr(tr_t3 / tr_q),
            "cos2_thetaW_tree": fr(tr_y / tr_q),
        }

    sets = {
        "copy1_slab6_16": sixteen.UP,
        "D5_40_roots": e8.storey(5),
        "E8_240_roots": R,
        "E8_pos_120": [r for r in R if e8.height(r) > 0],
        "E8_pos_gauge_56": [r for r in R if e8.height(r) > 0 and r[5] % 2 == 0],
        "E8_pos_matter_64": [r for r in R if e8.height(r) > 0 and r[5] % 2 != 0],
    }
    tree_table = {name: tree_traces(lst) for name, lst in sets.items()}
    for name, res in tree_table.items():
        assert res["sin2_thetaW_tree"] == "3/8"
        assert res["cos2_thetaW_tree"] == "5/8"
        assert res["k_Y"] == "5/3"

    sin2_tree = 3.0 / 8.0
    mW_mZ_tree = math.sqrt(5.0 / 8.0)

    # PDG reference values at M_Z = 91.1876 GeV (external measured benchmarks)
    M_Z = 91.1876
    pdg = {
        "M_Z_GeV": M_Z,
        "sin2_thetaW_MZ_MSbar": 0.23122,
        "alpha_EM_inv_MZ": 127.951,
        "alpha_EM_inv_0": 137.035999,
        "alpha_s_MZ": 0.1180,
        "mW_over_mZ": 0.88145,
        "mH_over_mZ": 1.37355,
    }
    aEM_inv_MZ = pdg["alpha_EM_inv_MZ"]
    sin2_MZ = pdg["sin2_thetaW_MZ_MSbar"]
    a2_inv_MZ = aEM_inv_MZ * sin2_MZ
    aY_inv_MZ = aEM_inv_MZ * (1.0 - sin2_MZ)
    a1_inv_MZ = (3.0 / 5.0) * aY_inv_MZ
    a3_inv_MZ = 1.0 / pdg["alpha_s_MZ"]

    # Compute T_i(16) directly from the 16 crystal roots!
    T2_16 = F(tree_table["copy1_slab6_16"]["Tr_T3L2"])
    T3_16 = F(tree_table["copy1_slab6_16"]["Tr_T3c2"])
    T1_16 = F(3, 5) * F(tree_table["copy1_slab6_16"]["Tr_Y2"])
    assert T1_16 == 2 and T2_16 == 2 and T3_16 == 2

    # 1-loop beta coefficients in d(alpha_i^{-1})/d(ln mu) = b_i / (2 pi)
    # b_i = (11/3) C_2(G_i) - (2/3) N_gen T_i(16) - (1/3) N_H T_i(H_doublet)
    N_gen = 3
    sm_models = {}
    for N_H in (0, 1, 2):
        b1 = -F(2, 3) * N_gen * T1_16 - F(1, 3) * N_H * F(3, 10)
        b2 = F(11, 3) * 2 - F(2, 3) * N_gen * T2_16 - F(1, 3) * N_H * F(1, 2)
        b3 = F(11, 3) * 3 - F(2, 3) * N_gen * T3_16
        sm_models[f"SM_NH_{N_H}"] = (b1, b2, b3, f"Non-SUSY SM (N_gen=3, N_H={N_H})")
    # MSSM reference benchmark (NOT in the crystal!)
    sm_models["MSSM_ref"] = (F(-33, 5), F(-1), F(3), "MSSM benchmark (reference only; SUSY NOT in crystal)")

    rg_1step = {}
    for key, (b1, b2, b3, desc) in sm_models.items():
        fb1, fb2, fb3 = float(b1), float(b2), float(b3)

        def crossing(ai_inv, aj_inv, bi, bj):
            # ai_inv + bi * t = aj_inv + bj * t, t = ln(M/M_Z)/(2*pi)
            t = (aj_inv - ai_inv) / (bi - bj)
            M = M_Z * math.exp(2.0 * math.pi * t)
            a_inv = ai_inv + bi * t
            return t, M, a_inv

        t12, M12, a12 = crossing(a1_inv_MZ, a2_inv_MZ, fb1, fb2)
        t13, M13, a13 = crossing(a1_inv_MZ, a3_inv_MZ, fb1, fb3)
        t23, M23, a23 = crossing(a2_inv_MZ, a3_inv_MZ, fb2, fb3)

        # Triangle discrepancy at M12 and M13 and M23
        a3_at_12 = a3_inv_MZ + fb3 * t12
        a2_at_13 = a2_inv_MZ + fb2 * t13
        a1_at_23 = a1_inv_MZ + fb1 * t23

        # Predict sin^2(theta_W)(M_Z) anchored on alpha_EM(M_Z) & alpha_s(M_Z) assuming exact 1-step unification
        # aEM_inv_MZ - (8/3)*a3_inv_MZ = ((8/3)*b3 - (5/3)*b1 - b2) * t_GUT
        denom_L = (8.0 / 3.0) * fb3 - (5.0 / 3.0) * fb1 - fb2
        t_gut = (aEM_inv_MZ - (8.0 / 3.0) * a3_inv_MZ) / denom_L
        M_gut = M_Z * math.exp(2.0 * math.pi * t_gut)
        a_gut_inv = a3_inv_MZ + fb3 * t_gut
        a2_pred = a_gut_inv - fb2 * t_gut
        sin2_pred = a2_pred / aEM_inv_MZ
        rel_err_sin2 = (sin2_pred - sin2_MZ) / sin2_MZ

        # Also predict alpha_s(M_Z) when anchoring (alpha_EM, sin^2 theta_W) at M12:
        alpha_s_pred_from_12 = 1.0 / (a12 - fb3 * t12) if (a12 - fb3 * t12) > 0 else float("nan")

        rg_1step[key] = {
            "description": desc,
            "b1_b2_b3_exact": [fr(b1), fr(b2), fr(b3)],
            "M12_GeV": M12,
            "log10_M12": round(math.log10(M12), 4),
            "alpha12_inv": round(a12, 4),
            "M13_GeV": M13,
            "log10_M13": round(math.log10(M13), 4),
            "alpha13_inv": round(a13, 4),
            "M23_GeV": M23,
            "log10_M23": round(math.log10(M23), 4),
            "alpha23_inv": round(a23, 4),
            "triangle_log10_span": round(max(math.log10(M12), math.log10(M13), math.log10(M23)) - min(math.log10(M12), math.log10(M13), math.log10(M23)), 4),
            "alpha3_inv_at_M12": round(a3_at_12, 4),
            "alpha2_inv_at_M13": round(a2_at_13, 4),
            "alpha1_inv_at_M23": round(a1_at_23, 4),
            "anchored_EM_and_as_prediction": {
                "M_GUT_GeV": M_gut,
                "log10_M_GUT": round(math.log10(M_gut), 4),
                "alpha_GUT_inv": round(a_gut_inv, 4),
                "sin2_thetaW_MZ_pred": round(sin2_pred, 6),
                "sin2_rel_err_vs_PDG": round(rel_err_sin2, 6),
                "mW_over_mZ_tree_at_sin2_pred": round(math.sqrt(1.0 - sin2_pred), 6),
            },
            "anchored_EM_and_sin2_at_M12": {
                "alpha_s_MZ_pred": round(alpha_s_pred_from_12, 6),
                "alpha_s_rel_err_vs_PDG": round((alpha_s_pred_from_12 - pdg["alpha_s_MZ"]) / pdg["alpha_s_MZ"], 6),
            },
        }

    # 2-step SO(10) -> Pati-Salam (A_3 x A_1_L x A_1_R) -> SM (N_H = 1 below M_PS)
    # Below M_PS: SM N_gen = 3, N_H = 1 -> b_SM = (-41/10, 19/6, 7)
    b1_sm, b2_sm, b3_sm = F(-41, 10), F(19, 6), F(7)
    # Above M_PS: gauge SU(4)_PS x SU(2)_L x SU(2)_R
    # Gauge: (44/3, 22/3, 22/3); 3 gen of 16: (-4, -4, -4) -> base = (32/3, 10/3, 10/3)
    # Scalar options (all textbook minimal SO(10) breaking multiplets):
    # Note: real bidoublet (1,2,2) -> (-1/6, -1/6) on 2L, 2R; complex (1,2,2) -> (-1/3, -1/3).
    # Complex (4bar, 1, 2) from 16_H -> Delta b = (-1/3, 0, -2/3).
    # Complex (10bar, 1, 3) from 126_H -> T4(10)=3, dim(3)=3 -> -1/3*3*3 = -3; T2(3)=2, dim(10)=10 -> -1/3*2*10 = -20/3.
    ps_cases = [
        ("PS1_LR_sym_16H_complex10H", F(10), F(7, 3), F(7, 3),
         "L-R symmetric: complex (1,2,2) + (4bar,1,2) + (4,2,1)"),
        ("PS2_LR_asym_16H_complex10H", F(31, 3), F(3), F(7, 3),
         "D_LR broken at M_GUT: complex (1,2,2) + (4bar,1,2) only"),
        ("PS3_LR_sym_126H_complex10H", F(14, 3), F(-11, 3), F(-11, 3),
         "L-R symmetric: complex (1,2,2) + (10bar,1,3) + (10,3,1)"),
        ("PS4_LR_asym_126H_complex10H", F(23, 3), F(3), F(-11, 3),
         "D_LR broken at M_GUT: complex (1,2,2) + (10bar,1,3) only"),
        ("PS5_LR_asym_126H_real10H", F(23, 3), F(19, 6), F(-7, 2),
         "D_LR broken at M_GUT: real (1,2,2) + (10bar,1,3) only"),
    ]
    ps_results = {}
    for name, b4, b2L, b2R, desc in ps_cases:
        # Let t_1 = ln(M_PS / M_Z)/(2*pi), t_2 = ln(M_GUT / M_PS)/(2*pi).
        # At M_GUT: a_{4PS}^{-1} = a_{2L}^{-1} = a_{2R}^{-1} = a_GUT^{-1}.
        # So at M_PS:
        # a3_inv(M_PS) = a3_MZ + b3_sm * t1 = a_GUT_inv - b4 * t2
        # a2_inv(M_PS) = a2_MZ + b2_sm * t1 = a_GUT_inv - b2L * t2
        # a1_inv(M_PS) = a1_MZ + b1_sm * t1 = a_GUT_inv - (3/5 b2R + 2/5 b4) * t2
        # Subtracting eq2 from eq1 & eq3:
        # (a3_MZ - a2_MZ) + (b3_sm - b2_sm) * t1 + (b4 - b2L) * t2 = 0
        # (a1_MZ - a2_MZ) + (b1_sm - b2_sm) * t1 + (3/5 b2R + 2/5 b4 - b2L) * t2 = 0
        A11 = float(b3_sm - b2_sm)
        A12 = float(b4 - b2L)
        R1 = a2_inv_MZ - a3_inv_MZ
        A21 = float(b1_sm - b2_sm)
        A22 = float(F(3, 5) * b2R + F(2, 5) * b4 - b2L)
        R2 = a2_inv_MZ - a1_inv_MZ
        detA = A11 * A22 - A12 * A21
        t1 = (R1 * A22 - R2 * A12) / detA
        t2 = (A11 * R2 - A21 * R1) / detA
        M_PS = M_Z * math.exp(2.0 * math.pi * t1)
        M_GUT = M_PS * math.exp(2.0 * math.pi * t2)
        a_gut_inv = a2_inv_MZ + float(b2_sm) * t1 + float(b2L) * t2
        a3_ps = a3_inv_MZ + float(b3_sm) * t1
        a2L_ps = a2_inv_MZ + float(b2_sm) * t1
        a2R_ps = a_gut_inv - float(b2R) * t2
        a1_ps_check = 0.6 * a2R_ps + 0.4 * a3_ps
        a1_sm_ps = a1_inv_MZ + float(b1_sm) * t1
        assert abs(a1_ps_check - a1_sm_ps) < 1e-11
        viable = (t1 > 0) and (t2 > 0) and (M_GUT <= 1.22e19) and (a_gut_inv > 0)
        ps_results[name] = {
            "description": desc,
            "b4_b2L_b2R_exact": [fr(b4), fr(b2L), fr(b2R)],
            "M_PS_GeV": M_PS,
            "log10_M_PS": round(math.log10(M_PS), 4),
            "M_GUT_GeV": M_GUT,
            "log10_M_GUT": round(math.log10(M_GUT), 4),
            "alpha_GUT_inv": round(a_gut_inv, 4),
            "alpha_GUT": round(1.0 / a_gut_inv, 6) if a_gut_inv > 0 else None,
            "viable_MZ_lt_MPS_lt_MGUT_le_MPl": viable,
            "matching_residual": abs(a1_ps_check - a1_sm_ps),
        }

    print(f"  [20b] Tree-level sin^2(theta_W) = 3/8 (0.375), mW/mZ|_tree = sqrt(5/8) = {mW_mZ_tree:.6f}.")
    for k in ("SM_NH_1", "SM_NH_0", "SM_NH_2", "MSSM_ref"):
        r = rg_1step[k]
        print(f"  [20b] {k}: log10 M12={r['log10_M12']}, M13={r['log10_M13']}, M23={r['log10_M23']} "
              f"(span={r['triangle_log10_span']}), pred sin2(MZ)={r['anchored_EM_and_as_prediction']['sin2_thetaW_MZ_pred']} "
              f"({100*r['anchored_EM_and_as_prediction']['sin2_rel_err_vs_PDG']:+.2f}%)")
    for k, r in ps_results.items():
        print(f"  [20b] {k}: log10 M_PS={r['log10_M_PS']}, log10 M_GUT={r['log10_M_GUT']}, "
              f"a_GUT^-1={r['alpha_GUT_inv']}, viable={r['viable_MZ_lt_MPS_lt_MGUT_le_MPl']}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "tree_level_traces": tree_table,
        "tree_level_values": {
            "sin2_thetaW_tree": "3/8",
            "sin2_thetaW_tree_float": sin2_tree,
            "cos2_thetaW_tree": "5/8",
            "mW_over_mZ_tree": mW_mZ_tree,
            "k_Y": "5/3",
        },
        "pdg_reference_MZ": pdg,
        "pdg_couplings_at_MZ": {
            "alpha1_inv_MZ": round(a1_inv_MZ, 6),
            "alpha2_inv_MZ": round(a2_inv_MZ, 6),
            "alpha3_inv_MZ": round(a3_inv_MZ, 6),
        },
        "one_step_RG": rg_1step,
        "two_step_Pati_Salam_RG": ps_results,
    }


# ---------------------------------------------------------------------------
# PART 20c: Clean-Crystal Dimensionless Invariants & Blind Anti-Numerology Scoreboard
# ---------------------------------------------------------------------------

def compute_crystal_spectral_and_coxeter_invariants():
    """Freshly compute E_{10} Lehmer, Steinberg 1/W_{E_N}, gamma_{E10}, gamma_inf,
    3D FCC Watson G_0, and 32D U_{D10} chiral Dirac slopes from clean crystal."""
    # 1. D_{10} matrix in stack.C10 & Lehmer polynomial
    C10 = stack.C10
    F10 = [1, 2, 4, 6, 8]
    G10 = [0, 3, 5, 7, 9]

    def mat_mirror10(idx):
        M = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
        for j in range(10):
            M[idx][j] -= C10[idx][j]
        return M

    def mmul10(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(10)) for j in range(10)] for i in range(10)]

    MF = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for k in F10:
        MF = mmul10(mat_mirror10(k), MF)
    MG = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for k in G10:
        MG = mmul10(mat_mirror10(k), MG)
    MD10 = mmul10(MG, MF)
    cp_D10 = faddeev_leverrier_charpoly_int(MD10)
    # Ascending coefficients of Lehmer's polynomial: 1 + x - x^3 - x^4 - x^5 - x^6 - x^7 + x^9 + x^10
    lehmer_asc = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    assert cp_D10 == lehmer_asc

    def eval_poly_dec(asc, x):
        acc = D(0)
        for c in reversed(asc):
            acc = acc * x + D(c)
        return acc

    def bisect_dec(fn, lo, hi, iters=190):
        lo_d, hi_d = D(lo), D(hi)
        v_lo = fn(lo_d)
        v_hi = fn(hi_d)
        assert v_lo * v_hi <= 0
        for _ in range(iters):
            mid = (lo_d + hi_d) / 2
            vm = fn(mid)
            if vm == 0:
                return mid
            if (v_lo > 0 and vm > 0) or (v_lo < 0 and vm < 0):
                lo_d, v_lo = mid, vm
            else:
                hi_d, v_hi = mid, vm
        return (lo_d + hi_d) / 2

    lambda_lehmer = bisect_dec(lambda x: eval_poly_dec(lehmer_asc, x), "1.10", "1.25")

    # 2. Steinberg Poincare & Euler numbers for E_8, E_9, E_{10}, E_{11}
    # Build finite-subset degrees for E_N (N <= 11) cleanly via BFS components
    CN11 = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            CN11[i][j] = C10[i][j]
    CN11[10][10] = 2
    CN11[9][10] = CN11[10][9] = -1

    def ade_degs(nodes):
        # nodes subset of 0..10; return list of Coxeter degrees if every connected component is finite ADE, else None
        if not nodes:
            return []
        nset = set(nodes)
        seen = set()
        degs = []
        for s in nodes:
            if s in seen:
                continue
            comp = []
            q = [s]
            seen.add(s)
            while q:
                u = q.pop()
                comp.append(u)
                for v in nset:
                    if v not in seen and CN11[u][v] == -1:
                        seen.add(v)
                        q.append(v)
            k = len(comp)
            if k >= 9 and set(range(9)).issubset(set(comp)):
                return None
            # Check positive-definite by checking Cartan determinant of component or graph shape
            nbr_cnts = sorted(sum(1 for v in comp if v != u and CN11[u][v] == -1) for u in comp)
            if k == 1:
                degs.append(2)
            elif all(c <= 2 for c in nbr_cnts):
                # Must be A_k (no cycles since E_11 is a tree!)
                degs.extend(range(2, k + 2))
            else:
                # Branched tree in E_11: either D_k (one degree-3 vertex, two leaves of dist 1) or E_6, E_7, E_8
                deg3 = [u for u in comp if sum(1 for v in comp if v != u and CN11[u][v] == -1) == 3]
                if len(deg3) != 1:
                    return None
                hub = deg3[0]
                # Arm lengths from hub
                arms = []
                for nb in [v for v in comp if CN11[hub][v] == -1]:
                    cnt = 0
                    prev, cur = hub, nb
                    while True:
                        cnt += 1
                        nxts = [w for w in comp if w != prev and CN11[cur][w] == -1]
                        if not nxts:
                            break
                        prev, cur = cur, nxts[0]
                    arms.append(cnt)
                arms.sort()
                if arms[:2] == [1, 1]:
                    # D_k
                    degs.extend(range(2, 2 * k - 1, 2))
                    degs.append(k)
                elif arms == [1, 2, 2]:
                    degs.extend([2, 5, 6, 8, 9, 12])
                elif arms == [1, 2, 3]:
                    degs.extend([2, 6, 8, 10, 12, 14, 18])
                elif arms == [1, 2, 4]:
                    degs.extend([2, 8, 12, 14, 18, 20, 24, 30])
                else:
                    return None
        return degs

    def inv_W_J_at_1(degs):
        w = 1
        for d in degs:
            w *= d
        return F(1, w)

    # Exact Euler numbers F_N(1) for N = 8..11
    euler_N = {}
    for N in (8, 9, 10, 11):
        tot = F(0)
        for mask in range(1 << N):
            nodes = [i for i in range(N) if (mask >> i) & 1]
            degs = ade_degs(nodes)
            if degs is not None:
                tot += (-1 if len(nodes) % 2 else 1) * inv_W_J_at_1(degs)
        euler_N[N] = tot
    assert euler_N[8] == F(1, 696729600)
    assert euler_N[9] == 0
    assert euler_N[10] == 0
    assert euler_N[11] == F(-1, 183936614400)

    # Exact finite-subset evaluation for 1/W_{E_{10}}(t) in Decimal
    # By Steinberg: 1/W_{E10}(t) = - sum_{J finite, 9 in J} (-1)^|J| / W_J(t)
    e10_finite_terms = []
    for mask in range(1 << 10):
        if not ((mask >> 9) & 1):
            continue
        nodes = [i for i in range(10) if (mask >> i) & 1]
        degs = ade_degs(nodes)
        if degs is not None:
            sgn = -1 if (len(nodes) % 2 == 0) else 1  # -(-1)^{|J|}
            e10_finite_terms.append((sgn, len(nodes), degs))

    def inv_WE10_dec(t):
        one_m_t = D(1) - t
        acc = D(0)
        for sgn, k, degs in e10_finite_terms:
            # 1 / W_J(t) = (1 - t)^k / prod_{d in degs} (1 - t^d)
            den = D(1)
            for d in degs:
                den *= (D(1) - (t ** d))
            acc += D(sgn) * (one_m_t ** k) / den
        return acc

    t1_E10 = bisect_dec(inv_WE10_dec, "0.85", "0.90")
    gamma_E10 = D(1) / t1_E10

    # Exact a_1(E10) and a_1(E11) check:
    # d/du (1/W_J(1-u))|_{u=0} = (sum (d-1)/2) / prod d = l(w_0) / (2 |W_J|)
    WE8 = 696729600
    a1_E10 = F(0)
    for sgn, k, degs in e10_finite_terms:
        w = 1
        lw = 0
        for d in degs:
            w *= d
            lw += (d - 1)
        a1_E10 += F(sgn * lw, 2 * w)
    assert a1_E10 * WE8 == F(1, 4)

    # 3. F_inf(t) = 0 -> gamma_inf via 10 E_8 components of node 7 (0-based)
    # Find all proper subsets J8 of {0..7} containing 7, group by connected component C of 7
    comp_groups = defaultdict(list)
    for mask in range((1 << 8) - 1):
        nodes = [i for i in range(8) if (mask >> i) & 1]
        if 7 not in nodes:
            comp_t = ()
            rest = nodes
        else:
            comp = []
            seen = {7}
            q = [7]
            while q:
                u = q.pop()
                comp.append(u)
                for v in nodes:
                    if v not in seen and CN11[u][v] == -1:
                        seen.add(v)
                        q.append(v)
            comp_t = tuple(sorted(comp))
            rest = [u for u in nodes if u not in seen]
        comp_groups[comp_t].append(rest)
    assert len(comp_groups) == 10

    def inv_W_J_dec(degs, t):
        one_m_t = D(1) - t
        den = D(1)
        for d in degs:
            den *= (D(1) - (t ** d))
        return (one_m_t ** len(degs)) / den

    def euler_phi_dec(t, max_k=40):
        val = D(1)
        tol = D("1e-62")
        for k in range(1, max_k + 1):
            sgn = D(-1) if (k % 2 == 1) else D(1)
            t1 = t ** ((k * (3 * k - 1)) // 2)
            t2 = t ** ((k * (3 * k + 1)) // 2)
            val += sgn * (t1 + t2)
            if abs(t1) < tol and abs(t2) < tol:
                break
        return val

    e8_degs = [2, 8, 12, 14, 18, 20, 24, 30]
    comp_items = []
    for comp_t, rests in comp_groups.items():
        rest_list = [(len(r), ade_degs(r)) for r in rests]
        is_D = (comp_t == (1, 2, 3, 4, 5, 6, 7))
        comp_items.append((comp_t, rest_list, is_D))

    def F_inf_dec(t):
        omt = D(1) - t
        phi_t = euler_phi_dec(t)
        phi_t2 = euler_phi_dec(t * t)
        term0 = (t ** 120) * inv_W_J_dec(e8_degs, t) / (omt ** 8)
        bracket = term0
        d_term = D(0)
        for comp_t, rests, is_D in comp_items:
            g_c = sum((D(-1 if rlen % 2 else 1) * inv_W_J_dec(rdegs, t) for rlen, rdegs in rests), D(0))
            sgn = D(-1 if len(comp_t) % 2 == 0 else 1)
            if is_D:
                # C = (1..7) gives D_{N-1} in N -> inf: (1-t)^{N-1} W_{D_{N-1}} -> phi(t^2), factor 1/(1-t) from 1/(1-t)^N
                d_term += sgn * g_c / (omt * phi_t2)
            else:
                pw = 7 - len(comp_t)
                bracket += sgn * g_c / (omt ** pw)
        return bracket / phi_t + d_term

    t_inf = bisect_dec(F_inf_dec, "0.78", "0.80")
    gamma_inf = D(1) / t_inf

    # 4. E_6 x A_3 (3D FCC) Watson constant G_0 via 1D elliptic integral + closed form
    # pi via Machin formula in Decimal
    def dec_atan_inv(m):
        inv_m = D(1) / D(m)
        inv_m2 = inv_m * inv_m
        term = inv_m
        acc = D(0)
        k = 1
        while abs(term) > D("1e-70"):
            acc += term / D(k) if ((k - 1) // 2) % 2 == 0 else -term / D(k)
            term *= inv_m2
            k += 2
        return acc

    pi_d = 16 * dec_atan_inv(5) - 4 * dec_atan_inv(239)

    def dec_agm(a, b):
        tol = D("1e-58")
        while abs(a - b) > tol:
            a, b = (a + b) / 2, (a * b).sqrt()
        return a

    def dec_sin_cos(x):
        x2 = x * x
        s, c = x, D(1)
        ts, tc = x, D(1)
        k = 1
        while abs(ts) > D("1e-62") or abs(tc) > D("1e-62"):
            tc = -tc * x2 / D((2 * k - 1) * (2 * k))
            ts = -ts * x2 / D((2 * k) * (2 * k + 1))
            c += tc
            s += ts
            k += 1
        return s, c

    # Tanh-sinh quadrature on [0, pi/2] for G_FCC(3) = (1/pi^2) int_0^{pi/2} K(sqrt(3 + sin^2 th)/2) dth
    # where kp = cos(th)/2
    h_ts = D("0.08")
    half_pi = pi_d / 2
    quarter_pi = pi_d / 4
    acc_g0 = D(0)
    for k in range(-50, 51):
        u = D(k) * h_ts
        eu = u.exp()
        e_mu = D(1) / eu
        sinh_u = (eu - e_mu) / 2
        cosh_u = (eu + e_mu) / 2
        arg = half_pi * sinh_u
        e_a = arg.exp()
        e_ma = D(1) / e_a
        tanh_a = (e_a - e_ma) / (e_a + e_ma)
        sech2_a = D(4) / ((e_a + e_ma) ** 2)
        th = quarter_pi * (D(1) + tanh_a)
        w = quarter_pi * h_ts * half_pi * cosh_u * sech2_a
        if th < half_pi - D("1e-40"):
            _, c_th = dec_sin_cos(th)
            kp = c_th / 2
            K_val = pi_d / (2 * dec_agm(D(1), kp))
            acc_g0 += w * K_val
    G0_watson = acc_g0 / (pi_d * pi_d)

    # 5. 32D U_{D10} chiral Dirac slopes (+-1 +- 4 sqrt(2)) / 31 (CRY-392)
    ctx16 = build_basis_B_and_U1_to_8()
    hatT_16 = [sp_to_mat(ctx16["rho_B_q_root"][e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(ctx16["rho_B_q_root"][e8.neg(e8.THETA)]))
    I2 = [[1, 0], [0, 1]]
    sz = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)

    def kron(A, B):
        return [[A[i // len(B)][j // len(B[0])] * B[i % len(B)][j % len(B[0])]
                 for j in range(len(A[0]) * len(B[0]))] for i in range(len(A) * len(B))]

    T32 = [kron(hatT_16[k], I2) for k in range(8)] + [kron(hatT_16[8], sz), kron(I16, J2)]
    Z32 = kron(I16, sz)
    S32 = [mat_add(I32, Tk) for Tk in T32]
    SF = I32
    for k in F10:
        SF = mat_mul(S32[k], SF)
    SG = I32
    for k in G10:
        SG = mat_mul(S32[k], SG)
    SD = mat_mul(SG, SF)  # 32 * U_{D10}
    assert sum(SD[i][i] for i in range(32)) == 32

    # Check SD^31 == 32^31 * I32
    SD_pows = [I32]
    for _ in range(30):
        SD_pows.append(mat_mul(SD, SD_pows[-1]))
    assert mat_mul(SD, SD_pows[-1]) == [[(32 ** 31) if i == j else 0 for j in range(32)] for i in range(32)]

    # Q0 = (1/31) sum_{m=0}^{30} (SD / 32)^m -> scale by 31 * 32^30
    scale_Q = 31 * (32 ** 30)
    Q0_num = [[0] * 32 for _ in range(32)]
    for m, Pm in enumerate(SD_pows):
        fac = 32 ** (30 - m)
        for i in range(32):
            for j in range(32):
                Q0_num[i][j] += fac * Pm[i][j]
    # Check Q0^2 == Q0 and tr(Q0) == 2
    assert sum(Q0_num[i][i] for i in range(32)) == 2 * scale_Q
    M_slope_num = mat_mul(Q0_num, mat_mul(Z32, Q0_num))
    tr_slope = F(sum(M_slope_num[i][i] for i in range(32)), scale_Q ** 2)
    M_slope_sq_num = mat_mul(M_slope_num, M_slope_num)
    tr_slope_sq = F(sum(M_slope_sq_num[i][i] for i in range(32)), scale_Q ** 4)
    assert tr_slope == F(2, 31)
    assert tr_slope_sq == F(66, 961)
    s_plus = (D(4) * D(2).sqrt() + D(1)) / D(31)
    s_minus = (D(4) * D(2).sqrt() - D(1)) / D(31)

    # 6. Exact Delta_4 anisotropy ratios directly from E_8 roots (CRY-370 / run1554)
    pf_minus_128 = [r for r in e8.ROOTS if r[5] % 2 != 0]
    pf_plus_112 = [r for r in e8.ROOTS if r[5] % 2 == 0]
    assert len(pf_minus_128) == 128 and len(pf_plus_112) == 112

    def eval_delta4_ratio(v):
        nv2 = pair8_frac(v, v)
        m4 = sum((pair8_frac(v, r) ** 4 for r in pf_minus_128), F(0)) / (128 * nv2 * nv2)
        p4 = sum((pair8_frac(v, r) ** 4 for r in pf_plus_112), F(0)) / (112 * nv2 * nv2)
        return m4 - p4

    C8_inv_d4 = inv_matrix_frac(e8.CARTAN)
    d4_kmatter = eval_delta4_ratio(e8.add(e8.node(1), e8.node(4)))
    d4_rho = eval_delta4_ratio(e8.RHO)
    d4_alpha1 = eval_delta4_ratio(e8.node(0))
    d4_w_T3 = eval_delta4_ratio(mat_vec(C8_inv_d4, (0, 1, 0, F(-1, 2), 0, 0, 0, 0)))
    d4_w_YA = eval_delta4_ratio(mat_vec(C8_inv_d4, (0, 0, 0, F(-5, 6), 1, 0, 0, 0)))
    d4_w_Q = eval_delta4_ratio(mat_vec(C8_inv_d4, (0, 1, 0, F(-4, 3), 1, 0, 0, 0)))
    assert d4_kmatter == F(-3, 16) and d4_rho == F(3, 64) and d4_alpha1 == F(-3, 56)

    return {
        "lambda_lehmer_dec20": dec_str(lambda_lehmer, 20),
        "lambda_lehmer": float(lambda_lehmer),
        "inv_lambda_lehmer": float(D(1) / lambda_lehmer),
        "ln_lambda_lehmer": float(lambda_lehmer.ln()),
        "gamma_E10_dec20": dec_str(gamma_E10, 20),
        "gamma_E10": float(gamma_E10),
        "inv_gamma_E10": float(t1_E10),
        "ln_gamma_E10": float(gamma_E10.ln()),
        "gamma_inf_dec20": dec_str(gamma_inf, 20),
        "gamma_inf": float(gamma_inf),
        "inv_gamma_inf": float(t_inf),
        "ln_gamma_inf": float(gamma_inf.ln()),
        "G0_E6xA3_watson_dec20": dec_str(G0_watson, 20),
        "G0_E6xA3_watson": float(G0_watson),
        "inv_G0_E6xA3": float(D(1) / G0_watson),
        "dirac_32D_tr_Q0Z32Q0": fr(tr_slope),
        "dirac_32D_tr_sq": fr(tr_slope_sq),
        "dirac_32D_slope_plus": float(s_plus),
        "dirac_32D_slope_minus": float(s_minus),
        "euler_W_E8": fr(euler_N[8]),
        "euler_W_E9": fr(euler_N[9]),
        "euler_W_E10": fr(euler_N[10]),
        "euler_W_E11": fr(euler_N[11]),
        "a1_E10_times_WE8": fr(a1_E10 * WE8),
        "delta4_bounds_exact": {
            "kMatter_alpha2_plus_alpha5": fr(d4_kmatter),
            "rho": fr(d4_rho),
            "alpha1": fr(d4_alpha1),
            "w_T3L": fr(d4_w_T3),
            "w_YA": fr(d4_w_YA),
            "w_Q": fr(d4_w_Q),
        },
    }


def run_part20c(part20a_ctx, part20b_ctx):
    t0 = time.perf_counter()
    print("\n=== PART 20c: Anti-Numerology Blind Scoreboard of Clean-Crystal Invariants ===")

    spec = compute_crystal_spectral_and_coxeter_invariants()

    # Compute exact Dynkin indices T(R) and quadratic Casimirs C_2(R) directly from E_8 roots
    h_T3L = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_T3L"])
    h_T3c = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_T3c"])
    R = e8.ROOTS
    # Subsets inside E_8 realising each rep:
    # SU(2) fund 2: (nu, e) in copy 1; adj 3: storey(2) weak roots
    su2_2 = [r for r in sixteen.UP if pair8_frac(h_T3L, r) != 0 and charges.colour(r) == (0, 0)]
    su2_adj = [r for r in R if r[0] == 0 and all(r[k] == 0 for k in range(2, 8))]
    # SU(3) fund 3: u quarks in copy 1; adj 8: nodes {1,3} roots
    su3_3 = [r for r in sixteen.UP if pair8_frac(h_T3L, r) == F(1, 2) and charges.colour(r) != (0, 0)]
    su3_adj = [r for r in R if r[1] == 0 and all(r[k] == 0 for k in range(3, 8))]
    # SU(5) fund 5: 5bar of copy 1 (4*X = +3); adj 24: storey(4)
    h_X = tuple(F(x) for x in part20a_ctx["cartan_vectors_8D"]["h_X_SU5"])
    su5_5bar = [r for r in sixteen.UP if int(4 * pair8_frac(h_X, r)) == 3]
    su5_adj = e8.storey(4)
    # SO(10): 10 = triple (2,1,0); 16 = sixteen.UP; adj 45 = storey(5)
    so10_10 = [r for r in R if (r[5], r[6], r[7]) == (2, 1, 0)]
    so10_16 = sixteen.UP
    so10_adj = e8.storey(5)
    # E_6: 27 = slab 7 slice v[6]==1, v[7]==0 (contains 1 + 10 + 16); adj 78 = storey(6)
    e6_27 = [r for r in R if r[6] == 1 and r[7] == 0]
    e6_adj = e8.storey(6)
    # E_7: 56 = slab 8 slice v[7]==1 (56 roots of 56 in E_8 -> E_7 x A_1!); adj 133 = storey(7)
    e7_56 = [r for r in R if r[7] == 1]
    e7_adj = e8.storey(7)
    assert len(su2_2) == 2 and len(su3_3) == 3 and len(su5_5bar) == 5
    assert len(so10_10) == 10 and len(so10_16) == 16 and len(e6_27) == 27 and len(e7_56) == 56

    def dynkin_T(roots_list, gen):
        return sum((pair8_frac(gen, r) ** 2 for r in roots_list), F(0))

    T_su2_2 = dynkin_T(su2_2, h_T3L)
    T_su2_3 = dynkin_T(su2_adj, h_T3L)
    T_su3_3 = dynkin_T(su3_3, h_T3c)
    T_su3_8 = dynkin_T(su3_adj, h_T3c)
    T_su5_5 = dynkin_T(su5_5bar, h_T3L)
    T_su5_24 = dynkin_T(su5_adj, h_T3L)
    T_so10_10 = dynkin_T(so10_10, h_T3L)
    T_so10_16 = dynkin_T(so10_16, h_T3L)
    T_so10_45 = dynkin_T(so10_adj, h_T3L)
    T_e6_27 = dynkin_T(e6_27, h_T3L)
    T_e6_78 = dynkin_T(e6_adj, h_T3L)
    T_e7_56 = dynkin_T(e7_56, h_T3L)
    T_e7_133 = dynkin_T(e7_adj, h_T3L)
    T_e8_248 = dynkin_T(R, h_T3L)

    casimirs = {
        "SU(2)": {"T_fund": T_su2_2, "C2_fund": T_su2_2 * 3 / 2, "C2_adj": T_su2_3, "T_adj": T_su2_3},
        "SU(3)": {"T_fund": T_su3_3, "C2_fund": T_su3_3 * 8 / 3, "C2_adj": T_su3_8, "T_adj": T_su3_8},
        "SU(5)": {"T_fund": T_su5_5, "C2_fund": T_su5_5 * 24 / 5, "C2_adj": T_su5_24, "T_adj": T_su5_24},
        "SO(10)_10": {"T_10": T_so10_10, "C2_10": T_so10_10 * 45 / 10, "C2_adj": T_so10_45, "T_adj": T_so10_45},
        "SO(10)_16": {"T_16": T_so10_16, "C2_16": T_so10_16 * 45 / 16, "C2_adj": T_so10_45, "T_adj": T_so10_45},
        "E_6_27": {"T_27": T_e6_27, "C2_27": T_e6_27 * 78 / 27, "C2_adj": T_e6_78, "T_adj": T_e6_78},
        "E_7_56": {"T_56": T_e7_56, "C2_56": T_e7_56 * 133 / 56, "C2_adj": T_e7_133, "T_adj": T_e7_133},
        "E_8_248": {"T_248": T_e8_248, "C2_248": T_e8_248, "C2_adj": T_e8_248, "T_adj": T_e8_248},
    }
    assert casimirs["SU(2)"]["C2_fund"] == F(3, 4) and casimirs["SU(3)"]["C2_fund"] == F(4, 3)
    assert casimirs["SU(5)"]["C2_fund"] == F(12, 5) and casimirs["SO(10)_16"]["C2_16"] == F(45, 8)
    assert casimirs["E_6_27"]["C2_27"] == F(26, 3) and casimirs["E_7_56"]["C2_56"] == F(57, 4)
    assert casimirs["E_8_248"]["C2_248"] == F(30)

    # Build COMPLETE list of canonical clean-crystal dimensionless invariants (ZERO tuning!)
    invariants = []

    def add_inv(name, val, exact_str, category, source):
        invariants.append({
            "name": name,
            "value": float(val),
            "exact": exact_str,
            "category": category,
            "source": source,
        })

    # Category A: Exact Lie-group / lattice integers & canonical structural fractions
    ints_and_dims = [
        ("rank(E_8)", 8, "8", "tower/e8.py"),
        ("dim(SM) = 8+3+1", 12, "12", "tower/standard_model.py"),
        ("dim(A_3)", 15, "15", "tower/e8.py"),
        ("dim(spinor D_5)", 16, "16", "tower/sixteen.py"),
        ("dim(A_4 = SU(5))", 24, "24", "tower/e8.py"),
        ("Coxeter h(E_8)", 30, "30", "CRY-018"),
        ("dim(spinor E_8/E_{10}) = slab 6", 32, "32", "tower/e8.py"),
        ("dim(D_5 = SO(10))", 45, "45", "tower/e8.py"),
        ("|roots(D_5)|", 40, "40", "tower/e8.py"),
        ("4 * 16 matter roots", 64, "64", "tower/standard_model.py"),
        ("dim(E_6)", 78, "78", "tower/e8.py"),
        ("|P_F = +1 roots|", 112, "112", "CRY-286"),
        ("|roots^+(E_8)|", 120, "120", "tower/e8.py"),
        ("|P_F = -1 matter roots|", 128, "128", "CRY-286"),
        ("dim(E_7)", 133, "133", "tower/e8.py"),
        ("|roots(E_8)|", 240, "240", "tower/e8.py"),
        ("dim(E_8)", 248, "248", "tower/e8.py"),
    ]
    for nm, val, ex, src in ints_and_dims:
        add_inv(nm, val, ex, "A_group_integer", src)
        add_inv(f"1 / ({nm})", F(1, val), f"1/{val}", "A_group_reciprocal", src)

    canon_ratios = [
        ("observer tick share 2/9", F(2, 9), "CRY-265/268/270"),
        ("rank(E_8) / h(E_8) = 8/30", F(4, 15), "tower/e8.py"),
        ("dim(SM) / dim(D_5) = 12/45", F(4, 15), "tower/e8.py"),
        ("dim(SM) / dim(E_8) = 12/248", F(3, 62), "tower/e8.py"),
        ("dim(D_5) / dim(E_8) = 45/248", F(45, 248), "tower/e8.py"),
        ("dim(E_7) / dim(E_8) = 133/248", F(133, 248), "tower/e8.py"),
        ("|matter roots| / |roots(E_8)| = 128/240", F(8, 15), "CRY-286"),
        ("|gauge roots| / |roots(E_8)| = 112/240", F(7, 15), "CRY-286"),
        ("dim(E_8) / |roots(E_8)| = 248/240", F(31, 30), "tower/e8.py"),
    ]
    for nm, fr_val, src in canon_ratios:
        add_inv(nm, fr_val, fr(fr_val), "A_structural_ratio", src)

    # Category B: Charge trace & Casimir ratios
    trace_cas_ratios = [
        ("sin^2(theta_W)_tree = Tr(T3L^2)/Tr(Q^2)", F(3, 8), "CRY-010"),
        ("cos^2(theta_W)_tree = Tr(Y^2)/Tr(Q^2)", F(5, 8), "CRY-010"),
        ("k_Y = Tr(Y^2)/Tr(T3L^2)", F(5, 3), "CRY-010"),
        ("Tr(Z_GUT^2)/Tr(Q^2) (NOT sin^2 theta_W)", F(15, 64), "CRY-344 / run1592"),
        ("C2(SU(2)_2)/C2(SU(2)_adj)", casimirs["SU(2)"]["C2_fund"] / casimirs["SU(2)"]["C2_adj"], "SU(2) Casimir"),
        ("C2(SU(3)_3)/C2(SU(3)_adj)", casimirs["SU(3)"]["C2_fund"] / casimirs["SU(3)"]["C2_adj"], "SU(3) Casimir"),
        ("C2(SU(5)_5)/C2(SU(5)_adj)", casimirs["SU(5)"]["C2_fund"] / casimirs["SU(5)"]["C2_adj"], "SU(5) Casimir"),
        ("C2(SO(10)_16)/C2(SO(10)_45)", casimirs["SO(10)_16"]["C2_16"] / casimirs["SO(10)_16"]["C2_adj"], "SO(10) Casimir"),
        ("T(SO(10)_16)/T(SO(10)_45)", casimirs["SO(10)_16"]["T_16"] / casimirs["SO(10)_16"]["T_adj"], "SO(10) Dynkin"),
        ("C2(E_6_27)/C2(E_6_78)", casimirs["E_6_27"]["C2_27"] / casimirs["E_6_27"]["C2_adj"], "E_6 Casimir"),
        ("C2(E_7_56)/C2(E_7_133)", casimirs["E_7_56"]["C2_56"] / casimirs["E_7_56"]["C2_adj"], "E_7 Casimir"),
        ("1 / C2(E_8_adj)", F(1) / casimirs["E_8_248"]["C2_adj"], "E_8 Casimir"),
    ]
    for nm, fr_val, src in trace_cas_ratios:
        add_inv(nm, fr_val, fr(fr_val), "B_trace_casimir", src)
    add_inv("cos(theta_W)_tree = sqrt(5/8)", math.sqrt(5.0 / 8.0), "sqrt(5/8)", "B_trace_casimir", "CRY-010")

    # Category C: Coxeter / Steinberg 1/W_{E_N}
    add_inv("a_1(E_10) * |W(E_8)|", F(spec["a1_E10_times_WE8"]), spec["a1_E10_times_WE8"], "C_steinberg", "CRY-370")
    add_inv("chi(W(E_8)) = 1/|W(E_8)|", F(spec["euler_W_E8"]), spec["euler_W_E8"], "C_steinberg", "CRY-370")
    add_inv("chi(W(E_10))", F(spec["euler_W_E10"]), spec["euler_W_E10"], "C_steinberg", "CRY-370")
    add_inv("|chi(W(E_11))|", -F(spec["euler_W_E11"]), fr(-F(spec["euler_W_E11"])), "C_steinberg", "CRY-370")

    # Category D: Spectral, Dynamical, & Brillouin-Zone invariants
    add_inv("lambda_Lehmer (D_10)", spec["lambda_lehmer"], spec["lambda_lehmer_dec20"], "D_spectral", "CRY-392")
    add_inv("1 / lambda_Lehmer", spec["inv_lambda_lehmer"], "1/lambda_Lehmer", "D_spectral", "CRY-392")
    add_inv("ln(lambda_Lehmer)", spec["ln_lambda_lehmer"], "ln(lambda_Lehmer)", "D_spectral", "CRY-381")
    add_inv("gamma_{E10} (Steinberg pole)", spec["gamma_E10"], spec["gamma_E10_dec20"], "D_spectral", "CRY-370")
    add_inv("t_1(E_10) = 1 / gamma_{E10}", spec["inv_gamma_E10"], "1/gamma_E10", "D_spectral", "CRY-370")
    add_inv("ln(gamma_{E10})", spec["ln_gamma_E10"], "ln(gamma_E10)", "D_spectral", "CRY-370")
    add_inv("gamma_inf (F_inf limit)", spec["gamma_inf"], spec["gamma_inf_dec20"], "D_spectral", "CRY-374")
    add_inv("t_inf = 1 / gamma_inf", spec["inv_gamma_inf"], "1/gamma_inf", "D_spectral", "CRY-374")
    add_inv("ln(gamma_inf)", spec["ln_gamma_inf"], "ln(gamma_inf)", "D_spectral", "CRY-374")
    add_inv("Watson G_0 (E_6 x A_3)", spec["G0_E6xA3_watson"], spec["G0_E6xA3_watson_dec20"], "D_spectral", "CRY-370")
    add_inv("1 / G_0 (E_6 x A_3)", spec["inv_G0_E6xA3"], "1/G_0", "D_spectral", "CRY-370")
    add_inv("32D Dirac slope (4*sqrt(2)+1)/31", spec["dirac_32D_slope_plus"], "(4*sqrt(2)+1)/31", "D_spectral", "CRY-392")
    add_inv("32D Dirac slope (4*sqrt(2)-1)/31", spec["dirac_32D_slope_minus"], "(4*sqrt(2)-1)/31", "D_spectral", "CRY-392")
    d4_up = F(spec["delta4_bounds_exact"]["rho"])
    d4_lo = -F(spec["delta4_bounds_exact"]["kMatter_alpha2_plus_alpha5"])
    add_inv("Delta_4 upper bound +3/64", d4_up, fr(d4_up), "D_spectral", "CRY-370 / run1592")
    add_inv("|Delta_4 lower bound| 3/16", d4_lo, fr(d4_lo), "D_spectral", "CRY-370 / run1592")

    # External Place 6 measured targets (ONLY for blind comparison!)
    targets = {
        "sin2_thetaW_MZ": 0.23122,
        "alpha_EM_MZ": 1.0 / 127.951,
        "alpha_EM_inv_MZ": 127.951,
        "alpha_EM_0": 1.0 / 137.035999,
        "alpha_EM_inv_0": 137.035999,
        "alpha_s_MZ": 0.1180,
        "mW_over_mZ": 0.88145,
        "mH_over_mZ": 1.37355,
    }

    # Evaluate every invariant against every target blindly
    scoreboard = []
    near_hits_1pct = []
    near_hits_5pct = []
    for inv in invariants:
        v = inv["value"]
        errs = {}
        best_t = None
        best_abs_rel = float("inf")
        for tname, tval in targets.items():
            rel = (v - tval) / tval
            errs[tname] = round(rel, 6)
            if abs(rel) < best_abs_rel:
                best_abs_rel = abs(rel)
                best_t = tname
        entry = {
            "name": inv["name"],
            "category": inv["category"],
            "exact": inv["exact"],
            "value": round(v, 10),
            "closest_target": best_t,
            "closest_rel_err": round(errs[best_t], 6),
            "closest_pct": round(100.0 * errs[best_t], 3),
            "rel_errors": errs,
        }
        scoreboard.append(entry)
        if best_abs_rel <= 0.01:
            near_hits_1pct.append(entry)
        if best_abs_rel <= 0.05:
            near_hits_5pct.append(entry)

    # For each target, find the closest crystal invariant & list structural vs blind
    closest_per_target = {}
    for tname, tval in targets.items():
        ranked = sorted(
            scoreboard,
            key=lambda e: abs(e["rel_errors"][tname]),
        )
        closest_per_target[tname] = {
            "target_value": tval,
            "top_3_blind_closest": [
                {
                    "invariant": r["name"],
                    "value": r["value"],
                    "exact": r["exact"],
                    "rel_err_pct": round(100.0 * r["rel_errors"][tname], 4),
                }
                for r in ranked[:3]
            ],
        }

    # Look-elsewhere Monte Carlo estimate: how many random hits <= 1% and <= 5% occur
    # if we draw len(invariants) log-uniform random numbers on [1e-3, 300] (plus exact 0/tiny excluded)
    # against the same 8 targets?
    nonzero_vals = [inv["value"] for inv in invariants if inv["value"] > 1e-4]
    rng = random.Random(1592)
    n_trials = 2000
    lo_log = math.log(min(nonzero_vals))
    hi_log = math.log(max(nonzero_vals))
    t_vals = list(targets.values())
    cnt_1pct = 0
    cnt_5pct = 0
    for _ in range(n_trials):
        h1, h5 = 0, 0
        for _k in range(len(nonzero_vals)):
            rv = math.exp(rng.uniform(lo_log, hi_log))
            min_r = min(abs(rv - tv) / tv for tv in t_vals)
            if min_r <= 0.01:
                h1 += 1
            if min_r <= 0.05:
                h5 += 1
        cnt_1pct += h1
        cnt_5pct += h5
    expected_1pct = cnt_1pct / n_trials
    expected_5pct = cnt_5pct / n_trials

    # Deduplicated 6-target look-elsewhere check (removing reciprocal target aliases alpha_EM_inv_*
    # and reciprocal invariant duplicates so every independent pair is counted once)
    targets_6 = {
        "sin2_thetaW_MZ": targets["sin2_thetaW_MZ"],
        "alpha_EM_MZ": targets["alpha_EM_MZ"],
        "alpha_EM_0": targets["alpha_EM_0"],
        "alpha_s_MZ": targets["alpha_s_MZ"],
        "mW_over_mZ": targets["mW_over_mZ"],
        "mH_over_mZ": targets["mH_over_mZ"],
    }
    dedup_invs = [
        inv for inv in invariants
        if inv["value"] > 1e-4
        and inv["category"] != "A_group_reciprocal"
        and not inv["name"].startswith("1 / ")
        and not inv["name"].startswith("t_1(E_10)")
        and not inv["name"].startswith("t_inf")
    ]
    # Also include the natural dimensionless reciprocals in (0, 1) cleanly as 1/N where N > 1
    # Wait: better to count unique crystal quantities (each x tested against both t and 1/t for alpha_EM?
    # Here test all unique non-reciprocal crystal quantities in (0, 2) + raw integers against the 6 targets
    # OR count distinct (invariant, independent_target) hits <= 1% and <= 5%!)
    # Check unique hits where each (x or 1/x, target or 1/target) counts once:
    uniq_1pct = []
    uniq_5pct = []
    for inv in invariants:
        if inv["value"] <= 1e-4:
            continue
        if inv["category"] == "A_group_reciprocal" or inv["name"].startswith("1 / ") or inv["name"].startswith("t_"):
            continue
        v = inv["value"]
        for tname, tval in targets_6.items():
            # Check both v vs tval and (1/v) vs tval (equiv to v vs 1/tval for alpha_EM)
            r1 = abs(v - tval) / tval
            r2 = abs((1.0 / v) - tval) / tval
            best_r = min(r1, r2)
            if best_r <= 0.01:
                uniq_1pct.append((inv["name"], tname, round(100.0 * best_r, 3)))
            if best_r <= 0.05:
                uniq_5pct.append((inv["name"], tname, round(100.0 * best_r, 3)))

    rng6 = random.Random(1593)
    t6_vals = list(targets_6.values())
    dedup_vals = [inv["value"] for inv in dedup_invs]
    lo6 = math.log(min(dedup_vals))
    hi6 = math.log(max(dedup_vals))
    c6_1, c6_5 = 0, 0
    for _ in range(n_trials):
        for _k in range(len(dedup_vals)):
            rv = math.exp(rng6.uniform(lo6, hi6))
            min_r = min(min(abs(rv - tv) / tv, abs((1.0 / rv) - tv) / tv) for tv in t6_vals)
            if min_r <= 0.01:
                c6_1 += 1
            if min_r <= 0.05:
                c6_5 += 1
    exp6_1pct = c6_1 / n_trials
    exp6_5pct = c6_5 / n_trials

    print(f"  [20c] Collected {len(invariants)} clean-crystal invariants ({len(nonzero_vals)} in [1e-4, 300]).")
    print(f"  [20c] Blind hits <= 1%: {len(near_hits_1pct)} (null log-uniform expectation: {expected_1pct:.2f}); "
          f"<= 5%: {len(near_hits_5pct)} (null expectation: {expected_5pct:.2f}).")
    print(f"  [20c] Deduplicated ({len(dedup_vals)} unique crystal quantities x 6 targets, testing v & 1/v): "
          f"<= 1%: {len(uniq_1pct)} (null exp {exp6_1pct:.2f}); <= 5%: {len(uniq_5pct)} (null exp {exp6_5pct:.2f}).")
    for tname, info in closest_per_target.items():
        top = info["top_3_blind_closest"][0]
        print(f"  [20c] Target {tname:18s}={info['target_value']:10.6f} -> blind closest: {top['invariant']} "
              f"({top['value']:.6f}, {top['rel_err_pct']:+.2f}%)")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "spectral_and_coxeter": spec,
        "casimirs_exact": {
            grp: {k: fr(v) for k, v in d.items()} for grp, d in casimirs.items()
        },
        "n_invariants": len(invariants),
        "n_nonzero_in_band": len(nonzero_vals),
        "targets_PDG_CODATA": targets,
        "blind_scoreboard": scoreboard,
        "near_hits_1pct": near_hits_1pct,
        "near_hits_5pct": near_hits_5pct,
        "closest_per_target": closest_per_target,
        "look_elsewhere_check": {
            "n_monte_carlo": n_trials,
            "band_min": min(nonzero_vals),
            "band_max": max(nonzero_vals),
            "observed_hits_1pct": len(near_hits_1pct),
            "expected_random_hits_1pct": round(expected_1pct, 3),
            "observed_hits_5pct": len(near_hits_5pct),
            "expected_random_hits_5pct": round(expected_5pct, 3),
            "deduplicated_6_targets": {
                "n_unique_crystal_quantities": len(dedup_vals),
                "n_targets": 6,
                "observed_hits_1pct": len(uniq_1pct),
                "hits_1pct_detail": uniq_1pct,
                "expected_random_hits_1pct": round(exp6_1pct, 3),
                "observed_hits_5pct": len(uniq_5pct),
                "hits_5pct_detail": uniq_5pct,
                "expected_random_hits_5pct": round(exp6_5pct, 3),
            },
        },
        "honest_structural_verdict": {
            "genuinely_fixed_by_crystal": [
                "Exact SM gauge group A_2 x A_1 x U(1)_Y inside D_5 = SO(10) and E_8",
                "Exact SM + Pati-Salam quantum numbers of all 16 fermions in one generation",
                "Exact 6/6 SM anomaly cancellation + D_5/Pati-Salam anomaly cancellation forcing nu_R^c",
                "Exact GUT hypercharge normalization k_Y = 5/3 and tree-level sin^2(theta_W) = 3/8, cos(theta_W) = sqrt(5/8)",
            ],
            "NOT_determined_by_crystal": [
                "Bare unified coupling alpha_GUT or fine-structure constant alpha_EM^{-1}(0) = 137.035999",
                "Symmetry-breaking scales M_GUT, M_PS, and M_Z (and doublet-triplet / Higgs threshold content)",
                "Low-energy strong coupling alpha_s(M_Z) = 0.1180 (depends on running from put-in scales)",
                "Higgs quartic coupling lambda_H and m_H / m_Z = 1.37355",
            ],
        },
    }


def main():
    t_start = time.perf_counter()
    out_dir = "<local-path>"
    os.makedirs(out_dir, exist_ok=True)

    p20a = run_part20a()
    p20b = run_part20b(p20a)
    p20c = run_part20c(p20a, p20b)

    total_sec = round(time.perf_counter() - t_start, 3)
    results = {
        "meta": {
            "run": 1592,
            "trial": 20,
            "wave": "26B / Phase 3A",
            "date": "2026-11-28",
            "python_version": sys.version.split()[0],
            "total_runtime_sec": total_sec,
            "clean_crystal_only": True,
            "old_map_imports": False,
        },
        "part20a_gauge_and_anomalies": p20a,
        "part20b_weinberg_and_rg": p20b,
        "part20c_blind_scoreboard": p20c,
    }

    out_path = os.path.join(out_dir, "results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nCompleted run1592 in {total_sec}s. Wrote {out_path}")


if __name__ == "__main__":
    main()
