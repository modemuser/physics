"""Run 1502: Lifting the matter sign n_2^2 * n_5^2 and the Tits double cover to E9, E10, and E11.

Pure Python 3.9 stdlib only (integers and Fractions). Clean crystal only.
"""
import json
import os
import sys
from collections import Counter, defaultdict, deque

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model


# ---------------------------------------------------------------------------
# Cartan matrices C8, C9, C10, C11 and basic bilinear forms
# ---------------------------------------------------------------------------
def build_c11():
    C = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            C[i][j] = stack.C10[i][j]
    C[10][10] = 2
    C[9][10] = C[10][9] = -1
    return C


C8 = e8.CARTAN
C9 = stack.C9
C10 = stack.C10
C11 = build_c11()

V_ORTH_11 = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0, 1)


def pair_N(C, a, b):
    N = len(C)
    return sum(a[i] * C[i][j] * b[j] for i in range(N) for j in range(N))


def B_N(C, a, b):
    N = len(C)
    return sum(a[i] * C[i][j] * b[j] for i in range(N) for j in range(i + 1, N))


def eps_N(C, a, b):
    return 1 if B_N(C, a, b) % 2 == 0 else -1


def mirror_N(C, i, r):
    p = sum(C[i][k] * r[k] for k in range(len(r)))
    return tuple(r[k] - (p if k == i else 0) for k in range(len(r)))


# ---------------------------------------------------------------------------
# Universal Tits reflection n_i and its inverse on any real root r in Z^N
# ---------------------------------------------------------------------------
def apply_n(C, i, r, sgn=1):
    """Exact Tits lift n_i(X_r) = (-1)^(p*(p+1)//2 + p * B_N(alpha_i, r)) * X_{s_i(r)}."""
    N = len(C)
    p = sum(C[i][k] * r[k] for k in range(N))
    sr = tuple(r[k] - (p if k == i else 0) for k in range(N))
    # B_N(alpha_i, r) = sum_{j > i} C[i][j] * r[j]
    b = sum(C[i][j] * r[j] for j in range(i + 1, N))
    exp = (p * (p + 1)) // 2 + p * b
    return sr, (sgn if exp % 2 == 0 else -sgn)


def apply_n_inv(C, i, r, sgn=1):
    """Exact inverse n_i^{-1} = n_i^3 = (-1)^(p*(p-1)//2 + p * B_N(alpha_i, r)) * X_{s_i(r)}."""
    N = len(C)
    p = sum(C[i][k] * r[k] for k in range(N))
    sr = tuple(r[k] - (p if k == i else 0) for k in range(N))
    b = sum(C[i][j] * r[j] for j in range(i + 1, N))
    exp = (p * (p - 1)) // 2 + p * b
    return sr, (sgn if exp % 2 == 0 else -sgn)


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
    """Apply a sequence of signed generators [(idx, +1/-1), ...] left-to-right in evaluation order:
    word = [g_1, g_2, ..., g_m] applies g_1 first, then g_2, ..., then g_m.
    """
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
    """Inverse of an evaluation-order word [(idx, power), ...]."""
    return [(idx, -power) for idx, power in reversed(word)]


# ---------------------------------------------------------------------------
# Coordinate conversions (E9, E10, E11)
# ---------------------------------------------------------------------------
def xlf_to_vec10(x, L, f):
    v8 = f + L
    return tuple(x[i] + v8 * e8.THETA[i] for i in range(8)) + (v8, L)


def vec10_to_xlf(v):
    L = v[9]
    f = v[8] - v[9]
    x = tuple(v[i] - v[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)


def xlf_k_to_vec11(x, L, f, k):
    y10 = xlf_to_vec10(x, L, f)
    return tuple(y10[i] + k * V_ORTH_11[i] for i in range(10)) + (k,)


def vec11_to_xlf_k(v):
    k = v[10]
    y10 = tuple(v[i] - k * V_ORTH_11[i] for i in range(10))
    x, L, f = vec10_to_xlf(y10)
    return (x, L, f, k)


def build_h2_x_vectors():
    """All 2160 vectors x in E8 root lattice with pair(x, x) = 4."""
    h2 = set()
    R = e8.ROOTS
    for a in R:
        for b in R:
            if e8.pair(a, b) == 0:
                h2.add(e8.add(a, b))
    assert len(h2) == 2160
    return sorted(h2)


# ---------------------------------------------------------------------------
# Part 1: Verify exact real-root Tits lift on E8, E9, E10, E11
# ---------------------------------------------------------------------------
def verify_tits_on_set(C, roots, label):
    N = len(C)
    n2_ok = 0
    n4_ok = 0
    inv_ok = 0
    braid_ok = 0
    comm_ok = 0
    p_seen = set()

    for r in roots:
        assert pair_N(C, r, r) == 2
        for i in range(N):
            p = sum(C[i][k] * r[k] for k in range(N))
            p_seen.add(p)
            r1, s1 = apply_n(C, i, r, 1)
            assert pair_N(C, r1, r1) == 2
            ri, si = apply_n_inv(C, i, r1, s1)
            assert (ri, si) == (r, 1)
            inv_ok += 1

            r2, s2 = apply_n(C, i, r1, s1)
            assert r2 == r and s2 == (1 if p % 2 == 0 else -1)
            n2_ok += 1

            r3, s3 = apply_n(C, i, r2, s2)
            r4, s4 = apply_n(C, i, r3, s3)
            assert (r4, s4) == (r, 1)
            n4_ok += 1

            for j in range(i + 1, N):
                if C[i][j] == -1:
                    x1, sx1 = apply_n(C, i, r, 1)
                    x2, sx2 = apply_n(C, j, x1, sx1)
                    x3, sx3 = apply_n(C, i, x2, sx2)
                    y1, sy1 = apply_n(C, j, r, 1)
                    y2, sy2 = apply_n(C, i, y1, sy1)
                    y3, sy3 = apply_n(C, j, y2, sy2)
                    assert (x3, sx3) == (y3, sy3)
                    braid_ok += 1
                else:
                    x1, sx1 = apply_n(C, i, r, 1)
                    x2, sx2 = apply_n(C, j, x1, sx1)
                    y1, sy1 = apply_n(C, j, r, 1)
                    y2, sy2 = apply_n(C, i, y1, sy1)
                    assert (x2, sx2) == (y2, sy2)
                    comm_ok += 1

    return {
        "label": label,
        "N": N,
        "num_roots_tested": len(roots),
        "pairings_seen_on_initial_step": sorted(p_seen),
        "n2_checks_passed": n2_ok,
        "n4_checks_passed": n4_ok,
        "inv_checks_passed": inv_ok,
        "braid_checks_passed": braid_ok,
        "comm_checks_passed": comm_ok,
    }


def run_part1(h2_x):
    # 1a. Verify apply_n(C8) matches run 1419's exact E8 formula on all 240 roots x 8 nodes
    for r in e8.ROOTS:
        for j in range(8):
            aj = e8.node(j)
            p = e8.pair(r, aj)
            sr_univ, s_univ = apply_n(C8, j, r, 1)
            sr_ref = e8.mirror_node(j, r)
            if r == aj or r == e8.neg(aj):
                s_ref = -1
            elif p == 0:
                s_ref = 1
            elif p == -1:
                s_ref = eps_N(C8, aj, r)
            elif p == 1:
                s_ref = -eps_N(C8, aj, r)
            else:
                raise AssertionError(p)
            assert sr_univ == sr_ref and s_univ == s_ref

    # E9 stack roots f = -2..2 (1200 roots)
    e9_roots = [stack.of_pair(a, f) for f in range(-2, 3) for a in e8.ROOTS]
    res_e9 = verify_tits_on_set(C9, e9_roots, "E9_stack_f_-2_to_2")

    # E10 places (h=0, h=1, h=2) and L=2,f=0 roots (2641 roots)
    e10_roots = [xlf_to_vec10((0,) * 8, 1, -1)]
    e10_roots.extend(xlf_to_vec10(a, 1, 0) for a in e8.ROOTS)
    e10_roots.extend(xlf_to_vec10(x, 1, 1) for x in h2_x)
    e10_roots.extend(xlf_to_vec10(a, 2, 0) for a in e8.ROOTS)
    res_e10 = verify_tits_on_set(C10, e10_roots, "E10_h0_h1_h2_and_L2_f0")

    # E11 light-line (k=1) and bodies (k=2) (480 roots)
    e11_roots = [xlf_k_to_vec11(a, 1, 1, 1) for a in e8.ROOTS] + [
        xlf_k_to_vec11(a, 2, 2, 2) for a in e8.ROOTS
    ]
    res_e11 = verify_tits_on_set(C11, e11_roots, "E11_k1_lightline_and_k2_bodies")

    return {
        "matches_run1419_e8_identically": True,
        "E9": res_e9,
        "E10": res_e10,
        "E11": res_e11,
    }


# ---------------------------------------------------------------------------
# Part 2: Action of P_F = n_2^2 * n_5^2 and n_9^2, n_10^2, n_11^2 across E9, E10, E11
# ---------------------------------------------------------------------------
def sign_of_torus(C, nodes_0based, r):
    s = 1
    for i in nodes_0based:
        p = sum(C[i][k] * r[k] for k in range(len(C)))
        if p % 2 != 0:
            s = -s
    return s


def count_signs_240_by_sm(C, nodes_0based, lift_fn, SM):
    rows = SM["rows"]
    by_all = Counter()
    by_kind = defaultdict(Counter)
    by_group = defaultdict(Counter)
    by_block = defaultdict(Counter)
    by_ck = defaultdict(Counter)
    for row in rows:
        a = e8.ROOTS[row["i"]]
        v = lift_fn(a)
        s = sign_of_torus(C, nodes_0based, v)
        by_all[s] += 1
        by_kind[row["kind"]][s] += 1
        by_group[row["g"]][s] += 1
        by_block[row["blk"]][s] += 1
        ck = row["ck"] if row["ck"] is not None else "non_copy"
        by_ck[ck][s] += 1
    fmt = lambda d: {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(d.items())}
    return {
        "total": {"+1": by_all[1], "-1": by_all[-1]},
        "by_matter_kind": fmt(by_kind),
        "by_group": fmt(by_group),
        "by_block": fmt(by_block),
        "by_copy_kind": fmt(by_ck),
    }


def run_part2(h2_x, SM):
    # Check alpha_2 + alpha_5 pairings with alpha_1..alpha_11 (0-based indices 1 and 4)
    a25_11 = tuple((1 if k in (1, 4) else 0) for k in range(11))
    pairings_a25 = {}
    commutes_with_PF_e11 = {}
    test_e11_roots = (
        [tuple(1 if k == i else 0 for k in range(11)) for i in range(11)]
        + [xlf_k_to_vec11(a, 1, 1, 1) for a in e8.ROOTS]
        + [xlf_k_to_vec11(a, 2, 2, 2) for a in e8.ROOTS]
    )

    for j in range(11):
        aj = tuple(1 if k == j else 0 for k in range(11))
        pj = pair_N(C11, a25_11, aj)
        pairings_a25[f"alpha_{j+1}"] = pj
        # Directly test P_F * n_j vs n_j * P_F on all test_e11_roots
        all_comm = True
        all_n6_relation = True
        for r in test_e11_roots:
            # LHS: n_j first, then P_F
            rj, sj = apply_n(C11, j, r, 1)
            lhs_s = sj * sign_of_torus(C11, [1, 4], rj)
            # RHS: P_F first, then n_j
            s_pf = sign_of_torus(C11, [1, 4], r)
            rj2, sj2 = apply_n(C11, j, r, s_pf)
            assert rj == rj2
            if lhs_s != sj2:
                all_comm = False
            # Also check n_j * P_F * n_j^{-1} == P_F * n_j^2 when j == 5 (node 6)
            if j == 5:
                # n_6 * P_F * n_6^{-1} on r:
                r_inv, s_inv = apply_n_inv(C11, 5, r, 1)
                s_mid = s_inv * sign_of_torus(C11, [1, 4], r_inv)
                r_back, s_back = apply_n(C11, 5, r_inv, s_mid)
                assert r_back == r
                expected = sign_of_torus(C11, [1, 4], r) * sign_of_torus(C11, [5], r)
                if s_back != expected:
                    all_n6_relation = False
        commutes_with_PF_e11[f"n_{j+1}"] = all_comm
        if j == 5:
            assert all_n6_relation

    # Evaluate P_F, n_9^2, n_10^2, n_11^2 across sectors
    ops = {
        "P_F": [1, 4],
        "n_9_sq": [8],
        "n_10_sq": [9],
        "n_11_sq": [10],
    }

    # E9 stack roots across frames f = -2..2
    e9_results = {}
    for op_name, nodes in ops.items():
        if op_name in ("n_10_sq", "n_11_sq"):
            continue
        frame_counts = {}
        for f in range(-2, 3):
            bd = count_signs_240_by_sm(C9, nodes, lambda a, ff=f: stack.of_pair(a, ff), SM)
            frame_counts[str(f)] = bd
        # Verify frame independence for P_F and n_9^2
        s0 = [sign_of_torus(C9, nodes, stack.of_pair(a, 0)) for a in e8.ROOTS]
        for f in range(-2, 3):
            sf = [sign_of_torus(C9, nodes, stack.of_pair(a, f)) for a in e8.ROOTS]
            assert sf == s0
        e9_results[op_name] = {
            "independent_of_frame": True,
            "frame_0_breakdown": frame_counts["0"],
        }

    # E10 places h=0, h=1, h=2, and L=2, f=0
    e10_results = {}
    # Also compute Q/2Q cosets for h=2 (2160 vectors -> 135 cosets of size 16)
    # Two vectors x, y in E8 root lattice are in the same Q/2Q coset iff (x - y) has all even node coords!
    cosets_h2 = defaultdict(list)
    for x in h2_x:
        c = tuple(v % 2 for v in x)
        cosets_h2[c].append(x)
    assert len(cosets_h2) == 135 and all(len(v) == 16 for v in cosets_h2.values())

    # Matter-sign half-point from CRY-278: half of (0,1,0,0,1,0,0,0) = alpha_2 + alpha_5
    half_pt_vec = (0, 1, 0, 0, 1, 0, 0, 0)
    assert half_pt_vec == e8.add(e8.node(1), e8.node(4))

    for op_name, nodes in ops.items():
        if op_name == "n_11_sq":
            continue
        h0_s = sign_of_torus(C10, nodes, xlf_to_vec10((0,) * 8, 1, -1))
        h1_bd = count_signs_240_by_sm(C10, nodes, lambda a: xlf_to_vec10(a, 1, 0), SM)
        h2_counts = Counter(sign_of_torus(C10, nodes, xlf_to_vec10(x, 1, 1)) for x in h2_x)
        h2_coset_uniform = True
        h2_coset_counts = Counter()
        for c, xs in cosets_h2.items():
            signs = {sign_of_torus(C10, nodes, xlf_to_vec10(x, 1, 1)) for x in xs}
            if len(signs) != 1:
                h2_coset_uniform = False
            else:
                h2_coset_counts[next(iter(signs))] += 1
        L2_bd = count_signs_240_by_sm(C10, nodes, lambda a: xlf_to_vec10(a, 2, 0), SM)
        e10_results[op_name] = {
            "h0_p0": h0_s,
            "h1_240": h1_bd,
            "h2_2160": {"+1": h2_counts[1], "-1": h2_counts[-1]},
            "h2_uniform_on_135_Q_mod_2Q_cosets": h2_coset_uniform,
            "h2_coset_counts_of_16": {"+1": h2_coset_counts[1], "-1": h2_coset_counts[-1]},
            "L2_f0_240": L2_bd,
        }

    # E11 k=1 light-line (x, 1, 1, 1) and k=2 bodies (x, 2, 2, 2)
    e11_results = {}
    for op_name, nodes in ops.items():
        k1_bd = count_signs_240_by_sm(C11, nodes, lambda a: xlf_k_to_vec11(a, 1, 1, 1), SM)
        k2_bd = count_signs_240_by_sm(C11, nodes, lambda a: xlf_k_to_vec11(a, 2, 2, 2), SM)
        e11_results[op_name] = {
            "k1_lightline_240": k1_bd,
            "k2_bodies_240": k2_bd,
        }

    return {
        "alpha_2_plus_5_pairings": pairings_a25,
        "P_F_commutes_with_n_j_in_E11": commutes_with_PF_e11,
        "n6_conjugation_is_PF_times_n6_sq": True,
        "E9_stack": e9_results,
        "E10_web": e10_results,
        "E11": e11_results,
    }


# ---------------------------------------------------------------------------
# Part 3: Lifted affine E9 day (tilde_W9)^30 on stack roots (a, 0, 0)
# ---------------------------------------------------------------------------
def loop_n(i, a, f, sgn=1):
    """Exact loop-algebra Tits action on X_a tensor t^f in e8 tensor C[t, t^-1]."""
    if i < 8:
        ai = e8.node(i)
        p = e8.pair(a, ai)
        sa = e8.mirror_node(i, a)
        b = B_N(C8, ai, a)
        exp = (p * (p + 1)) // 2 + p * b
        return sa, f, (sgn if exp % 2 == 0 else -sgn)
    else:
        p = e8.pair(a, e8.neg(e8.THETA))
        if p == 0:
            return a, f, sgn
        elif p == 2:
            return e8.THETA, f - 2, -sgn
        elif p == -2:
            return e8.neg(e8.THETA), f + 2, -sgn
        elif p == -1:
            ep = eps_N(C8, e8.neg(e8.THETA), a)
            return e8.add(a, e8.neg(e8.THETA)), f + 1, sgn * ep
        elif p == 1:
            ep = eps_N(C8, e8.THETA, a)
            return e8.add(a, e8.THETA), f - 1, -sgn * ep
        else:
            raise AssertionError(p)


def find_translation_vector(day_word):
    """Find T in E8 such that W9^30(a, 0, 0) = (a, 0, pair8(a, T))."""
    f_vals = []
    for j in range(8):
        aj = e8.node(j)
        r, _ = apply_word(C9, day_word, stack.of_pair(aj, 0), 1)
        assert stack.w_of(r) == aj
        f_vals.append(stack.frame_of(r))
    # Solve C8 * T = f_vals (det C8 = 1)
    # Using rational/int inverse of C8: since f_vals is integer and det(C8)=1, T is integer!
    from fractions import Fraction as F
    M = [[F(C8[i][j]) for j in range(8)] + [F(f_vals[i])] for i in range(8)]
    for c in range(8):
        p = next(r for r in range(c, 8) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(8):
            if r != c and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [M[r][k] - fac * M[c][k] for k in range(9)]
    T = tuple(int(M[i][8]) for i in range(8))
    for a in e8.ROOTS:
        r, _ = apply_word(C9, day_word, stack.of_pair(a, 0), 1)
        assert stack.w_of(r) == a and stack.frame_of(r) == e8.pair(a, T)
    return T


def run_part3(SM):
    F9 = [(i, 1) for i in [2, 1, 4, 6, 8]]  # nodes 3, 2, 5, 7, 9
    G9 = [(i, 1) for i in [0, 3, 5, 7]]     # nodes 1, 4, 6, 8

    # Note: apply_word applies left-to-right, so tilde_G9 * tilde_F9 applies F9 first, then G9.
    orders = {
        "G9_times_F9": (F9 + G9) * 30,
        "F9_times_G9": (G9 + F9) * 30,
    }

    rows_by_idx = {r["i"]: r for r in SM["rows"]}
    out = {}

    for ord_name, day_word in orders.items():
        T = find_translation_vector(day_word)
        univ_signs = Counter()
        loop_signs = Counter()
        by_f_day = defaultdict(Counter)
        by_kind = defaultdict(Counter)
        by_group = defaultdict(Counter)
        by_block = defaultdict(Counter)
        by_ck = defaultdict(Counter)
        by_copy = defaultdict(Counter)
        by_q3 = defaultdict(Counter)
        formula_matches = 0

        for ri, a in enumerate(e8.ROOTS):
            r_u, s_u = apply_word(C9, day_word, stack.of_pair(a, 0), 1)
            assert stack.w_of(r_u) == a
            f_day = stack.frame_of(r_u)
            assert f_day == e8.pair(a, T)

            ca, cf, s_l = a, 0, 1
            for idx, _ in day_word:
                ca, cf, s_l = loop_n(idx, ca, cf, s_l)
            assert ca == a and cf == f_day

            # Check closed-form basis change factor (-1)^(f_day * B_9(delta, a))
            b_da = B_N(C9, stack.DELTA, a + (0,))
            pred_s = 1 if (f_day * b_da) % 2 == 0 else -1
            if pred_s == s_u:
                formula_matches += 1

            univ_signs[s_u] += 1
            loop_signs[s_l] += 1

            row = rows_by_idx[ri]
            by_f_day[f_day][s_u] += 1
            by_kind[row["kind"]][s_u] += 1
            by_group[row["g"]][s_u] += 1
            by_block[row["blk"]][s_u] += 1
            ck = row["ck"] if row["ck"] is not None else "non_copy"
            by_ck[ck][s_u] += 1
            if row["cp"] is not None:
                by_copy[str(tuple(row["cp"]))][s_u] += 1
            by_q3[charges.q3(a)][s_u] += 1

        fmt = lambda d: {str(k): {"+1": c[1], "-1": c[-1]} for k, c in sorted(d.items())}
        out[ord_name] = {
            "translation_T_node_coords": list(T),
            "T_norm_sq": e8.pair(T, T),
            "loop_algebra_basis_signs": {"+1": loop_signs[1], "-1": loop_signs[-1]},
            "C9_chevalley_basis_signs": {"+1": univ_signs[1], "-1": univ_signs[-1]},
            "matches_closed_form_f_day_times_B9_delta_a": formula_matches == 240,
            "C9_by_f_day": fmt(by_f_day),
            "C9_by_matter_kind": fmt(by_kind),
            "C9_by_group": fmt(by_group),
            "C9_by_block": fmt(by_block),
            "C9_by_copy_kind": fmt(by_ck),
            "C9_by_copy": fmt(by_copy),
            "C9_by_q3": fmt(by_q3),
        }

    return out


# ---------------------------------------------------------------------------
# Part 4: Lifted shift commutators [tilde_T_u, tilde_T_w] and [tilde_T_u, tilde_S_w]^3
# ---------------------------------------------------------------------------
def build_e8_root_words():
    """For every E8 root u, build a shortest evaluation-order word w_u in n_0..n_7
    such that w_u(THETA) = u, plus word w_theta taking node(7) -> THETA.
    """
    # First find w_theta taking alpha_7 (index 7) -> THETA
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

    # Now BFS from THETA to every E8 root u
    p2 = {e8.THETA: None}
    q2 = deque([e8.THETA])
    while q2:
        cur = q2.popleft()
        for j in range(8):
            nxt = e8.mirror_node(j, cur)
            if nxt not in p2:
                p2[nxt] = (cur, j)
                q2.append(nxt)
    assert len(p2) == 240

    words = {}
    for u in e8.ROOTS:
        w = []
        cur = u
        while p2[cur] is not None:
            prev, j = p2[cur]
            w.append((j, 1))
            cur = prev
        w.reverse()
        words[u] = w
    return w_theta, words


def build_shift_words():
    w_theta, root_words = build_e8_root_words()
    # n_THETA = w_theta * n_7 * w_theta^{-1} (in evaluation order: w_theta^{-1} first, then n_7, then w_theta)
    n_THETA = invert_word(w_theta) + [(7, 1)] + w_theta
    # T_THETA = s_THETA * s_9 -> evaluation order: n_9 (index 8) first, then n_THETA
    tilde_T_THETA = [(8, 1)] + n_THETA

    def tilde_T(u):
        wu = root_words[u]
        # w_u * tilde_T_THETA * w_u^{-1} -> evaluation order: w_u^{-1}, tilde_T_THETA, w_u
        return invert_word(wu) + tilde_T_THETA + wu

    def tilde_S(w):
        # n_10 * tilde_T_w * n_10^{-1} -> evaluation order: n_10^{-1} (idx 9), tilde_T_w, n_10
        return [(9, -1)] + tilde_T(w) + [(9, 1)]

    return tilde_T, tilde_S


def verify_shift_lattice_action(tilde_T, tilde_S):
    """Verify tilde_T(u) and tilde_S(w) reproduce T_u and S_w on (x, L, f)."""
    samples = [
        xlf_to_vec10((0,) * 8, 1, -1),
        xlf_to_vec10(e8.node(0), 1, 0),
        xlf_to_vec10(e8.THETA, 0, 2),
        xlf_to_vec10(e8.node(3), 2, 0),
    ]
    test_roots = [e8.node(0), e8.node(3), e8.node(7), e8.THETA, e8.neg(e8.THETA)]
    for u in test_roots:
        tu_word = tilde_T(u)
        sw_word = tilde_S(u)
        for v in samples:
            x, L, f = vec10_to_xlf(v)
            # T_u
            vt, _ = apply_word(C10, tu_word, v, 1)
            exp_t = xlf_to_vec10(e8.add(x, e8.scale(L, u)), L, f + e8.pair(x, u) + L)
            assert vt == exp_t, (u, v, vec10_to_xlf(vt), vec10_to_xlf(exp_t))
            # S_u
            vs, _ = apply_word(C10, sw_word, v, 1)
            # S_u(x, L, f) = s_10(T_u(x, f, L)) = (x + f*u, L + (x, u) + f, f)
            exp_s = xlf_to_vec10(e8.add(x, e8.scale(f, u)), L + e8.pair(x, u) + f, f)
            assert vs == exp_s


def commutator_word(A, B):
    """[A, B] = A * B * A^{-1} * B^{-1} in evaluation order: B^{-1}, A^{-1}, B, A."""
    return invert_word(B) + invert_word(A) + B + A


def eval_comm_on_sets(C, word, root_sets):
    res = {}
    for name, roots in root_sets.items():
        cnt = Counter()
        for r in roots:
            r_out, s_out = apply_word(C, word, r, 1)
            assert r_out == r, f"Lattice mismatch in {name}: {r} -> {r_out}"
            cnt[s_out] += 1
        res[name] = {"+1": cnt[1], "-1": cnt[-1]}
    return res


def run_part4(h2_x):
    tilde_T, tilde_S = build_shift_words()
    verify_shift_lattice_action(tilde_T, tilde_S)

    # Build representative pairs (u, w) for every pairing p in {-2, -1, 0, 1, 2}
    # Test two independent pairs per pairing to verify pairing-dependence vs root-dependence
    pairs_by_p = defaultdict(list)
    anchor_u = [e8.THETA, e8.node(0), e8.node(3), e8.node(7)]
    for u in anchor_u:
        for w in e8.ROOTS:
            p = e8.pair(u, w)
            if len(pairs_by_p[p]) < 3 and (u, w) not in pairs_by_p[p]:
                # Ensure variety of u
                if not any(existing_u == u for existing_u, _ in pairs_by_p[p]):
                    pairs_by_p[p].append((u, w))
    for p in (-2, -1, 0, 1, 2):
        assert len(pairs_by_p[p]) >= 2

    e9_sets = {
        "L0_stack_f0_240": [stack.of_pair(a, 0) for a in e8.ROOTS],
        "L0_stack_f1_240": [stack.of_pair(a, 1) for a in e8.ROOTS],
    }
    e10_sets = {
        "L0_stack_f0_240": [xlf_to_vec10(a, 0, 0) for a in e8.ROOTS],
        "L1_h0_1": [xlf_to_vec10((0,) * 8, 1, -1)],
        "L1_h1_240": [xlf_to_vec10(a, 1, 0) for a in e8.ROOTS],
        "L1_h2_sample_240": [xlf_to_vec10(x, 1, 1) for x in h2_x[:240]],
        "L2_f0_240": [xlf_to_vec10(a, 2, 0) for a in e8.ROOTS],
    }
    e11_sets = {
        "L1_k1_lightline_240": [xlf_k_to_vec11(a, 1, 1, 1) for a in e8.ROOTS],
        "L2_k2_bodies_240": [xlf_k_to_vec11(a, 2, 2, 2) for a in e8.ROOTS],
    }

    tt_results = {}
    for p in (-2, -1, 0, 1, 2):
        p_entries = []
        for u, w in pairs_by_p[p]:
            comm = commutator_word(tilde_T(u), tilde_T(w))
            r_e9 = eval_comm_on_sets(C9, comm, e9_sets)
            r_e10 = eval_comm_on_sets(C10, comm, e10_sets)
            r_e11 = eval_comm_on_sets(C11, comm, e11_sets)
            p_entries.append({
                "u": list(u),
                "w": list(w),
                "E9": r_e9,
                "E10": r_e10,
                "E11": r_e11,
            })
        tt_results[str(p)] = p_entries

    # Also test whether tilde_T_u depends on word choice w_u, and test [tilde_T_u, tilde_S_w]^3 for p=0
    ts_cube_results = []
    for u, w in pairs_by_p[0]:
        comm_ts = commutator_word(tilde_T(u), tilde_S(w))
        comm_ts_3 = comm_ts * 3
        r_e10 = eval_comm_on_sets(C10, comm_ts_3, e10_sets)
        r_e11 = eval_comm_on_sets(C11, comm_ts_3, e11_sets)
        ts_cube_results.append({
            "u": list(u),
            "w": list(w),
            "E10": r_e10,
            "E11": r_e11,
        })

    # Also test [tilde_T_u, tilde_T_w] for all 240 w against fixed u = node(0) on h=0, h=1 (sample), L=0, L=2
    u0 = e8.node(0)
    tu0 = tilde_T(u0)
    h0_vec = xlf_to_vec10((0,) * 8, 1, -1)
    a0_L0 = xlf_to_vec10(e8.node(0), 0, 0)
    a1_L0 = xlf_to_vec10(e8.node(3), 0, 0)
    a0_L1 = xlf_to_vec10(e8.node(0), 1, 0)
    a0_L2 = xlf_to_vec10(e8.node(0), 2, 0)
    sweep_240 = Counter()
    for w in e8.ROOTS:
        p = e8.pair(u0, w)
        comm = commutator_word(tu0, tilde_T(w))
        _, s_L0_0 = apply_word(C10, comm, a0_L0, 1)
        _, s_L0_1 = apply_word(C10, comm, a1_L0, 1)
        _, s_h0 = apply_word(C10, comm, h0_vec, 1)
        _, s_h1 = apply_word(C10, comm, a0_L1, 1)
        _, s_L2 = apply_word(C10, comm, a0_L2, 1)
        sweep_240[(p, s_L0_0, s_L0_1, s_h0, s_h1, s_L2)] += 1

    return {
        "verified_T_and_S_lattice_actions": True,
        "commutator_T_u_T_w_by_pairing": tt_results,
        "commutator_T_u_S_w_cubed_at_p0": ts_cube_results,
        "sweep_u_node1_against_all_240_w": {
            f"p={k[0]},sL0=({k[1]},{k[2]}),sh0={k[3]},sh1={k[4]},sL2={k[5]}": v
            for k, v in sorted(sweep_240.items())
        },
    }


def main():
    os.makedirs("<local-path>", exist_ok=True)
    h2_x = build_h2_x_vectors()
    SM = standard_model.build()

    p1 = run_part1(h2_x)
    p2 = run_part2(h2_x, SM)
    p3 = run_part3(SM)
    p4 = run_part4(h2_x)

    out = {
        "run": 1502,
        "part1_tits_lift_verification": p1,
        "part2_fermion_sign_and_mirrors_sq": p2,
        "part3_lifted_affine_day_E9": p3,
        "part4_lifted_shift_commutators": p4,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("Wrote", out_path)

    print("\n--- PART 1: TITS LIFT VERIFICATION ---")
    for k in ("E9", "E10", "E11"):
        print(k, p1[k])

    print("\n--- PART 2: P_F = n_2^2 * n_5^2 & n_9^2, n_10^2, n_11^2 ---")
    print("pairings(a2+a5, a_j):", p2["alpha_2_plus_5_pairings"])
    print("P_F commutes:", p2["P_F_commutes_with_n_j_in_E11"])
    print("E9 P_F:", p2["E9_stack"]["P_F"]["frame_0_breakdown"]["total"], p2["E9_stack"]["P_F"]["frame_0_breakdown"]["by_matter_kind"])
    print("E9 n_9^2:", p2["E9_stack"]["n_9_sq"]["frame_0_breakdown"]["total"], p2["E9_stack"]["n_9_sq"]["frame_0_breakdown"]["by_matter_kind"])
    for op in ("P_F", "n_9_sq", "n_10_sq"):
        d = p2["E10_web"][op]
        print(f"E10 {op}: h0={d['h0_p0']}, h1={d['h1_240']['total']}, h2={d['h2_2160']}, h2_cosets={d['h2_coset_counts_of_16']} (unif={d['h2_uniform_on_135_Q_mod_2Q_cosets']}), L2={d['L2_f0_240']['total']}")
    for op in ("P_F", "n_9_sq", "n_10_sq", "n_11_sq"):
        d = p2["E11"][op]
        print(f"E11 {op}: k1={d['k1_lightline_240']['total']}, k2={d['k2_bodies_240']['total']}")

    print("\n--- PART 3: LIFTED E9 DAY (tilde_W9)^30 ---")
    for nm, d in p3.items():
        print(nm, "T=", d["translation_T_node_coords"], "T^2=", d["T_norm_sq"])
        print("  loop:", d["loop_algebra_basis_signs"], "C9:", d["C9_chevalley_basis_signs"])
        print("  by_f_day:", d["C9_by_f_day"])
        print("  by_matter_kind:", d["C9_by_matter_kind"])
        print("  by_copy_kind:", d["C9_by_copy_kind"])
        print("  by_group:", d["C9_by_group"])
        print("  by_q3:", d["C9_by_q3"])

    print("\n--- PART 4: LIFTED SHIFT COMMUTATORS ---")
    for p, entries in p4["commutator_T_u_T_w_by_pairing"].items():
        print(f"p={p}:")
        for e in entries:
            print(f"  u={e['u']} w={e['w']}")
            print(f"    E9: {e['E9']}")
            print(f"    E10: {e['E10']}")
            print(f"    E11: {e['E11']}")
    print("[T_u, S_w]^3 at p=0:")
    for e in p4["commutator_T_u_S_w_cubed_at_p0"]:
        print(f"  u={e['u']} w={e['w']} E10={e['E10']} E11={e['E11']}")
    print("Sweep u=node1 vs all 240 w:", p4["sweep_u_node1_against_all_240_w"])


if __name__ == "__main__":
    main()
