"""Run 1506: Level-1 lifted shift algebra, P_F superalgebra, tilde_S_w, E9 day on L=1, and E13 tilde_T13.

Pure Python 3.9 stdlib only (integers and Fractions). Clean crystal only.
"""
import json
import os
import sys
import time
from collections import Counter, defaultdict, deque

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model, wires


# ---------------------------------------------------------------------------
# Cartan matrices C8, C9, C10, C13 and universal Tits lift
# ---------------------------------------------------------------------------
def build_c_ext(n):
    C = [[0] * n for _ in range(n)]
    for i in range(10):
        for j in range(10):
            C[i][j] = stack.C10[i][j]
    for i in range(10, n):
        C[i][i] = 2
        C[i - 1][i] = C[i][i - 1] = -1
    return C


C8 = e8.CARTAN
C9 = stack.C9
C10 = stack.C10
C13 = build_c_ext(13)

OMEGA_10 = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)


def pair_N(C, a, b):
    N = len(C)
    return sum(a[i] * C[i][j] * b[j] for i in range(N) for j in range(N))


def B_N(C, a, b):
    N = len(C)
    return sum(a[i] * C[i][j] * b[j] for i in range(N) for j in range(i + 1, N))


_SPARSE_CACHE = {}


def _get_sparse(C):
    key = id(C)
    if key not in _SPARSE_CACHE:
        N = len(C)
        nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
        nbrs_gt = [tuple(j for j in range(i + 1, N) if C[i][j] == -1) for i in range(N)]
        _SPARSE_CACHE[key] = (nbrs, nbrs_gt)
    return _SPARSE_CACHE[key]


def apply_n(C, i, r, sgn=1):
    N = len(C)
    p = sum(C[i][k] * r[k] for k in range(N))
    sr = tuple(r[k] - (p if k == i else 0) for k in range(N))
    b = sum(C[i][j] * r[j] for j in range(i + 1, N))
    exp = ((p * (p + 1)) >> 1) + p * b
    return sr, (sgn if (exp & 1) == 0 else -sgn)


def apply_n_inv(C, i, r, sgn=1):
    N = len(C)
    p = sum(C[i][k] * r[k] for k in range(N))
    sr = tuple(r[k] - (p if k == i else 0) for k in range(N))
    b = sum(C[i][j] * r[j] for j in range(i + 1, N))
    exp = ((p * (p - 1)) >> 1) + p * b
    return sr, (sgn if (exp & 1) == 0 else -sgn)


def apply_word(C, word, r, sgn=1):
    """Apply [(idx, +1/-1), ...] left-to-right (evaluation order)."""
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
    """[A, B] = A * B * A^{-1} * B^{-1} in evaluation order: B^{-1}, A^{-1}, B, A."""
    return invert_word(B) + invert_word(A) + B + A


def sign_of_torus(C, nodes_0based, r):
    s = 1
    for i in nodes_0based:
        p = sum(C[i][k] * r[k] for k in range(len(C)))
        if p & 1:
            s = -s
    return s


# ---------------------------------------------------------------------------
# Coordinate conversions
# ---------------------------------------------------------------------------
def xlf_to_vec10(x, L, f):
    v8 = f + L
    return tuple(x[i] + v8 * e8.THETA[i] for i in range(8)) + (v8, L)


def vec10_to_xlf(v):
    L = v[9]
    f = v[8] - v[9]
    x = tuple(v[i] - v[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)


def xlf_k13_to_vec13(x, L, f, k1, k2, k3):
    y10 = xlf_to_vec10(x, L, f)
    return tuple(y10[i] + k1 * OMEGA_10[i] for i in range(10)) + (k1, k2, k3)


def vec13_to_xlf_k13(v):
    k1, k2, k3 = v[10], v[11], v[12]
    y10 = tuple(v[i] - k1 * OMEGA_10[i] for i in range(10))
    x, L, f = vec10_to_xlf(y10)
    return (x, L, f, k1, k2, k3)


def build_h2_x_vectors():
    h2 = set()
    R = e8.ROOTS
    for a in R:
        for b in R:
            if e8.pair(a, b) == 0:
                h2.add(e8.add(a, b))
    assert len(h2) == 2160
    return sorted(h2)


# ---------------------------------------------------------------------------
# Shift words tilde_T(u) and tilde_S(w)
# ---------------------------------------------------------------------------
def build_e8_root_words():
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
    n_THETA = invert_word(w_theta) + [(7, 1)] + w_theta
    tilde_T_THETA = [(8, 1)] + n_THETA

    def tilde_T(u):
        wu = root_words[u]
        return invert_word(wu) + tilde_T_THETA + wu

    def tilde_S(w):
        return [(9, -1)] + tilde_T(w) + [(9, 1)]

    return tilde_T, tilde_S, w_theta, root_words, tilde_T_THETA


# ---------------------------------------------------------------------------
# Part 1: Superalgebra check [P_F, tilde_T_u], [n_2^2*n_3^2, tilde_T_u], [n_2^2, tilde_T_u]
# ---------------------------------------------------------------------------
def run_part1(tilde_T, SM):
    PF_word = [(1, 1), (1, 1), (4, 1), (4, 1)]
    UP1_word = [(1, 1), (1, 1), (2, 1), (2, 1)]
    N2SQ_word = [(1, 1), (1, 1)]

    # Verify alpha_2 + alpha_3 == wires.UP[1]
    a23 = e8.add(e8.node(1), e8.node(2))
    assert a23 == wires.UP[1]
    a25 = e8.add(e8.node(1), e8.node(4))
    a2 = e8.node(1)

    # Check P_F^2 = I on sample roots
    p0 = xlf_to_vec10((0,) * 8, 1, -1)
    sample_L0 = [xlf_to_vec10(e8.node(i), 0, 0) for i in range(8)] + [
        xlf_to_vec10(e8.THETA, 0, 0),
        xlf_to_vec10(e8.ROOTS[70], 0, 0),
    ]
    sample_L1 = [p0] + [xlf_to_vec10(e8.node(i), 1, 0) for i in range(8)] + [
        xlf_to_vec10(e8.THETA, 1, 0),
        xlf_to_vec10(e8.ROOTS[70], 1, 0),
    ]
    sample_L2 = [xlf_to_vec10(e8.node(i), 2, 0) for i in range(8)] + [
        xlf_to_vec10(e8.THETA, 2, 0),
        xlf_to_vec10(e8.ROOTS[70], 2, 0),
    ]

    for r in sample_L0 + sample_L1 + sample_L2:
        r2, s2 = apply_word(C10, PF_word * 2, r, 1)
        assert r2 == r and s2 == 1

    rows_by_idx = {r["i"]: r for r in SM["rows"]}

    ops = [
        ("P_F", PF_word, a25),
        ("n2_sq_n3_sq_UP1", UP1_word, a23),
        ("n2_sq", N2SQ_word, a2),
    ]

    out = {}
    for op_name, op_word, vec8 in ops:
        L0_matches = 0
        L1_p0_matches = 0
        L1_h1_matches = 0
        L2_matches = 0

        L1_comm_counts = Counter()
        by_kind = defaultdict(Counter)
        by_group = defaultdict(Counter)
        by_wire_type = defaultdict(Counter)
        by_weak2_parity = defaultdict(Counter)

        for ri, u in enumerate(e8.ROOTS):
            tu = tilde_T(u)
            comm = commutator_word(op_word, tu)
            p_u = e8.pair(u, vec8)
            exp_L1 = 1 if (p_u % 2 == 0) else -1

            # Check L=0 sample
            ok0 = True
            for r in sample_L0:
                ro, so = apply_word(C10, comm, r, 1)
                if ro != r or so != 1:
                    ok0 = False
                    break
            if ok0:
                L0_matches += 1

            # Check L=1 p(0)
            ro, s_p0 = apply_word(C10, comm, p0, 1)
            assert ro == p0
            if s_p0 == exp_L1:
                L1_p0_matches += 1

            # Check L=1 h=1 sample
            ok1 = True
            for r in sample_L1:
                ro, so = apply_word(C10, comm, r, 1)
                if ro != r or so != exp_L1:
                    ok1 = False
                    break
            if ok1:
                L1_h1_matches += 1

            # Check L=2 sample
            ok2 = True
            for r in sample_L2:
                ro, so = apply_word(C10, comm, r, 1)
                if ro != r or so != 1:
                    ok2 = False
                    break
            if ok2:
                L2_matches += 1

            # Record SM / wire classification on L=1
            L1_comm_counts[s_p0] += 1
            row = rows_by_idx[ri]
            by_kind[row["kind"]][s_p0] += 1
            by_group[row["g"]][s_p0] += 1
            ws = wires.to_wires(u)
            wtype = "two_wire" if all(x.denominator == 1 for x in ws) else "eight_wire"
            by_wire_type[wtype][s_p0] += 1
            w2p = "weak2_even" if (row["w2"] % 2 == 0) else "weak2_odd"
            by_weak2_parity[w2p][s_p0] += 1

        # Also test 12 diverse u across ALL 240 L=0, ALL 240 h=1, ALL 240 L=2
        sel_u_idx = [0, 1, 2, 3, 4, 5, 6, 7, 70, 100, 150, 239]
        full_240_ok = True
        for ri in sel_u_idx:
            u = e8.ROOTS[ri]
            comm = commutator_word(op_word, tilde_T(u))
            exp_L1 = 1 if (e8.pair(u, vec8) % 2 == 0) else -1
            for a in e8.ROOTS:
                for L_val, exp_s in ((0, 1), (1, exp_L1), (2, 1)):
                    ro, so = apply_word(C10, comm, xlf_to_vec10(a, L_val, 0), 1)
                    if ro != xlf_to_vec10(a, L_val, 0) or so != exp_s:
                        full_240_ok = False
                        break

        fmt = lambda d: {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(d.items())}
        out[op_name] = {
            "pairing_vector_node_coords": list(vec8),
            "L0_sample_all_240_u_match_plus1": L0_matches,
            "L1_p0_all_240_u_match_formula": L1_p0_matches,
            "L1_h1_sample_all_240_u_match_formula": L1_h1_matches,
            "L2_sample_all_240_u_match_plus1": L2_matches,
            "selected_12_u_full_240_L0_L1_L2_match": full_240_ok,
            "L1_split_240_shifts": {"+1_commuting": L1_comm_counts[1], "-1_anticommuting": L1_comm_counts[-1]},
            "L1_by_matter_kind": fmt(by_kind),
            "L1_by_group": fmt(by_group),
            "L1_by_wire_type": fmt(by_wire_type),
            "L1_by_weak2_parity": fmt(by_weak2_parity),
        }

    return out


# ---------------------------------------------------------------------------
# Part 2: Structure of the level-1 lifted shift group (2^{1+8}_+)
# ---------------------------------------------------------------------------
def run_part2(tilde_T, w_theta, root_words, tilde_T_THETA, SM):
    p0 = xlf_to_vec10((0,) * 8, 1, -1)
    test_L0 = [xlf_to_vec10(a, 0, 0) for a in e8.ROOTS[:24]]
    test_L1 = [p0] + [xlf_to_vec10(a, 1, 0) for a in e8.ROOTS[:24]]
    test_L2 = [xlf_to_vec10(a, 2, 0) for a in e8.ROOTS[:24]]

    # 2a. Check whether tilde_T(u) depends on choice of w_u (test stabilizer elements of THETA: n_0..n_6)
    stab_signs = {}
    for j in range(7):  # nodes 1..7 stabilize THETA
        assert e8.mirror_node(j, e8.THETA) == e8.THETA
        # Compare [(j, -1)] + tilde_T_THETA + [(j, 1)] vs tilde_T_THETA
        alt_T = [(j, -1)] + tilde_T_THETA + [(j, 1)]
        ratio = alt_T + invert_word(tilde_T_THETA)
        s_L0 = {apply_word(C10, ratio, r, 1)[1] for r in test_L0}
        s_L1 = {apply_word(C10, ratio, r, 1)[1] for r in test_L1}
        s_L2 = {apply_word(C10, ratio, r, 1)[1] for r in test_L2}
        stab_signs[f"n_{j+1}"] = {
            "L0": sorted(s_L0),
            "L1": sorted(s_L1),
            "L2": sorted(s_L2),
        }

    # 2b. Check tilde_T_u * tilde_T_{-u} on L=0, 1, 2 across ALL 240 u
    tu_tnegu_summary = {"L0": Counter(), "L1_p0": Counter(), "L1_sample": Counter(), "L2": Counter()}
    tu_tnegu_constant_on_L1 = True
    tu_tnegu_val_L1 = {}
    for u in e8.ROOTS:
        neg_u = e8.neg(u)
        prod = tilde_T(neg_u) + tilde_T(u)  # eval order: tilde_T(u) after tilde_T(-u), or vice versa
        s0 = {apply_word(C10, prod, r, 1)[1] for r in test_L0}
        s1_p0 = apply_word(C10, prod, p0, 1)[1]
        s1 = {apply_word(C10, prod, r, 1)[1] for r in test_L1}
        s2 = {apply_word(C10, prod, r, 1)[1] for r in test_L2}
        tu_tnegu_summary["L0"][tuple(sorted(s0))] += 1
        tu_tnegu_summary["L1_p0"][s1_p0] += 1
        tu_tnegu_summary["L1_sample"][tuple(sorted(s1))] += 1
        tu_tnegu_summary["L2"][tuple(sorted(s2))] += 1
        if len(s1) != 1:
            tu_tnegu_constant_on_L1 = False
        tu_tnegu_val_L1[u] = s1_p0

    # Also verify tilde_T_u * tilde_T_{-u} on ALL 240 h=1 roots for 8 simple roots + THETA
    all240_tu_tnegu_const = True
    for u in [e8.node(i) for i in range(8)] + [e8.THETA]:
        prod = tilde_T(e8.neg(u)) + tilde_T(u)
        s_set = {apply_word(C10, prod, xlf_to_vec10(a, 1, 0), 1)[1] for a in e8.ROOTS}
        if len(s_set) != 1:
            all240_tu_tnegu_const = False

    # Classify which 112 vs 128 roots u give +1 vs -1 for tilde_T_u * tilde_T_{-u} on L=1
    rows_by_idx = {r["i"]: r for r in SM["rows"]}
    tu_tnegu_by_height_mod2 = Counter()
    tu_tnegu_by_PF = Counter()
    tu_tnegu_by_kind = defaultdict(Counter)
    tu_tnegu_by_wire = defaultdict(Counter)
    for ri, u in enumerate(e8.ROOTS):
        s_u = tu_tnegu_val_L1[u]
        tu_tnegu_by_height_mod2[(abs(e8.height(u)) % 2, s_u)] += 1
        pf_u = 1 if e8.pair(u, e8.add(e8.node(1), e8.node(4))) % 2 == 0 else -1
        tu_tnegu_by_PF[(pf_u, s_u)] += 1
        tu_tnegu_by_kind[rows_by_idx[ri]["kind"]][s_u] += 1
        ws = wires.to_wires(u)
        wtype = "two_wire" if all(x.denominator == 1 for x in ws) else "eight_wire"
        tu_tnegu_by_wire[wtype][s_u] += 1

    # 2c. Check (tilde_T_u)^2 commutes with tilde_T_w and P_F on L=0, 1, 2
    PF_word = [(1, 1), (1, 1), (4, 1), (4, 1)]
    t2_comm_PF = True
    t2_comm_Tw = True
    u_test_list = [e8.node(0), e8.node(1), e8.node(5), e8.THETA]
    for u in u_test_list:
        tu2 = tilde_T(u) * 2
        c_pf = commutator_word(PF_word, tu2)
        for r in test_L0 + test_L1 + test_L2:
            ro, so = apply_word(C10, c_pf, r, 1)
            assert ro == r
            if so != 1:
                t2_comm_PF = False
        for w in [e8.node(0), e8.node(2), e8.node(4), e8.THETA]:
            c_tw = commutator_word(tu2, tilde_T(w))
            for r in test_L0 + test_L1 + test_L2:
                ro, so = apply_word(C10, c_tw, r, 1)
                assert ro == r
                if so != 1:
                    t2_comm_Tw = False

    # 2d. Check tilde_T_u * tilde_T_w * (tilde_T_{u+w})^{-1} when u+w is a root
    # Note: apply_word runs left-to-right, so A * B * C^{-1} in operator order is invert_word(C) + B + A
    tri_summary = {"L0": Counter(), "L1_p0": Counter(), "L1_sample": Counter(), "L2": Counter()}
    tri_anchors = [e8.node(i) for i in range(8)] + [e8.THETA]
    tri_all_const_L1 = True
    for u in tri_anchors:
        for w in e8.ROOTS:
            if e8.pair(u, w) == -1:
                uw = e8.add(u, w)
                assert e8.is_root(uw)
                # operator: tilde_T(u) * tilde_T(w) * tilde_T(uw)^{-1}
                word_tri = invert_word(tilde_T(uw)) + tilde_T(w) + tilde_T(u)
                s0 = {apply_word(C10, word_tri, r, 1)[1] for r in test_L0}
                s1_p0 = apply_word(C10, word_tri, p0, 1)[1]
                s1 = {apply_word(C10, word_tri, r, 1)[1] for r in test_L1}
                s2 = {apply_word(C10, word_tri, r, 1)[1] for r in test_L2}
                tri_summary["L0"][tuple(sorted(s0))] += 1
                tri_summary["L1_p0"][s1_p0] += 1
                tri_summary["L1_sample"][tuple(sorted(s1))] += 1
                tri_summary["L2"][tuple(sorted(s2))] += 1
                if len(s1) != 1:
                    tri_all_const_L1 = False

    # Also check (tilde_T_u)^2 * (tilde_T_w)^2 * (tilde_T_{u+w})^{-2} on L=1 (predict -I!)
    sq_tri_L1 = Counter()
    for w in e8.ROOTS:
        if e8.pair(e8.node(0), w) == -1:
            u = e8.node(0)
            uw = e8.add(u, w)
            word_sq_tri = invert_word(tilde_T(uw)) * 2 + tilde_T(w) * 2 + tilde_T(u) * 2
            s1_p0 = apply_word(C10, word_sq_tri, p0, 1)[1]
            sq_tri_L1[s1_p0] += 1

    # 2e. Verify 2^{1+8}_+ structure modulo K_basis = <(tilde_T_{alpha_i})^2 : i=1..8>
    # Compute sign of (tilde_T_{u})^2 relative to prod_{i} (tilde_T_{alpha_i})^{2 * u[i]} on L=1!
    simple_sq_words = [tilde_T(e8.node(i)) * 2 for i in range(8)]
    simple_sq_inv_words = [invert_word(tilde_T(e8.node(i))) * 2 for i in range(8)]

    def word_K_basis(vec):
        # Returns evaluation-order word for prod_i (tilde_T_{alpha_i})^{2 * vec[i]}
        w = []
        for i in range(8):
            c = vec[i]
            if c > 0:
                w.extend(simple_sq_words[i] * c)
            elif c < 0:
                w.extend(simple_sq_inv_words[i] * (-c))
        return w

    # For every root u, check (tilde_T_u)^2 * K_basis(u)^{-1} on L=1 (is it +-I?)
    root_sq_mod_K = Counter()
    root_sq_mod_K_map = {}
    for u in e8.ROOTS:
        w = invert_word(word_K_basis(u)) + tilde_T(u) * 2
        s1_set = {apply_word(C10, w, r, 1)[1] for r in test_L1[:5]}
        assert len(s1_set) == 1
        s_val = next(iter(s1_set))
        root_sq_mod_K[s_val] += 1
        root_sq_mod_K_map[u] = s_val

    # Now compute the exact quadratic form Q_G(c) on F_2^8 for g(c) = prod_{i=0}^7 bar{T}_{alpha_i}^{c_i}:
    # g(c)^2 = (-1)^(sum_{0 <= i < j < 8} c_i c_j pair8(alpha_i, alpha_j)) in G_1 / K_basis!
    # Verify on all 256 c in {0, 1}^8 by direct word evaluation on p0!
    g_sq_counts = Counter()
    g_sq_zero_cosets = []
    g_sq_minus_cosets = []
    for mask in range(256):
        c = tuple((mask >> i) & 1 for i in range(8))
        # Evaluation order for g(c): alpha_7..alpha_0 or alpha_0..alpha_7
        gc = []
        for i in range(8):
            if c[i]:
                gc.extend(tilde_T(e8.node(i)))
        # Compute g(c)^2 * K_basis(c)^{-1} on p0
        # Wait: g(c)^2 shifts by 2*c! So g(c)^2 * K_basis(c)^{-1} fixes p0!
        w_check = invert_word(word_K_basis(c)) + gc * 2
        ro, so = apply_word(C10, w_check, p0, 1)
        assert ro == p0
        # Compare with algebraic formula (-1)^(sum_{i<j} c_i c_j C8[i][j])
        alg_exp = sum(c[i] * c[j] * C8[i][j] for i in range(8) for j in range(i + 1, 8))
        assert so == (1 if (alg_exp % 2 == 0) else -1)
        g_sq_counts[so] += 1
        if so == 1:
            g_sq_zero_cosets.append(c)
        else:
            g_sq_minus_cosets.append(c)

    # Verify (136 cosets square to +1, 120 cosets square to -1) => 272 elements g^2=+I, 240 of order 4 => 2^{1+8}_+!
    assert g_sq_counts[1] == 136 and g_sq_counts[-1] == 120

    # Check which cosets in E8/2E8 are roots vs wire frames, and relation to E8 Weyl vector rho = C8^{-1} * (1..1)!
    from fractions import Fraction as F
    M_rho = [[F(C8[i][j]) for j in range(8)] + [F(1)] for i in range(8)]
    for col in range(8):
        piv_r = next(r for r in range(col, 8) if M_rho[r][col] != 0)
        M_rho[col], M_rho[piv_r] = M_rho[piv_r], M_rho[col]
        piv = M_rho[col][col]
        M_rho[col] = [x / piv for x in M_rho[col]]
        for r in range(8):
            if r != col and M_rho[r][col] != 0:
                fac = M_rho[r][col]
                M_rho[r] = [M_rho[r][k] - fac * M_rho[col][k] for k in range(9)]
    weyl_rho = tuple(int(M_rho[i][8]) for i in range(8))
    rho_mod2 = tuple(x % 2 for x in weyl_rho)
    rho_pair_all1 = all(e8.pair(weyl_rho, e8.node(i)) == 1 for i in range(8))
    rho_half_norm_parity = (e8.pair(weyl_rho, weyl_rho) // 2) % 2
    # Check whether g(c)^2 == (-1)^(q(c + weyl_rho) - q(weyl_rho))!
    # Wait: q(v) = (v, v)/2 mod 2.
    def q_e8(v):
        return (e8.pair(v, v) // 2) % 2

    q_shift_matches = 0
    for c in [tuple((m >> i) & 1 for i in range(8)) for m in range(256)]:
        alg_exp = sum(c[i] * c[j] * C8[i][j] for i in range(8) for j in range(i + 1, 8)) % 2
        c_plus_rho = e8.add(c, weyl_rho)
        pred_exp = (q_e8(c_plus_rho) - q_e8(weyl_rho)) % 2
        if alg_exp == pred_exp:
            q_shift_matches += 1
    assert q_shift_matches == 256

    # 2f. Maximal commuting subgroups (Lagrangian 4-spaces of E8 / 2 E8)
    # Check natural sublattices mod 2 E8:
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
        res = [(0,) * 8]
        for b in basis:
            res = res + [tuple((x + y) % 2 for x, y in zip(r, b)) for r in res]
        return res

    def is_isotropic_f2(basis):
        for i in range(len(basis)):
            for j in range(i, len(basis)):
                if e8.pair(basis[i], basis[j]) % 2 != 0:
                    return False
        return True

    first4 = wires.first_four()
    second4 = [v for v in e8.ROOTS if all(wires.to_wires(v)[k] == 0 for k in range(4))]
    d5_roots = [v for v in e8.ROOTS if e8.top(v) <= 5]
    a3_roots = [v for v in e8.ROOTS if all(v[i] == 0 for i in range(5))]  # nodes 6,7,8

    # Check 4 mutually orthogonal roots inside first4:
    # In wire coords, e0+e1, e0-e1, e2+e3, e2-e3
    f4_orth4 = [v for v in first4 if v in [
        tuple(int(t) for t in wires.from_wires((1, 1, 0, 0, 0, 0, 0, 0))),
        tuple(int(t) for t in wires.from_wires((1, -1, 0, 0, 0, 0, 0, 0))),
        tuple(int(t) for t in wires.from_wires((0, 0, 1, 1, 0, 0, 0, 0))),
        tuple(int(t) for t in wires.from_wires((0, 0, 1, -1, 0, 0, 0, 0))),
    ]]
    s4_orth4 = [v for v in second4 if v in [
        tuple(int(t) for t in wires.from_wires((0, 0, 0, 0, 1, 1, 0, 0))),
        tuple(int(t) for t in wires.from_wires((0, 0, 0, 0, 1, -1, 0, 0))),
        tuple(int(t) for t in wires.from_wires((0, 0, 0, 0, 0, 0, 1, 1))),
        tuple(int(t) for t in wires.from_wires((0, 0, 0, 0, 0, 0, 1, -1))),
    ]]
    assert len(f4_orth4) == 4 and len(s4_orth4) == 4

    # Construct explicit Lagrangian 4-spaces:
    # (1) From wires.UP: look at 8 mutually orthogonal doubled wires UP[0..7]
    # Note (UP[0] + UP[1])/2 = (0, 1, 0, 0, 0, 0, 0, 0) = alpha_2 (root).
    # In fact, UP[0], UP[2], UP[4], UP[6] are 4 mutually orthogonal doubled wires (pair=0 mod 2)!
    #Wait: what is f2_rank of UP[0..7]? Let's check!
    up_rank = f2_rank(wires.UP)
    # Also take 3 from f4_orth4 + 1 from s4_orth4 (e.g. e0+e1, e0-e1, e2+e3, e4+e5):
    lag_4roots_f4_s4 = f4_orth4[:3] + [s4_orth4[0]]
    # Also take 4 orthogonal roots from D5 + A3: e.g. alpha_1, alpha_2, alpha_5, alpha_7!
    # Wait: pair(alpha_1, alpha_2) = 0, pair(alpha_1, alpha_5) = 0, pair(alpha_2, alpha_5) = 0!
    # And alpha_7: pair(alpha_7, alpha_1)=0, pair(alpha_7, alpha_2)=0, pair(alpha_7, alpha_5)=0!
    lag_nodes_1257 = [e8.node(0), e8.node(1), e8.node(4), e8.node(6)]
    # Notice nodes 1, 2, 5, 7 + node 9 = F9 (the odd bipartite set of E9)!
    # Wait: nodes 1, 2, 5, 7 are ALL pairwise non-adjacent in E8! Wait: 1-3-4-5-6-7-8, 2-4!
    # Check edges among {1, 2, 5, 7}: NONE! Wait: in E8 bipartite coloring:
    # F8 = {3, 2, 5, 7} and G8 = {1, 4, 6, 8}!
    # Both F8 = {alpha_3, alpha_2, alpha_5, alpha_7} AND G8 = {alpha_1, alpha_4, alpha_6, alpha_8}
    # consist of FOUR PAIRWISE ORTHOGONAL SIMPLE ROOTS!!
    F8_nodes = [e8.node(i) for i in (2, 1, 4, 6)]  # nodes 3, 2, 5, 7
    G8_nodes = [e8.node(i) for i in (0, 3, 5, 7)]  # nodes 1, 4, 6, 8

    # Check which cosets of F8_nodes and G8_nodes square to +I vs -I in G_1 / K_basis!
    def analyze_lagrangian(name, basis):
        rk = f2_rank(basis)
        iso = is_isotropic_f2(basis)
        span = f2_span(basis)
        sq_dist = Counter()
        roots_in_span = [u for u in e8.ROOTS if tuple(x % 2 for x in u) in set(span)]
        for c in span:
            alg_exp = sum(c[i] * c[j] * C8[i][j] for i in range(8) for j in range(i + 1, 8)) % 2
            sq_dist[1 if alg_exp == 0 else -1] += 1
        return {
            "name": name,
            "f2_rank": rk,
            "is_isotropic_pair_mod2": iso,
            "size_mod_2E8": len(set(span)),
            "num_E8_roots_in_span": len(roots_in_span),
            "g_sq_distribution_in_G1_mod_K": {"+1": sq_dist[1], "-1": sq_dist[-1]},
        }

    lagrangian_checks = {
        "first_four_D4_all_24": f2_rank(first4),
        "second_four_D4_all_24": f2_rank(second4),
        "first_four_orth4": analyze_lagrangian("first_four_orth4", f4_orth4),
        "first3_plus_second1": analyze_lagrangian("first3_plus_second1", lag_4roots_f4_s4),
        "F8_bipartite_nodes_3_2_5_7": analyze_lagrangian("F8_nodes_3257", F8_nodes),
        "G8_bipartite_nodes_1_4_6_8": analyze_lagrangian("G8_nodes_1468", G8_nodes),
        "nodes_1_2_5_7": analyze_lagrangian("nodes_1257", lag_nodes_1257),
        "D5_rank": f2_rank(d5_roots),
        "A3_rank": f2_rank(a3_roots),
        "wires_UP_rank": up_rank,
        "wires_UP_0246": analyze_lagrangian("wires_UP_0246", [wires.UP[i] for i in (0, 2, 4, 6)]),
        "wires_UP_0123": analyze_lagrangian("wires_UP_0123", [wires.UP[i] for i in (0, 1, 2, 3)]),
        "wires_UP_4567": analyze_lagrangian("wires_UP_4567", [wires.UP[i] for i in (4, 5, 6, 7)]),
    }

    # Verify directly by word evaluation that tilde_T_{F8} and tilde_T_{G8} commute on L=1!
    for grp_name, basis in [("F8", F8_nodes), ("G8", G8_nodes)]:
        for i in range(len(basis)):
            for j in range(i + 1, len(basis)):
                comm = commutator_word(tilde_T(basis[i]), tilde_T(basis[j]))
                for r in test_L1[:5]:
                    ro, so = apply_word(C10, comm, r, 1)
                    assert ro == r and so == 1

    # 2g. How n_1..n_8 act on tilde_T_u by conjugation on L=1
    # n_j * tilde_T_u * n_j^{-1} * (tilde_T_{s_j(u)})^{-1}
    nj_action_summary = {}
    for j in range(8):
        const_count = 0
        sign_counts = Counter()
        for u in e8.ROOTS[:48]:  # sample 48 roots across storeys
            su = e8.mirror_node(j, u)
            w_conj = invert_word(tilde_T(su)) + [(j, -1)] + tilde_T(u) + [(j, 1)]
            signs = {apply_word(C10, w_conj, r, 1)[1] for r in test_L1[:6]}
            assert len(signs) == 1
            const_count += 1
            sign_counts[next(iter(signs))] += 1
        nj_action_summary[f"n_{j+1}"] = {
            "sample_roots_tested": const_count,
            "all_constant_scalar_on_L1": True,
            "sign_counts": {"+1": sign_counts[1], "-1": sign_counts[-1]},
        }

    return {
        "tilde_T_THETA_stabilizer_n1_to_n7_signs": stab_signs,
        "tilde_T_u_times_tilde_T_negu_all_240_u": {
            "L0_sign_sets": {str(k): v for k, v in tu_tnegu_summary["L0"].items()},
            "L1_p0_counts": {"+1": tu_tnegu_summary["L1_p0"][1], "-1": tu_tnegu_summary["L1_p0"][-1]},
            "L1_sample_sign_sets": {str(k): v for k, v in tu_tnegu_summary["L1_sample"].items()},
            "L1_always_constant_across_sample": tu_tnegu_constant_on_L1,
            "L1_all240_h1_constant_for_simple_and_theta": all240_tu_tnegu_const,
            "L1_by_height_mod2": {f"ht_mod2={k[0]},s={k[1]}": v for k, v in sorted(tu_tnegu_by_height_mod2.items())},
            "L1_by_PF": {f"PF={k[0]},s={k[1]}": v for k, v in sorted(tu_tnegu_by_PF.items())},
            "L1_by_SM_kind": {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(tu_tnegu_by_kind.items())},
            "L1_by_wire_type": {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(tu_tnegu_by_wire.items())},
            "L2_sign_sets": {str(k): v for k, v in tu_tnegu_summary["L2"].items()},
        },
        "tilde_T_u_sq_commutes_with_PF_and_Tw": t2_comm_PF and t2_comm_Tw,
        "triangle_tilde_T_u_Tw_invTuw_when_u_plus_w_root": {
            "L0_sign_sets": {str(k): v for k, v in tri_summary["L0"].items()},
            "L1_p0_counts": {"+1": tri_summary["L1_p0"][1], "-1": tri_summary["L1_p0"][-1]},
            "L1_sample_sign_sets": {str(k): v for k, v in tri_summary["L1_sample"].items()},
            "L1_always_constant": tri_all_const_L1,
            "L2_sign_sets": {str(k): v for k, v in tri_summary["L2"].items()},
        },
        "squares_triangle_Tu2_Tw2_invTuw2_on_L1_p0": {"+1": sq_tri_L1[1], "-1": sq_tri_L1[-1]},
        "extraspecial_2_1_8_plus_mod_K_basis": {
            "root_Tu2_mod_K_basis_counts": {"+1": root_sq_mod_K[1], "-1": root_sq_mod_K[-1]},
            "cosets_squaring_to_plus1": g_sq_counts[1],
            "cosets_squaring_to_minus1": g_sq_counts[-1],
            "group_order": 512,
            "elements_g2_eq_I": 2 * g_sq_counts[1],
            "elements_order_4": 2 * g_sq_counts[-1],
            "rho_pair_all_odd": rho_pair_all1,
            "rho_half_norm_sq_mod_2": rho_half_norm_parity,
            "matches_q_shifted_by_rho_on_all_256": q_shift_matches == 256,
        },
        "lagrangian_subspaces_E8_mod_2E8": lagrangian_checks,
        "n1_to_n8_conjugation_on_tilde_T_u_L1": nj_action_summary,
    }


# ---------------------------------------------------------------------------
# Part 3: Lifted second-stack shifts tilde_S_w and lifted E9 day (tilde_W9)^30
# ---------------------------------------------------------------------------
def find_short_root_sum_for_T(T):
    """Find a short decomposition of T as a sum of E8 roots using greedy norm reduction."""
    cur = T
    roots = []
    while any(cur):
        cur_nrm = e8.pair(cur, cur)
        # Pick root u minimizing (cur - u)^2 = cur_nrm + 2 - 2*(cur, u)
        best_u = max(e8.ROOTS, key=lambda u: e8.pair(cur, u))
        nxt = e8.sub(cur, best_u)
        assert e8.pair(nxt, nxt) < cur_nrm
        roots.append(best_u)
        cur = nxt
    assert len(roots) > 0
    s = (0,) * 8
    for u in roots:
        s = e8.add(s, u)
    assert s == T
    return roots


def run_part3(tilde_T, tilde_S, h2_x, SM):
    # 3a. [tilde_S_u, tilde_S_w] across L=0 (f=0,1), L=1 (h=0,1,2), L=2 (f=0)
    sectors = {
        "L0_f0_240": (0, [xlf_to_vec10(a, 0, 0) for a in e8.ROOTS]),
        "L0_f1_240": (1, [xlf_to_vec10(a, 0, 1) for a in e8.ROOTS]),
        "L1_h0_p0_1": (-1, [xlf_to_vec10((0,) * 8, 1, -1)]),
        "L1_h1_240": (0, [xlf_to_vec10(a, 1, 0) for a in e8.ROOTS]),
        "L1_h2_sample_240": (1, [xlf_to_vec10(x, 1, 1) for x in h2_x[:240]]),
        "L2_f0_240": (0, [xlf_to_vec10(a, 2, 0) for a in e8.ROOTS]),
    }

    # Test pairs (u, w) across pairings -2..2
    pairs_by_p = {}
    u_anchor = e8.THETA
    for p in (-2, -1, 0, 1, 2):
        w = next(r for r in e8.ROOTS if e8.pair(u_anchor, r) == p)
        pairs_by_p[p] = (u_anchor, w)

    ss_by_p = {}
    for p, (u, w) in pairs_by_p.items():
        comm = commutator_word(tilde_S(u), tilde_S(w))
        sec_res = {}
        for sname, (f_val, roots) in sectors.items():
            exp_s = 1 if (f_val * p) % 2 == 0 else -1
            cnt = Counter()
            for r in roots:
                ro, so = apply_word(C10, comm, r, 1)
                assert ro == r and so == exp_s
                cnt[so] += 1
            sec_res[sname] = {"expected": exp_s, "+1": cnt[1], "-1": cnt[-1]}
        ss_by_p[str(p)] = sec_res

    # Sweep u = alpha_1 against all 240 w on 1 representative from each sector
    u0 = e8.node(0)
    su0 = tilde_S(u0)
    reps = {
        "L0_f0": (0, xlf_to_vec10(e8.node(0), 0, 0)),
        "L0_f1": (1, xlf_to_vec10(e8.node(0), 0, 1)),
        "L1_h0": (-1, xlf_to_vec10((0,) * 8, 1, -1)),
        "L1_h1": (0, xlf_to_vec10(e8.node(0), 1, 0)),
        "L1_h2": (1, xlf_to_vec10(h2_x[0], 1, 1)),
        "L2_f0": (0, xlf_to_vec10(e8.node(0), 2, 0)),
    }
    sweep_ok = 0
    for w in e8.ROOTS:
        p = e8.pair(u0, w)
        comm = commutator_word(su0, tilde_S(w))
        all_ok = True
        for sname, (f_val, r) in reps.items():
            exp_s = 1 if (f_val * p) % 2 == 0 else -1
            ro, so = apply_word(C10, comm, r, 1)
            if ro != r or so != exp_s:
                all_ok = False
        if all_ok:
            sweep_ok += 1
    assert sweep_ok == 240

    # 3b. Lifted E9 day (tilde_W9)^30 on L=1 places vs tilde_T_{T_day}
    F9 = [(i, 1) for i in [2, 1, 4, 6, 8]]
    G9 = [(i, 1) for i in [0, 3, 5, 7]]
    day_word = (F9 + G9) * 30  # tilde_W9^30 for W9 = G9 * F9

    T_day = (1, 0, 0, 3, 0, 2, 0, 1)
    assert e8.pair(T_day, T_day) == 30

    # Verify lattice action on L=1 (p0 and all 240 h=1)
    p0 = xlf_to_vec10((0,) * 8, 1, -1)
    p0_out, s_p0_day = apply_word(C10, day_word, p0, 1)
    assert p0_out == xlf_to_vec10(T_day, 1, -1 + 15)

    for a in e8.ROOTS:
        r_in = xlf_to_vec10(a, 1, 0)
        r_out, _ = apply_word(C10, day_word, r_in, 1)
        assert r_out == xlf_to_vec10(e8.add(a, T_day), 1, e8.pair(a, T_day) + 15)

    # Factor T_day as a sum of E8 roots (greedy short + simple-root expansion)
    short_roots = find_short_root_sum_for_T(T_day)
    simple_roots = (
        [e8.node(0)]
        + [e8.node(3)] * 3
        + [e8.node(5)] * 2
        + [e8.node(7)]
    )
    assert len(simple_roots) == 7

    def prod_tilde_T(root_list):
        # Evaluation order for tilde_T(r_1) * ... * tilde_T(r_k): apply r_k first ... r_1 last
        w = []
        for r in reversed(root_list):
            w.extend(tilde_T(r))
        return w

    w_Tday_short = prod_tilde_T(short_roots)
    w_Tday_simple = prod_tilde_T(simple_roots)

    # Compare day_word vs w_Tday_short and w_Tday_simple across L=0, L=1 (p0, h=1, h=2), L=2
    day_comparisons = {}
    for label, w_T in [("greedy_short_roots", w_Tday_short), ("simple_7_roots", w_Tday_simple)]:
        ratio_word = invert_word(w_T) + day_word  # (tilde_T_day)^{-1} * (tilde_W9)^30
        res = {}
        for sname, roots in [
            ("L0_f0_240", [xlf_to_vec10(a, 0, 0) for a in e8.ROOTS]),
            ("L1_p0_1", [p0]),
            ("L1_h1_240", [xlf_to_vec10(a, 1, 0) for a in e8.ROOTS]),
            ("L1_h2_sample_240", [xlf_to_vec10(x, 1, 1) for x in h2_x[:240]]),
            ("L2_f0_240", [xlf_to_vec10(a, 2, 0) for a in e8.ROOTS]),
        ]:
            cnt = Counter()
            minus_roots = []
            for idx_r, r in enumerate(roots):
                ro, so = apply_word(C10, ratio_word, r, 1)
                assert ro == r
                cnt[so] += 1
                if so == -1 and len(minus_roots) < 5:
                    minus_roots.append(vec10_to_xlf(r)[0])
            res[sname] = {"+1": cnt[1], "-1": cnt[-1]}
        day_comparisons[label] = {
            "num_roots": len(short_roots) if label == "greedy_short_roots" else len(simple_roots),
            "roots": [list(u) for u in (short_roots if label == "greedy_short_roots" else simple_roots)],
            "ratio_signs": res,
        }

    # Check if the L=0 / L=1 signs of ratio_word match a torus sign (-1)^pair8(x, v)!
    # Check on L0_f0 (all 240 roots): solve linear equation over F_2 for v in Z^8 if possible!
    for label, w_T in [("greedy_short_roots", w_Tday_short), ("simple_7_roots", w_Tday_simple)]:
        ratio_word = invert_word(w_T) + day_word
        # Sign on simple roots alpha_0..alpha_7 at L=0 and L=1:
        s_L0_nodes = [apply_word(C10, ratio_word, xlf_to_vec10(e8.node(i), 0, 0), 1)[1] for i in range(8)]
        s_L1_nodes = [apply_word(C10, ratio_word, xlf_to_vec10(e8.node(i), 1, 0), 1)[1] for i in range(8)]
        s_L1_p0 = apply_word(C10, ratio_word, p0, 1)[1]
        # Construct vector v_L0 in Z^8 (mod 2) with pair(alpha_i, v) = (1 if s=-1 else 0) mod 2
        # Wait: C8 * v_L0 = bits mod 2 -> solve over F_2 or Q (det C8 = 1!)
        from fractions import Fraction as F
        def solve_c8(bits):
            M = [[F(C8[i][j]) for j in range(8)] + [F(bits[i])] for i in range(8)]
            for c in range(8):
                piv_r = next(r for r in range(c, 8) if M[r][c] != 0)
                M[c], M[piv_r] = M[piv_r], M[c]
                piv = M[c][c]
                M[c] = [x / piv for x in M[c]]
                for r in range(8):
                    if r != c and M[r][c] != 0:
                        fac = M[r][c]
                        M[r] = [M[r][k] - fac * M[c][k] for k in range(9)]
            return tuple(int(M[i][8]) % 2 for i in range(8))

        bits0 = [0 if s == 1 else 1 for s in s_L0_nodes]
        v0_mod2 = solve_c8(bits0)
        # Test if (-1)^pair8(x, v0_mod2) matches ALL 240 L=0 roots!
        match_L0_torus = all(
            apply_word(C10, ratio_word, xlf_to_vec10(a, 0, 0), 1)[1]
            == (1 if e8.pair(a, v0_mod2) % 2 == 0 else -1)
            for a in e8.ROOTS
        )
        # Also test L=1 against s_L1_p0 * (-1)^pair8(x, v1_mod2)
        bits1 = [0 if (s * s_L1_p0) == 1 else 1 for s in s_L1_nodes]
        v1_mod2 = solve_c8(bits1)
        match_L1_torus = all(
            apply_word(C10, ratio_word, xlf_to_vec10(a, 1, 0), 1)[1]
            == s_L1_p0 * (1 if e8.pair(a, v1_mod2) % 2 == 0 else -1)
            for a in e8.ROOTS
        )
        match_L2_torus = all(
            apply_word(C10, ratio_word, xlf_to_vec10(a, 2, 0), 1)[1]
            == (1 if e8.pair(a, v0_mod2) % 2 == 0 else -1)
            for a in e8.ROOTS
        )
        match_L1_h2_torus = all(
            apply_word(C10, ratio_word, xlf_to_vec10(x, 1, 1), 1)[1]
            == (1 if e8.pair(x, v0_mod2) % 2 == 0 else -1)
            for x in h2_x[:240]
        )
        day_comparisons[label]["torus_fit"] = {
            "L0_s_nodes": s_L0_nodes,
            "L0_v_mod2": list(v0_mod2),
            "L0_matches_240": match_L0_torus,
            "L1_p0_sign": s_L1_p0,
            "L1_s_nodes": s_L1_nodes,
            "L1_v_mod2": list(v1_mod2),
            "L1_matches_240": match_L1_torus,
            "L1_h2_matches_240": match_L1_h2_torus,
            "L2_matches_L0_torus_240": match_L2_torus,
        }

    # Also check raw Chevalley signs of (tilde_W9)^30 on L=1 h=1 (240 roots) by SM
    rows_by_idx = {r["i"]: r for r in SM["rows"]}
    raw_h1_signs = Counter()
    raw_h1_by_kind = defaultdict(Counter)
    for ri, a in enumerate(e8.ROOTS):
        _, s = apply_word(C10, day_word, xlf_to_vec10(a, 1, 0), 1)
        raw_h1_signs[s] += 1
        raw_h1_by_kind[rows_by_idx[ri]["kind"]][s] += 1

    return {
        "tilde_S_commutator_by_pairing": ss_by_p,
        "tilde_S_sweep_u_node1_all_240_w_matches": sweep_ok,
        "T_day_vector": list(T_day),
        "day_word_on_L1_raw_C10_h1": {
            "total": {"+1": raw_h1_signs[1], "-1": raw_h1_signs[-1]},
            "by_kind": {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(raw_h1_by_kind.items())},
        },
        "day_vs_tilde_T_Tday": day_comparisons,
    }


# ---------------------------------------------------------------------------
# Part 4: Lifted tilde_T13^4 and tilde_T13^8 on E13 (CRY-284 follow-up)
# ---------------------------------------------------------------------------
def run_part4(SM):
    # 4a. Verify Tits relations on C13 across simple roots, L=0 stack, k=1 lightline
    simple13 = [tuple(1 if k == i else 0 for k in range(13)) for i in range(13)]
    stack13 = [xlf_k13_to_vec13(a, 0, 0, 0, 0, 0) for a in e8.ROOTS]
    light13 = [xlf_k13_to_vec13(a, 1, 1, 1, 0, 0) for a in e8.ROOTS]
    test_roots_13 = simple13 + stack13 + light13

    braid_ok = 0
    comm_ok = 0
    n2_ok = 0
    n4_ok = 0
    p_seen = set()
    for r in test_roots_13:
        assert pair_N(C13, r, r) == 2
        for i in range(13):
            p = sum(C13[i][k] * r[k] for k in range(13))
            p_seen.add(p)
            r1, s1 = apply_n(C13, i, r, 1)
            r2, s2 = apply_n(C13, i, r1, s1)
            assert r2 == r and s2 == (1 if p % 2 == 0 else -1)
            n2_ok += 1
            r3, s3 = apply_n(C13, i, r2, s2)
            r4, s4 = apply_n(C13, i, r3, s3)
            assert r4 == r and s4 == 1
            n4_ok += 1
            for j in range(i + 1, 13):
                if C13[i][j] == -1:
                    x1, sx1 = apply_n(C13, i, r, 1)
                    x2, sx2 = apply_n(C13, j, x1, sx1)
                    x3, sx3 = apply_n(C13, i, x2, sx2)
                    y1, sy1 = apply_n(C13, j, r, 1)
                    y2, sy2 = apply_n(C13, i, y1, sy1)
                    y3, sy3 = apply_n(C13, j, y2, sy2)
                    assert (x3, sx3) == (y3, sy3)
                    braid_ok += 1
                else:
                    x1, sx1 = apply_n(C13, i, r, 1)
                    x2, sx2 = apply_n(C13, j, x1, sx1)
                    y1, sy1 = apply_n(C13, j, r, 1)
                    y2, sy2 = apply_n(C13, i, y1, sy1)
                    assert (x2, sx2) == (y2, sy2)
                    comm_ok += 1

    # 4b. Define tilde_F13, tilde_G13, tilde_T13 = tilde_G13 * tilde_F13
    F13_idx = [2, 1, 4, 6, 8, 10, 12]  # nodes 3, 2, 5, 7, 9, 11, 13
    G13_idx = [0, 3, 5, 7, 9, 11]      # nodes 1, 4, 6, 8, 10, 12
    F13 = [(i, 1) for i in F13_idx]
    G13 = [(i, 1) for i in G13_idx]
    tilde_T13 = F13 + G13  # evaluation order: F13 first, then G13
    tilde_T13_4 = tilde_T13 * 4
    tilde_T13_8 = tilde_T13 * 8

    # 4c. Conjugation of P_F and n_6^2 by tilde_T13^k (k = 0..16)
    PF_word = [(1, 1), (1, 1), (4, 1), (4, 1)]
    n6sq_word = [(5, 1), (5, 1)]

    def conj_T13_torus(init_nodes_vec, max_k=16):
        """Track T13^k(v) in Z^13 and mod 2, and verify tilde_T13^k * torus(v) * tilde_T13^{-k}
        equals torus(T13^k(v)) on simple13 + light13!"""
        cur = init_nodes_vec
        history = []
        w_conj = list(PF_word if init_nodes_vec == (0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0) else n6sq_word)
        for k in range(max_k + 1):
            # Verify on all simple13 + sample light13
            cur_mod2 = tuple(x % 2 for x in cur)
            ok = True
            for r in simple13 + light13[:24]:
                ro, so = apply_word(C13, w_conj, r, 1)
                exp_s = 1 if (pair_N(C13, r, cur) % 2 == 0) else -1
                if ro != r or so != exp_s:
                    ok = False
                    break
            assert ok
            history.append({"k": k, "vec": list(cur), "mod2": list(cur_mod2)})
            # Advance cur by T13, and w_conj -> tilde_T13 * w_conj * tilde_T13^{-1}
            cur, _ = apply_word(C13, tilde_T13, cur, 1)
            w_conj = invert_word(tilde_T13) + w_conj + tilde_T13
        return history

    a25_13 = tuple(1 if i in (1, 4) else 0 for i in range(13))
    a6_13 = tuple(1 if i == 5 else 0 for i in range(13))
    PF_orbit = conj_T13_torus(a25_13, 16)
    n6_orbit = conj_T13_torus(a6_13, 16)

    # Check period of T13 mod 2 on ALL of F_2^13 (by tracking the 13 basis vectors mod 2)!
    def T13_vec(v):
        return apply_word(C13, tilde_T13, v, 1)[0]

    basis_mod2 = [tuple(1 if k == i else 0 for k in range(13)) for i in range(13)]
    cur_b = list(basis_mod2)
    period_mod2 = None
    for k in range(1, 200):
        cur_b = [tuple(x % 2 for x in T13_vec(v)) for v in cur_b]
        if cur_b == basis_mod2:
            period_mod2 = k
            break

    # 4d. Action on E13_Phi8 Z-basis b0..b3 and E13_Phi2 b_phi2 (note apply_word works on any r in Z^13!)
    b0 = (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0)
    b1 = (1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0)
    b2 = (0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0)
    b3 = (0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1)
    phi8_basis = [b0, b1, b2, b3]
    for b in phi8_basis:
        assert pair_N(C13, b, b) == 4
        assert sum(C13[5][k] * b[k] for k in range(13)) == 0  # node 6 = 0

    phi8_results = {}
    for idx_b, b in enumerate(phi8_basis):
        r1, s1 = apply_word(C13, tilde_T13, b, 1)
        r4, s4 = apply_word(C13, tilde_T13_4, b, 1)
        r8, s8 = apply_word(C13, tilde_T13_8, b, 1)
        assert r4 == tuple(-x for x in b)
        assert r8 == b
        # Also check P_F and n_6^2 on b
        s_pf = sign_of_torus(C13, [1, 4], b)
        s_n6 = sign_of_torus(C13, [5], b)
        phi8_results[f"b{idx_b}"] = {
            "T13_sign": s1,
            "T13_target": ("b2" if r1 == b2 else "b3" if r1 == b3 else "b1" if r1 == b1 else "-b0" if r1 == tuple(-x for x in b0) else str(r1)),
            "T13_4_sign": s4,
            "T13_8_sign": s8,
            "P_F": s_pf,
            "n6_sq": s_n6,
        }

    # Also test integer sums b_i +- b_j (shortest vectors of square 6 or 8 or 10 in Phi8)
    phi8_pair_signs = Counter()
    for i in range(4):
        for j in range(i + 1, 4):
            for sg in (1, -1):
                v = tuple(phi8_basis[i][k] + sg * phi8_basis[j][k] for k in range(13))
                r4, s4 = apply_word(C13, tilde_T13_4, v, 1)
                r8, s8 = apply_word(C13, tilde_T13_8, v, 1)
                assert r4 == tuple(-x for x in v) and r8 == v
                phi8_pair_signs[(s4, s8)] += 1

    b_phi2 = (0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1)
    assert pair_N(C13, b_phi2, b_phi2) == 12
    r1_p2, s1_p2 = apply_word(C13, tilde_T13, b_phi2, 1)
    r2_p2, s2_p2 = apply_word(C13, tilde_T13 * 2, b_phi2, 1)
    assert r1_p2 == tuple(-x for x in b_phi2) and r2_p2 == b_phi2

    # 4e. Signs of tilde_T13, tilde_T13^4, tilde_T13^8 on 240 k=1 light-line roots (x, 1, 1; 1, 0, 0)
    # and 240 L=0 stack roots (x, 0, 0; 0, 0, 0) and 13 simple roots
    rows_by_idx = {r["i"]: r for r in SM["rows"]}

    def track_t13_signs_240(lift_fn):
        s1_cnt = Counter()
        s4_cnt = Counter()
        s8_cnt = Counter()
        by_kind_s4 = defaultdict(Counter)
        by_pf_s4 = defaultdict(Counter)
        by_n6_s4 = defaultdict(Counter)
        by_kind_s8 = defaultdict(Counter)
        for ri, a in enumerate(e8.ROOTS):
            r = lift_fn(a)
            _, s1 = apply_word(C13, tilde_T13, r, 1)
            _, s4 = apply_word(C13, tilde_T13_4, r, 1)
            _, s8 = apply_word(C13, tilde_T13_8, r, 1)
            s1_cnt[s1] += 1
            s4_cnt[s4] += 1
            s8_cnt[s8] += 1
            kind = rows_by_idx[ri]["kind"]
            pf = sign_of_torus(C13, [1, 4], r)
            n6 = sign_of_torus(C13, [5], r)
            by_kind_s4[kind][s4] += 1
            by_pf_s4[str(pf)][s4] += 1
            by_n6_s4[str(n6)][s4] += 1
            by_kind_s8[kind][s8] += 1
        fmt = lambda d: {k: {"+1": c[1], "-1": c[-1]} for k, c in sorted(d.items())}
        return {
            "T13_1_signs": {"+1": s1_cnt[1], "-1": s1_cnt[-1]},
            "T13_4_signs": {"+1": s4_cnt[1], "-1": s4_cnt[-1]},
            "T13_8_signs": {"+1": s8_cnt[1], "-1": s8_cnt[-1]},
            "T13_4_by_SM_kind": fmt(by_kind_s4),
            "T13_4_by_P_F": fmt(by_pf_s4),
            "T13_4_by_n6_sq": fmt(by_n6_s4),
            "T13_8_by_SM_kind": fmt(by_kind_s8),
        }

    k1_res = track_t13_signs_240(lambda a: xlf_k13_to_vec13(a, 1, 1, 1, 0, 0))
    L0_res = track_t13_signs_240(lambda a: xlf_k13_to_vec13(a, 0, 0, 0, 0, 0))

    simple_res = {}
    for i in range(13):
        r = simple13[i]
        _, s1 = apply_word(C13, tilde_T13, r, 1)
        _, s4 = apply_word(C13, tilde_T13_4, r, 1)
        _, s8 = apply_word(C13, tilde_T13_8, r, 1)
        simple_res[f"alpha_{i+1}"] = {"T13": s1, "T13_4": s4, "T13_8": s8}

    return {
        "C13_tits_verification": {
            "num_roots_tested": len(test_roots_13),
            "pairings_seen": sorted(p_seen),
            "n2_passed": n2_ok,
            "n4_passed": n4_ok,
            "braid_passed": braid_ok,
            "comm_passed": comm_ok,
        },
        "T13_period_on_F2_13": period_mod2,
        "conjugation_PF_under_tilde_T13_k": PF_orbit,
        "conjugation_n6_sq_under_tilde_T13_k": n6_orbit,
        "E13_Phi8_basis_signs": phi8_results,
        "E13_Phi8_pair_sums_T13_4_and_8_signs": {f"({k[0]},{k[1]})": v for k, v in sorted(phi8_pair_signs.items())},
        "E13_Phi2_b0_signs": {"T13": s1_p2, "T13_2": s2_p2, "P_F": sign_of_torus(C13, [1, 4], b_phi2), "n6_sq": sign_of_torus(C13, [5], b_phi2)},
        "k1_lightline_240": k1_res,
        "L0_stack_240": L0_res,
        "simple_roots_13": simple_res,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    h2_x = build_h2_x_vectors()
    SM = standard_model.build()
    tilde_T, tilde_S, w_theta, root_words, tilde_T_THETA = build_shift_words()

    p1 = run_part1(tilde_T, SM)
    t1 = time.time()
    p2 = run_part2(tilde_T, w_theta, root_words, tilde_T_THETA, SM)
    t2 = time.time()
    p3 = run_part3(tilde_T, tilde_S, h2_x, SM)
    t3 = time.time()
    p4 = run_part4(SM)
    t4 = time.time()

    out = {
        "run": 1506,
        "timings_sec": {
            "part1": round(t1 - t0, 3),
            "part2": round(t2 - t1, 3),
            "part3": round(t3 - t2, 3),
            "part4": round(t4 - t3, 3),
            "total": round(t4 - t0, 3),
        },
        "part1_superalgebra_commutators": p1,
        "part2_level1_shift_group_2_1_8_plus": p2,
        "part3_tilde_S_and_E9_day_on_L1": p3,
        "part4_E13_tilde_T13": p4,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {out_path} in {out['timings_sec']['total']}s")


if __name__ == "__main__":
    main()
