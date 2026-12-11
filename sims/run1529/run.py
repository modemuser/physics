"""Run 1529: All 256 EDGES9 cuts' half-day reflections W_9(o)^{15},
Spherical t-design audit (2k = 2, 4, 6) on E8 / P_F / SM subsets,
and 16D half-day lifts J(o) = U_W9(o)^{15} across all 256 cuts.

Clean crystal only: tower/ and sims/run1512, run1519, run1523, run1526.
Pure Python 3.9 stdlib only (int, Fraction, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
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

from tower import charges, e8, standard_model, wires
from sims.run1512.run import (
    Q2_ONE,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_T,
    q2_mat_trace,
    q2_str,
)
from sims.run1519.run import (
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    dyadic_pow,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    permute_tensor_factors_2_4_2_to_4_4,
    permute_vec_2_4_2_to_4_4,
    qc_is_zero,
    qc_mat_from_q2,
    qc_rank,
    qc_str,
    topo_orders_for_orient,
)
from sims.run1523.run import qc_mat_mul
from sims.run1526.run import (
    coset_to_int,
    f2_mat_apply_int,
    f2_mat_eye,
    f2_mat_mul,
    int_to_coset,
    pauli_expand_qc,
)


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def frv(v):
    return [fr(x) for x in v]


def mat_key(M):
    return tuple(tuple(row) for row in M)


def mat_pow_int(M, k):
    res = mat_eye(len(M))
    base = M
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_vec(M, v):
    return tuple(sum(M[i][k] * v[k] for k in range(len(v))) for i in range(len(M)))


def solve_linear(M, y):
    n = len(M)
    A = [[F(x) for x in M[i]] + [F(y[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [a - fac * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))


def dual_vec(form_func):
    y = [F(form_func(e8.node(j))) for j in range(8)]
    return solve_linear(e8.CARTAN, y)


def q_e8(v):
    """Exact quadratic form q(v) = 1/2 (v, v) mod 2 on Q(E8)."""
    s = sum(v[i] * v[i] for i in range(8))
    for i, j in e8.EDGES:
        s -= v[i - 1] * v[j - 1]
    return s % 2


# ===========================================================================
# PART 1: All 256 EDGES9 cuts' half-day reflections W_9(o)^{15} and T_half(o)
# ===========================================================================
def run_part1(sm_data):
    RO = e8.ROOTS
    IDX = e8.INDEX
    POS_ROOTS = [r for r in RO if e8.height(r) > 0]
    assert len(POS_ROOTS) == 120

    # Precompute reflection matrix for every positive root
    refl_to_pos = {}
    for r in POS_ROOTS:
        Mr = e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))
        k = mat_key(Mr)
        assert k not in refl_to_pos
        refl_to_pos[k] = r
    assert len(refl_to_pos) == 120

    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]

    EDGES9_1BASED = e8.EDGES + [(8, 9)]

    def reflect9_1based(j, v):
        if j <= 8:
            return e8.mirror_node(j - 1, v)
        return e8.add(e8.mirror_root(e8.THETA, v), e8.THETA)

    # Charge / decomposition setup (matching run 1516)
    w_c1 = tuple(F(x) for x in e8.node(0))
    w_c2 = tuple(F(x) for x in e8.node(2))
    w_T3 = dual_vec(charges.weak)
    w_Y = dual_vec(charges.hyper_A)
    w_Z = dual_vec(lambda v: (F(5) * charges.weak(v) - F(3) * charges.hyper_A(v)) / 8)
    w_HML = dual_vec(lambda v: F(v[5]) - F(2, 3) * F(v[3]))
    a3_basis = [
        tuple(F(x) for x in e8.node(6)),
        tuple(F(x) for x in e8.node(7)),
        tuple(F(-x) for x in e8.THETA),
    ]
    G_a3 = [[F(e8.pair(a3_basis[i], a3_basis[j])) for j in range(3)] for i in range(3)]
    G_col = [[F(e8.pair(w_c1, w_c1)), F(e8.pair(w_c1, w_c2))],
             [F(e8.pair(w_c2, w_c1)), F(e8.pair(w_c2, w_c2))]]
    v_1D = tuple(F(x) for x in (2, 3, 4, 6, 5, 0, 0, 0))

    def decomp(vec):
        col_c = solve_linear(G_col, [F(e8.pair(vec, w_c1)), F(e8.pair(vec, w_c2))])
        c_T3 = F(e8.pair(vec, w_T3)) / F(e8.pair(w_T3, w_T3))
        c_Y = F(e8.pair(vec, w_Y)) / F(e8.pair(w_Y, w_Y))
        a3_c = solve_linear(G_a3, [F(e8.pair(vec, av)) for av in a3_basis])
        c_1d = F(e8.pair(vec, v_1D)) / F(e8.pair(v_1D, v_1D))
        col_sq = sum(col_c[i] * G_col[i][j] * col_c[j] for i in range(2) for j in range(2))
        ew_sq = c_T3 * c_T3 * F(e8.pair(w_T3, w_T3)) + c_Y * c_Y * F(e8.pair(w_Y, w_Y))
        a3_sq = sum(a3_c[i] * G_a3[i][j] * a3_c[j] for i in range(3) for j in range(3))
        v1d_sq = c_1d * c_1d * F(e8.pair(v_1D, v_1D))
        return {
            "col_sq": col_sq,
            "ew_sq": ew_sq,
            "a3_sq": a3_sq,
            "v1d_sq": v1d_sq,
            "c_T3": c_T3,
            "c_Y": c_Y,
            "c_1d": c_1d,
            "a3_c": a3_c,
        }

    sm_rows = sm_data["rows"]
    copy_of = sm_data["COPY"]

    cuts = []
    root_counts = Counter()
    thalf_sq_counts = Counter()
    thalf_r_pair_counts = Counter()
    thalf_decomp_sq_counts = Counter()
    day_r_pair_zero_all = True
    single_refl_all = True

    for orient in itertools.product((0, 1), repeat=8):
        ord_1 = topo_orders_for_orient(orient)
        W9 = mat_eye(8)
        for j in ord_1:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow_int(W9, 15)
        W9_30 = mat_mul(W9_15, W9_15)
        assert W9_30 == mat_eye(8)

        tr = sum(W9_15[i][i] for i in range(8))
        r_pos = refl_to_pos.get(mat_key(W9_15))
        if r_pos is None or tr != 6:
            single_refl_all = False

        # Affine step (stepOrd o)^{15}(0) and (stepOrd o)^{30}(0)
        v = (0,) * 8
        for _ in range(15):
            for j in ord_1:
                v = reflect9_1based(j, v)
        t_half = tuple(v)
        for _ in range(15):
            for j in ord_1:
                v = reflect9_1based(j, v)
        day_vec = tuple(v)

        assert e8.pair(day_vec, day_vec) == 30
        assert tuple(a + b for a, b in zip(mat_vec(W9_15, t_half), t_half)) == day_vec
        assert mat_vec(W9_15, day_vec) == day_vec
        if e8.pair(day_vec, r_pos) != 0:
            day_r_pair_zero_all = False

        th_sq = e8.pair(t_half, t_half)
        th_r_pair = e8.pair(t_half, r_pos)
        th_dec = decomp(t_half)

        root_counts[r_pos] += 1
        thalf_sq_counts[th_sq] += 1
        thalf_r_pair_counts[th_r_pair] += 1
        thalf_decomp_sq_counts[(fr(th_dec["col_sq"]), fr(th_dec["ew_sq"]), fr(th_dec["a3_sq"]), fr(th_dec["v1d_sq"]))] += 1

        cuts.append({
            "orient": orient,
            "ord_1": ord_1,
            "W9_15": W9_15,
            "r_pos": r_pos,
            "t_half": t_half,
            "day_vec": day_vec,
            "th_sq": th_sq,
            "th_r_pair": th_r_pair,
        })

    # Inspect distinct positive roots r(o)
    distinct_roots = sorted(root_counts.keys(), key=lambda r: (e8.height(r), r))
    mult_dist = Counter(root_counts.values())

    root_details = []
    pf_counts_weighted = Counter()
    pf_counts_distinct = Counter()
    group_counts_weighted = Counter()
    group_counts_distinct = Counter()
    height_counts_weighted = Counter()
    height_counts_distinct = Counter()
    storey_counts_weighted = Counter()
    storey_counts_distinct = Counter()
    q8_counts_weighted = Counter()
    q8_counts_distinct = Counter()
    wire_shape_weighted = Counter()
    wire_shape_distinct = Counter()

    for r in distinct_roots:
        cnt = root_counts[r]
        idx_r = IDX[r]
        row = sm_rows[idx_r]
        pf = -1 if (r[5] % 2 != 0) else 1
        h = e8.height(r)
        st = e8.top(r)
        q8_val = q_e8(r)
        w = wires.to_wires(r)
        w_shape = "half_8" if all(abs(x) == F(1, 2) for x in w) else "two_1"

        pf_counts_weighted[pf] += cnt
        pf_counts_distinct[pf] += 1
        group_counts_weighted[row["g"]] += cnt
        group_counts_distinct[row["g"]] += 1
        height_counts_weighted[h] += cnt
        height_counts_distinct[h] += 1
        storey_counts_weighted[st] += cnt
        storey_counts_distinct[st] += 1
        q8_counts_weighted[q8_val] += cnt
        q8_counts_distinct[q8_val] += 1
        wire_shape_weighted[w_shape] += cnt
        wire_shape_distinct[w_shape] += 1

        root_details.append({
            "root": list(r),
            "mult": cnt,
            "height": h,
            "storey": st,
            "PF": pf,
            "q_e8": q8_val,
            "wires": frv(w),
            "wire_shape": w_shape,
            "sm_group": row["g"],
            "sm_mult": row["mult"],
            "T3": row["T3"],
            "Y": row["Y"],
            "Q": row["Q"],
            "colour": row["c"],
            "sm_member": row["mem"],
            "sm_copy": row["cp"],
            "sm_block": row["blk"],
            "sm_cell": row["cell"],
        })

    # Verify exact cube r(a,b,c) = (1, 1+a, 2, 3, 2+b, 2, 1+c, 1) and find exact F_2 linear rules for a,b,c in o_0..o_7
    base_r = (1, 1, 2, 3, 2, 2, 1, 1)
    assert set(distinct_roots) == {
        (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
        for a in (0, 1) for b in (0, 1) for c in (0, 1)
    }

    def find_xor_rules(target_fn):
        matches = []
        for mask in range(256):
            for const in (0, 1):
                if all(((sum(c["orient"][k] for k in range(8) if (mask >> k) & 1) + const) & 1) == target_fn(c) for c in cuts):
                    matches.append({"bits": [k for k in range(8) if (mask >> k) & 1], "const": const})
        return matches

    cube_xor_rules = {
        "a_node2": find_xor_rules(lambda c: c["r_pos"][1] - 1),
        "b_node5": find_xor_rules(lambda c: c["r_pos"][4] - 2),
        "c_node7": find_xor_rules(lambda c: c["r_pos"][6] - 1),
    }

    # Bit-subset dependence: does r(o) depend ONLY on a subset S of bits 0..7?
    determining_subsets = []
    for mask in range(1, 256):
        bits = [k for k in range(8) if (mask >> k) & 1]
        proj_to_roots = defaultdict(set)
        ok = True
        for c in cuts:
            key = tuple(c["orient"][k] for k in bits)
            proj_to_roots[key].add(c["r_pos"])
            if len(proj_to_roots[key]) > 1:
                ok = False
                break
        if ok:
            determining_subsets.append(bits)
    min_len = min(len(b) for b in determining_subsets)
    minimal_determining_subsets = [b for b in determining_subsets if len(b) == min_len]

    # Also check: which bits flip r(o) when toggled? (sensitivity of each bit k=0..7)
    orient_to_root = {c["orient"]: c["r_pos"] for c in cuts}
    bit_flips_root = {}
    for k in range(8):
        same = 0
        diff = 0
        for o, r in orient_to_root.items():
            o2 = list(o)
            o2[k] ^= 1
            if orient_to_root[tuple(o2)] == r:
                same += 1
            else:
                diff += 1
        bit_flips_root[k] = {"edge": list(EDGES9_1BASED[k]), "same_count": same, "diff_count": diff}

    # Check bip and hub cuts
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    hub_orient = (0, 0, 1, 1, 1, 1, 1, 1)
    bip_cut = next(c for c in cuts if c["orient"] == bip_orient)
    hub_cut = next(c for c in cuts if c["orient"] == hub_orient)

    part1_summary = {
        "total_cuts": len(cuts),
        "all_256_are_single_E8_reflections": single_refl_all,
        "all_256_dayVec_orthogonal_to_r": day_r_pair_zero_all,
        "distinct_pos_roots_count": len(distinct_roots),
        "multiplicity_distribution": {str(k): v for k, v in sorted(mult_dist.items())},
        "PF_counts_distinct": dict(pf_counts_distinct),
        "PF_counts_weighted": dict(pf_counts_weighted),
        "group_counts_distinct": dict(group_counts_distinct),
        "group_counts_weighted": dict(group_counts_weighted),
        "height_counts_distinct": {str(k): v for k, v in sorted(height_counts_distinct.items())},
        "height_counts_weighted": {str(k): v for k, v in sorted(height_counts_weighted.items())},
        "storey_counts_distinct": {str(k): v for k, v in sorted(storey_counts_distinct.items())},
        "storey_counts_weighted": {str(k): v for k, v in sorted(storey_counts_weighted.items())},
        "q8_counts_distinct": dict(q8_counts_distinct),
        "q8_counts_weighted": dict(q8_counts_weighted),
        "wire_shape_distinct": dict(wire_shape_distinct),
        "wire_shape_weighted": dict(wire_shape_weighted),
        "min_determining_bit_subset_size": min_len,
        "minimal_determining_bit_subsets": minimal_determining_subsets,
        "cube_xor_rules": cube_xor_rules,
        "bit_flip_sensitivity": bit_flips_root,
        "T_half_sq_counts": {str(k): v for k, v in sorted(thalf_sq_counts.items())},
        "T_half_r_pair_counts": {str(k): v for k, v in sorted(thalf_r_pair_counts.items())},
        "T_half_decomp_sq_counts": {str(k): v for k, v in sorted(thalf_decomp_sq_counts.items())},
        "bip_cut": {
            "orient_1_9": list(bip_orient),
            "r_pos": list(bip_cut["r_pos"]),
            "t_half": list(bip_cut["t_half"]),
            "day_vec": list(bip_cut["day_vec"]),
            "th_sq": bip_cut["th_sq"],
            "th_r_pair": bip_cut["th_r_pair"],
        },
        "hub_cut": {
            "orient_1_9": list(hub_orient),
            "r_pos": list(hub_cut["r_pos"]),
            "t_half": list(hub_cut["t_half"]),
            "day_vec": list(hub_cut["day_vec"]),
            "th_sq": hub_cut["th_sq"],
            "th_r_pair": hub_cut["th_r_pair"],
        },
        "distinct_roots_table": root_details,
    }
    return part1_summary, cuts


# ===========================================================================
# PART 2: Spherical t-design audit (2k = 2, 4, 6)
# ===========================================================================
def run_part2(sm_data):
    RO = e8.ROOTS
    IDX = e8.INDEX
    SM_ROWS = sm_data["rows"]
    COPY = sm_data["COPY"]
    MEMBER = sm_data["member"]
    LAB = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]

    # Verify pair(u, v) == dot(to_wires(u), to_wires(v))
    W_ALL = {r: wires.to_wires(r) for r in RO}
    W2_ALL = {r: tuple(int(2 * x) for x in W_ALL[r]) for r in RO}
    for r in RO[:30]:
        for s in RO[:30]:
            assert sum(a * b for a, b in zip(W_ALL[r], W_ALL[s])) == F(e8.pair(r, s))

    # Subsets
    pos_120 = [r for r in RO if e8.height(r) > 0]
    pf_minus = [r for r in RO if r[5] % 2 != 0]
    pf_plus = [r for r in RO if r[5] % 2 == 0]
    copies = {f"C{i+1}": [r for r in RO if COPY.get(r) == LAB[i]] for i in range(4)}
    matter_64 = [r for i in range(1, 5) for r in copies[f"C{i}"]]
    mirror_64 = [e8.neg(r) for r in matter_64]
    quarks_set = {"u", "d", "u^c", "d^c"}
    leptons_set = {"nu", "e", "e^c", "nu^c"}
    quarks_48 = [r for r in matter_64 if MEMBER(r) in quarks_set]
    leptons_16 = [r for r in matter_64 if MEMBER(r) in leptons_set]

    assert len(pos_120) == 120
    assert len(pf_minus) == 128 and len(pf_plus) == 112
    assert len(matter_64) == 64 and len(mirror_64) == 64
    assert len(quarks_48) == 48 and len(leptons_16) == 16

    SUBSETS = [
        ("all_240", RO),
        ("pos_120", pos_120),
        ("PF_minus_128", pf_minus),
        ("PF_plus_112", pf_plus),
        ("matter_64", matter_64),
        ("mirror_64", mirror_64),
        ("C1_16", copies["C1"]),
        ("C2_16", copies["C2"]),
        ("C3_16", copies["C3"]),
        ("C4_16", copies["C4"]),
        ("quarks_48", quarks_48),
        ("leptons_16", leptons_16),
    ]

    # Spanning set of test vectors v in Q^8 (node coordinates)
    w_T3 = dual_vec(charges.weak)
    w_Y = dual_vec(charges.hyper_A)
    w_Q = dual_vec(charges.electric)
    w_Z = dual_vec(lambda v: (F(5) * charges.weak(v) - F(3) * charges.hyper_A(v)) / 8)
    w_BL = dual_vec(lambda v: F(charges.bl3(v), 3))
    w_HML = dual_vec(lambda v: F(v[5]) - F(2, 3) * F(v[3]))
    k_matter = tuple(F(x) for x in e8.add(e8.node(1), e8.node(4)))

    test_vecs = []
    for j in range(8):
        test_vecs.append((f"alpha_{j+1}", tuple(F(x) for x in e8.node(j))))
    test_vecs.append(("THETA", tuple(F(x) for x in e8.THETA)))
    test_vecs.append(("RHO", tuple(F(x) for x in e8.RHO)))
    test_vecs.append(("kMatter", k_matter))
    test_vecs.append(("w_T3", w_T3))
    test_vecs.append(("w_Y", w_Y))
    test_vecs.append(("w_Q", w_Q))
    test_vecs.append(("w_Z", w_Z))
    test_vecs.append(("w_BL", w_BL))
    test_vecs.append(("w_HML", w_HML))
    for k in range(8):
        ek_w = [F(1) if i == k else F(0) for i in range(8)]
        test_vecs.append((f"wire_e{k}", wires.from_wires(ek_w)))
    # Add representative PF=-1 root (electron in C1) and PF=+1 root
    test_vecs.append(("electron_C1", tuple(F(x) for x in copies["C1"][0])))
    rng = random.Random(1529)
    for idx_r in range(12):
        rv = tuple(F(rng.randint(-3, 3)) for _ in range(8))
        while e8.pair(rv, rv) == 0:
            rv = tuple(F(rng.randint(-3, 3)) for _ in range(8))
        test_vecs.append((f"rand_{idx_r}", rv))

    def pair_frac(u, v):
        return sum(u[i] * e8.CARTAN[i][j] * v[j] for i in range(8) for j in range(8))

    test_vecs_w = [(vname, wires.to_wires(v), pair_frac(v, v)) for vname, v in test_vecs]

    # 2A. Exact 2nd-moment matrix M^{(2)} in wire coordinates: M_ij = mean_{r in S} w_i(r) w_j(r)
    def exact_moment2_wire(roots):
        n = len(roots)
        M_int = [[0] * 8 for _ in range(8)]
        for r in roots:
            w2 = W2_ALL[r]
            for i in range(8):
                wi = w2[i]
                if wi == 0:
                    continue
                for j in range(i, 8):
                    M_int[i][j] += wi * w2[j]
        M = [[F(M_int[min(i, j)][max(i, j)], 4 * n) for j in range(8)] for i in range(8)]
        is_iso = all(M[i][j] == (F(1, 4) if i == j else F(0)) for i in range(8) for j in range(8))
        c_val = M[0][0]
        is_prop_I = all(M[i][j] == (c_val if i == j else F(0)) for i in range(8) for j in range(8))
        return {
            "is_isotropic_c2_quarter": is_iso,
            "is_proportional_to_I8": is_prop_I,
            "trace": fr(sum(M[i][i] for i in range(8))),
            "diag_wire": [fr(M[i][i]) for i in range(8)],
            "matrix_wire": [[fr(M[i][j]) for j in range(8)] for i in range(8)],
        }

    # 2B. Exact degree-4 polynomial in 8 wire coordinates: mean_{r in S} <v, r>^4
    MON4 = []
    MON4_MULT = []
    for a in range(8):
        for b in range(a, 8):
            for c in range(b, 8):
                for d in range(c, 8):
                    MON4.append((a, b, c, d))
                    counts = Counter((a, b, c, d))
                    denom = 1
                    for m in counts.values():
                        denom *= math.factorial(m)
                    MON4_MULT.append(24 // denom)
    assert len(MON4) == 330

    ISO4_UNIT = {}
    for idx_m, m in enumerate(MON4):
        if m[0] == m[1] == m[2] == m[3]:
            ISO4_UNIT[m] = F(1)
        elif m[0] == m[1] and m[2] == m[3] and m[1] != m[2]:
            ISO4_UNIT[m] = F(2)
        else:
            ISO4_UNIT[m] = F(0)

    def exact_poly4_wire(roots):
        n = len(roots)
        coeffs_int = [0] * len(MON4)
        for r in roots:
            w2 = W2_ALL[r]
            for idx_m, ((a, b, c, d), mult) in enumerate(zip(MON4, MON4_MULT)):
                coeffs_int[idx_m] += mult * w2[a] * w2[b] * w2[c] * w2[d]
        coeffs = [F(c, 16 * n) for c in coeffs_int]
        c_diag = coeffs[MON4.index((0, 0, 0, 0))]
        is_iso = all(coeffs[idx_m] == c_diag * ISO4_UNIT[m] for idx_m, m in enumerate(MON4))
        c_i4 = coeffs[MON4.index((0, 0, 0, 0))]
        c_i2j2 = coeffs[MON4.index((0, 0, 1, 1))]
        A_fit = c_i2j2 / 2
        B_fit = c_i4 - A_fit
        is_hyperoctahedral_fit = all(
            coeffs[idx_m] == (A_fit + B_fit if m[0] == m[1] == m[2] == m[3]
                              else (2 * A_fit if m[0] == m[1] and m[2] == m[3] else F(0)))
            for idx_m, m in enumerate(MON4)
        )
        return coeffs, {
            "is_isotropic_4design": is_iso,
            "c4_if_iso": fr(c_diag) if is_iso else None,
            "is_A_norm4_plus_B_sum_v4": is_hyperoctahedral_fit,
            "A_norm4": fr(A_fit) if is_hyperoctahedral_fit else None,
            "B_sum_v4": fr(B_fit) if is_hyperoctahedral_fit else None,
            "nonzero_monomial_count": sum(1 for c in coeffs if c != 0),
        }

    # 2C. Exact degree-6 polynomial on all_240 and pos_120 (1716 monomials) using pure int arithmetic
    MON6 = []
    MON6_MULT = []
    for m in itertools.combinations_with_replacement(range(8), 6):
        MON6.append(m)
        counts = Counter(m)
        denom = 1
        for cnt_m in counts.values():
            denom *= math.factorial(cnt_m)
        MON6_MULT.append(720 // denom)
    assert len(MON6) == 1716

    def exact_poly6_is_iso(roots):
        n = len(roots)
        coeffs_int = [0] * len(MON6)
        for r in roots:
            w2 = W2_ALL[r]
            for idx_m, ((a, b, c, d, e, f), mult) in enumerate(zip(MON6, MON6_MULT)):
                coeffs_int[idx_m] += mult * w2[a] * w2[b] * w2[c] * w2[d] * w2[e] * w2[f]
        coeffs = [F(c, 64 * n) for c in coeffs_int]
        c6 = coeffs[MON6.index((0, 0, 0, 0, 0, 0))]
        ok = True
        for idx_m, m in enumerate(MON6):
            cnt_m = Counter(m)
            if any(v % 2 != 0 for v in cnt_m.values()):
                target = F(0)
            else:
                denom = 1
                for v in cnt_m.values():
                    denom *= math.factorial(v // 2)
                target = c6 * (6 // denom)
            if coeffs[idx_m] != target:
                ok = False
                break
        return ok, fr(c6) if ok else None

    # Compute exact moment audits on subsets
    subset_audits = {}
    poly4_by_subset = {}
    for name, roots in SUBSETS:
        m2 = exact_moment2_wire(roots)
        coeffs4, p4_info = exact_poly4_wire(roots)
        poly4_by_subset[name] = coeffs4
        # Precompute <v, r> for all test vectors on this subset
        dots_by_vec = {}
        for vname, vw, nv2 in test_vecs_w:
            dots_by_vec[vname] = [
                (vw[0] * w2[0] + vw[1] * w2[1] + vw[2] * w2[2] + vw[3] * w2[3]
                 + vw[4] * w2[4] + vw[5] * w2[5] + vw[6] * w2[6] + vw[7] * w2[7]) / 2
                for r in roots for w2 in (W2_ALL[r],)
            ]
        k_sets = {}
        for k_pow in (1, 2, 3, 4):
            if k_pow == 4 and name not in ("all_240", "pos_120", "PF_minus_128", "PF_plus_112"):
                continue
            vals = set()
            by_name = {}
            for vname, _, nv2 in test_vecs_w:
                num = sum((d ** (2 * k_pow) for d in dots_by_vec[vname]), F(0))
                ratio = num / (len(roots) * (nv2 ** k_pow))
                vals.add(ratio)
                by_name[vname] = fr(ratio)
            k_sets[f"2k={2*k_pow}"] = {
                "distinct_ratio_count": len(vals),
                "min_ratio": fr(min(vals)),
                "max_ratio": fr(max(vals)),
                "sample_ratios": {vn: by_name[vn] for vn in ("alpha_1", "alpha_6", "THETA", "kMatter", "w_T3", "w_Y", "w_Q", "w_Z", "wire_e0", "electron_C1")},
            }
        subset_audits[name] = {
            "size": len(roots),
            "moment2_exact": m2,
            "moment4_exact": p4_info,
            "test_vector_moments": k_sets,
        }

    iso6_240, c6_240 = exact_poly6_is_iso(RO)
    iso6_120, c6_120 = exact_poly6_is_iso(pos_120)
    assert iso6_240 and iso6_120 and c6_240 == c6_120 == "1/8"

    # Compute Delta_4(v) = mean_{PF=-1} <v,r>^4 - mean_{PF=+1} <v,r>^4
    c4_m = poly4_by_subset["PF_minus_128"]
    c4_p = poly4_by_subset["PF_plus_112"]
    delta4_coeffs = [a - b for a, b in zip(c4_m, c4_p)]
    d4_i4 = delta4_coeffs[MON4.index((0, 0, 0, 0))]
    d4_i2j2 = delta4_coeffs[MON4.index((0, 0, 1, 1))]
    A_d4 = d4_i2j2 / 2
    B_d4 = d4_i4 - A_d4
    is_exact_d4_formula = all(
        delta4_coeffs[idx_m] == (A_d4 + B_d4 if m[0] == m[1] == m[2] == m[3]
                                 else (2 * A_d4 if m[0] == m[1] and m[2] == m[3] else F(0)))
        for idx_m, m in enumerate(MON4)
    )
    delta4_nonzero_monomials = [
        {"mon": list(m), "coeff": fr(c)}
        for m, c in zip(MON4, delta4_coeffs) if c != 0
    ]

    # Exact SOS decomposition of Delta_4(x, y) in wire coordinates x = v[0..3], y = v[4..7]:
    # Delta_4(x, y) = (3/224) ||v||^4 + (15/112) ||x||^2 ||y||^2
    #   - (15/56) * ((x0*x1 - x2*x3)^2 + (x0*x2 - x1*x3)^2 + (x0*x3 - x1*x2)^2
    #                + (y4*y5 - y6*y7)^2 + (y4*y6 - y5*y7)^2 + (y4*y7 - y5*y6)^2)
    sos_ok = True
    for idx_m, m in enumerate(MON4):
        c_act = delta4_coeffs[idx_m]
        a, b, c, d = m
        in_x = sum(1 for t in m if t < 4)
        if a == b == c == d:
            c_exp = F(3, 224)
        elif a == b and c == d and b != c:
            if in_x in (0, 4):
                # 6/224 - 15/56 = 3/112 - 30/112 = -27/112
                c_exp = F(-27, 112)
            else:
                # 6/224 + 15/112 = 3/112 + 15/112 = 18/112 = 9/56
                c_exp = F(9, 56)
        elif m in ((0, 1, 2, 3), (4, 5, 6, 7)):
            # -15/56 * (-6) = 90/56 = 45/28
            c_exp = F(45, 28)
        else:
            c_exp = F(0)
        if c_act != c_exp:
            sos_ok = False
            break
    assert sos_ok

    delta4_on_vecs = {}
    for vname, vw, nv2 in test_vecs_w:
        m_val = sum((((vw[0]*w2[0]+vw[1]*w2[1]+vw[2]*w2[2]+vw[3]*w2[3]+vw[4]*w2[4]+vw[5]*w2[5]+vw[6]*w2[6]+vw[7]*w2[7]) / 2) ** 4
                     for r in pf_minus for w2 in (W2_ALL[r],)), F(0)) / (128 * nv2 * nv2)
        p_val = sum((((vw[0]*w2[0]+vw[1]*w2[1]+vw[2]*w2[2]+vw[3]*w2[3]+vw[4]*w2[4]+vw[5]*w2[5]+vw[6]*w2[6]+vw[7]*w2[7]) / 2) ** 4
                     for r in pf_plus for w2 in (W2_ALL[r],)), F(0)) / (112 * nv2 * nv2)
        diff = m_val - p_val
        delta4_on_vecs[vname] = {"delta4_norm": fr(diff), "abs": float(abs(diff))}

    # Also evaluate Delta_4(r) / ||r||^4 on ALL 240 E8 roots (note: sum(w2r * w2s) = 4 <r, s>, so 4^4 = 256)
    d4_roots_pfm = Counter()
    d4_roots_pfp = Counter()
    for r in RO:
        w2r = W2_ALL[r]
        m_val = F(sum((sum(w2r[i] * W2_ALL[s][i] for i in range(8))) ** 4 for s in pf_minus), 256 * 128 * 4)
        p_val = F(sum((sum(w2r[i] * W2_ALL[s][i] for i in range(8))) ** 4 for s in pf_plus), 256 * 112 * 4)
        diff = m_val - p_val
        if r[5] % 2 != 0:
            d4_roots_pfm[fr(diff)] += 1
        else:
            d4_roots_pfp[fr(diff)] += 1

    # Numerical float search (gradient ascent/descent on S^7) to locate global extrema of Delta_4(v)/||v||^4
    delta4_flt = [(m, float(c)) for m, c in zip(MON4, delta4_coeffs) if c != 0]

    def eval_d4_grad_flt(v):
        val = 0.0
        g = [0.0] * 8
        for (a, b, c, d), coef in delta4_flt:
            val += coef * v[a] * v[b] * v[c] * v[d]
            g[a] += coef * v[b] * v[c] * v[d]
            g[b] += coef * v[a] * v[c] * v[d]
            g[c] += coef * v[a] * v[b] * v[d]
            g[d] += coef * v[a] * v[b] * v[c]
        return val, g

    best_max = (-1e9, None)
    best_min = (1e9, None)
    rng_opt = random.Random(42)
    for sign_obj in (1.0, -1.0):
        for _ in range(30):
            v = [rng_opt.gauss(0.0, 1.0) for _ in range(8)]
            nrm = math.sqrt(sum(x * x for x in v))
            v = [x / nrm for x in v]
            for step in range(250):
                val, g = eval_d4_grad_flt(v)
                lr = 0.25 if step < 80 else (0.05 if step < 160 else 0.01)
                v = [x + sign_obj * lr * gi for x, gi in zip(v, g)]
                nrm = math.sqrt(sum(x * x for x in v))
                v = [x / nrm for x in v]
            val, _ = eval_d4_grad_flt(v)
            if val > best_max[0]:
                best_max = (val, [round(x, 6) for x in v])
            if val < best_min[0]:
                best_min = (val, [round(x, 6) for x in v])

    part2_summary = {
        "exact_poly6_240": {"is_isotropic_6design": iso6_240, "c6": c6_240},
        "exact_poly6_120": {"is_isotropic_6design": iso6_120, "c6": c6_120},
        "delta4_exact_wire_formula": {
            "is_exact_A_norm4_plus_B_sum_v4": is_exact_d4_formula,
            "exact_SOS_identity_verified": sos_ok,
            "nonzero_monomial_count": len(delta4_nonzero_monomials),
            "nonzero_monomials": delta4_nonzero_monomials,
            "float_global_max_over_norm4": round(best_max[0], 10),
            "float_global_max_wire_vec": best_max[1],
            "float_global_min_over_norm4": round(best_min[0], 10),
            "float_global_min_wire_vec": best_min[1],
        },
        "delta4_on_all_240_roots": {"PF_minus_128": dict(d4_roots_pfm), "PF_plus_112": dict(d4_roots_pfp)},
        "delta4_on_test_vectors": {k: v["delta4_norm"] for k, v in delta4_on_vecs.items()},
        "subsets": subset_audits,
    }
    return part2_summary


# ===========================================================================
# PART 3: 16D lift J(o) = U_W9(o)^{15} across ALL 256 cuts
# ===========================================================================
def run_part3(cuts):
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]

    from sims.run1512.run import sp_to_mat
    coset_mats_q2 = {c: q2_mat_from_int(sp_to_mat(rho_B_q_coset[c])) for c in cosets}
    coset_key_map = {}
    for c in cosets:
        M = coset_mats_q2[c]
        coset_key_map[tuple(x for row in M for x in row)] = (1, c)
        M_neg = q2_mat_neg(M)
        coset_key_map[tuple(x for row in M_neg for x in row)] = (-1, c)

    def identify_in_2_1_8(M_q2):
        return coset_key_map.get(tuple(x for row in M_q2 for x in row), None)

    coset_nz = {
        c: [(r, col, M[r][col][0]) for r in range(16) for col in range(16) if not (M[r][col][0] == 0 and M[r][col][1] == 0)]
        for c, M in coset_mats_q2.items()
    }
    simple_c_list = [tuple(1 if k == i else 0 for k in range(8)) for i in range(8)]

    def conj_action_on_f2_8(M_q2):
        # Compute M * C * M^T using sparse C (16 entries +-1) and M^T
        cols = []
        signs = []
        for c_i in simple_c_list:
            # MC has MC[a][col] = sgn * M[a][r] for (r, col, sgn) in coset_nz[c_i]
            MC = [[None] * 16 for _ in range(16)]
            for r, col, sgn in coset_nz[c_i]:
                if sgn == 1:
                    for a in range(16):
                        MC[a][col] = M_q2[a][r]
                else:
                    for a in range(16):
                        x = M_q2[a][r]
                        MC[a][col] = (-x[0], -x[1])
            conj = q2_mat_mul(MC, q2_mat_T(M_q2))
            res = identify_in_2_1_8(conj)
            assert res is not None
            signs.append(res[0])
            cols.append(coset_to_int(res[1]))
        return tuple(cols), signs

    def op_rank_only(M16, dA, dB):
        Op = []
        for a1 in range(dA):
            for a2 in range(dA):
                row = []
                for b1 in range(dB):
                    for b2 in range(dB):
                        row.append(M16[a1 * dB + b1][a2 * dB + b2])
                Op.append(row)
        return qc_rank(Op)

    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    UT_dy = [_dyadic_from_q2(q2_mat_T(M)) for M in U_exact]
    EDGES9_1BASED = e8.EDGES + [(8, 9)]

    # Start BFS from bip_orient
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    ord_bip = topo_orders_for_orient(bip_orient)
    J_bip_dy = dyadic_pow(eval_U_word_dyadic(U_dy, ord_bip), 15)

    J_dy_by_orient = {bip_orient: J_bip_dy}
    q = deque([bip_orient])
    while q:
        cur_o = q.popleft()
        J_cur = J_dy_by_orient[cur_o]
        indeg = {n: 0 for n in range(1, 10)}
        outdeg = {n: 0 for n in range(1, 10)}
        inc_edges = defaultdict(list)
        for idx_e, ((a, b), bit) in enumerate(zip(EDGES9_1BASED, cur_o)):
            u, w = (a, b) if bit == 1 else (b, a)
            outdeg[u] += 1
            indeg[w] += 1
            inc_edges[u].append(idx_e)
            inc_edges[w].append(idx_e)
        for node in range(1, 10):
            if indeg[node] == 0 or outdeg[node] == 0:
                nxt_o = list(cur_o)
                for e_idx in inc_edges[node]:
                    nxt_o[e_idx] ^= 1
                nxt_o = tuple(nxt_o)
                if nxt_o not in J_dy_by_orient:
                    if indeg[node] == 0:
                        J_nxt = _dyadic_mul(U_dy[node - 1], _dyadic_mul(J_cur, UT_dy[node - 1]))
                    else:
                        J_nxt = _dyadic_mul(UT_dy[node - 1], _dyadic_mul(J_cur, U_dy[node - 1]))
                    J_dy_by_orient[nxt_o] = J_nxt
                    q.append(nxt_o)

    assert len(J_dy_by_orient) == 256

    def q2_key(M_q2):
        return tuple(x for row in M_q2 for x in row)

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    # Group cuts by canonical Q(sqrt(2)) matrix J(o)
    cut_by_orient = {c["orient"]: c for c in cuts}
    J_q2_by_key = {}
    key_to_orients = defaultdict(list)
    orient_to_Jkey = {}
    for o, J_dy in J_dy_by_orient.items():
        J_q2 = dyadic_to_q2_mat(J_dy)
        k = q2_key(J_q2)
        J_q2_by_key[k] = J_q2
        key_to_orients[k].append(o)
        orient_to_Jkey[o] = k

    # Cross-check dyadic_pow(eval_U_word_dyadic(U_dy, topo), 15) on one cut per distinct J(o)
    for k, orients_list in key_to_orients.items():
        o_rep = orients_list[0]
        ord_rep = topo_orders_for_orient(o_rep)
        J_direct = dyadic_to_q2_mat(dyadic_pow(eval_U_word_dyadic(U_dy, ord_rep), 15))
        assert J_direct == J_q2_by_key[k]

    I16_q2 = q2_mat_eye(16)
    distinct_J_info = []
    pm_classes = set()
    seen_pauli_profiles = set()
    bip_Jkey = orient_to_Jkey[bip_orient]
    hub_Jkey = orient_to_Jkey[(0, 0, 1, 1, 1, 1, 1, 1)]

    for idx_j, (k, J_q2) in enumerate(sorted(J_q2_by_key.items(), key=lambda kv: str(key_to_orients[kv[0]][0]))):
        orients_list = key_to_orients[k]
        assert q2_mat_T(J_q2) == J_q2
        if idx_j < 8 or k in (bip_Jkey, hub_Jkey):
            assert q2_mat_mul(J_q2, J_q2) == I16_q2
            assert q2_mat_det(J_q2) == Q2_ONE
        tr_j = q2_mat_trace(J_q2)

        k_neg = q2_key(q2_mat_neg(J_q2))
        has_neg_partner = k_neg in J_q2_by_key
        pm_classes.add(min(k, k_neg))

        wJ_cols, _ = conj_action_on_f2_8(J_q2)
        roots_in_class = set()
        for o in orients_list:
            M_e8 = cut_by_orient[o]["W9_15"]
            M_mod2 = tuple(sum(((M_e8[r][c] % 2) << r) for r in range(8)) for c in range(8))
            assert M_mod2 == wJ_cols
            roots_in_class.add(cut_by_orient[o]["r_pos"])
        assert len(roots_in_class) == 1
        r_pos = next(iter(roots_in_class))

        J_tb = to_tb(J_q2)
        Vpp = [row[:8] for row in J_tb[:8]]
        Vpm = [row[8:] for row in J_tb[:8]]
        Vmp = [row[:8] for row in J_tb[8:]]
        Vmm = [row[8:] for row in J_tb[8:]]
        preserves_PF = all(qc_is_zero(x) for r in Vpm for x in r) and all(qc_is_zero(x) for r in Vmp for x in r)
        vp_eq_vm = (Vpp == Vmm)
        vp_eq_neg_vm = (Vpp == [[(-x[0], -x[1], -x[2], -x[3]) for x in r] for r in Vmm])

        op_PFD5_A3 = op_rank_only(J_tb, 8, 2)
        op_D5_PFA3 = op_rank_only(permute_tensor_factors_2_4_2_to_4_4(J_tb), 4, 4)
        op_PF_D5A3 = op_rank_only(J_tb, 2, 8)

        max_r_PF = 0
        max_r_A3 = 0
        max_r_D5 = 0
        max_r_D50 = 0
        max_r_D51 = 0
        tb3_s0_count = 0
        q4_s0_count = 0

        for col_idx in range(16):
            col = [J_tb[r][col_idx] for r in range(16)]
            r_pf = qc_rank([[col[a * 8 + b] for b in range(8)] for a in range(2)])
            r_a3 = qc_rank([[col[a * 2 + b] for b in range(2)] for a in range(8)])
            col_perm = permute_vec_2_4_2_to_4_4(col)
            r_d5 = qc_rank([[col_perm[a * 4 + b] for b in range(4)] for a in range(4)])

            r_d50 = qc_rank([[col[8 * q0 + 4 * q1 + 2 * q2 + q3]
                              for q0 in range(2) for q2 in range(2) for q3 in range(2)]
                             for q1 in range(2)])
            r_d51 = qc_rank([[col[8 * q0 + 4 * q1 + 2 * q2 + q3]
                              for q0 in range(2) for q1 in range(2) for q3 in range(2)]
                             for q2 in range(2)])

            max_r_PF = max(max_r_PF, r_pf)
            max_r_A3 = max(max_r_A3, r_a3)
            max_r_D5 = max(max_r_D5, r_d5)
            max_r_D50 = max(max_r_D50, r_d50)
            max_r_D51 = max(max_r_D51, r_d51)

            if r_pf == 1 and r_d5 == 1 and r_a3 == 1:
                tb3_s0_count += 1
                if r_d50 == 1 and r_d51 == 1:
                    q4_s0_count += 1

        prof_key = (preserves_PF, op_PFD5_A3, op_D5_PFA3, op_PF_D5A3, tb3_s0_count, q4_s0_count)
        pauli_4q = None
        pauli_4q_len = None
        if prof_key not in seen_pauli_profiles or k in (bip_Jkey, hub_Jkey):
            seen_pauli_profiles.add(prof_key)
            p4 = {pk: qc_str(pv) for pk, pv in pauli_expand_qc(J_tb, 4).items()}
            pauli_4q_len = len(p4)
            pauli_4q = p4 if len(p4) <= 12 else f"({len(p4)} terms)"

        distinct_J_info.append({
            "j_idx": idx_j,
            "cut_count": len(orients_list),
            "sample_orient": list(orients_list[0]),
            "r_pos": list(r_pos),
            "r_PF": -1 if (r_pos[5] % 2 != 0) else 1,
            "trace_J": q2_str(tr_j),
            "has_neg_J_among_cuts": has_neg_partner,
            "preserves_PF": preserves_PF,
            "Vplus_eq_Vminus": vp_eq_vm,
            "Vplus_eq_neg_Vminus": vp_eq_neg_vm,
            "op_ranks": {
                "PFD5_A3": op_PFD5_A3,
                "D5_PFA3": op_D5_PFA3,
                "PF_D5A3": op_PF_D5A3,
            },
            "all_16_TB3_S0": (tb3_s0_count == 16),
            "tb3_S0_count": tb3_s0_count,
            "all_16_4q_S0": (q4_s0_count == 16),
            "q4_S0_count": q4_s0_count,
            "max_state_ranks": {
                "PF": max_r_PF,
                "D5": max_r_D5,
                "A3": max_r_A3,
                "D5_0": max_r_D50,
                "D5_1": max_r_D51,
            },
            "pauli_4q_len": pauli_4q_len,
            "pauli_4q": pauli_4q,
        })

    # Aggregate statistics across distinct J(o) and across all 256 cuts
    by_profile_J = Counter()
    by_profile_cuts = Counter()
    by_op_ranks_J = Counter()
    by_op_ranks_cuts = Counter()
    cuts_all16_tb3_S0 = 0
    cuts_all16_4q_S0 = 0
    J_all16_tb3_S0 = 0
    J_all16_4q_S0 = 0
    j_per_root = defaultdict(list)

    for info in distinct_J_info:
        prof = (
            info["preserves_PF"],
            info["op_ranks"]["PFD5_A3"],
            info["op_ranks"]["D5_PFA3"],
            info["op_ranks"]["PF_D5A3"],
            info["all_16_TB3_S0"],
            info["tb3_S0_count"],
            info["all_16_4q_S0"],
            info["q4_S0_count"],
        )
        by_profile_J[str(prof)] += 1
        by_profile_cuts[str(prof)] += info["cut_count"]
        op_key = f"({info['op_ranks']['PFD5_A3']}, {info['op_ranks']['D5_PFA3']}, {info['op_ranks']['PF_D5A3']})"
        by_op_ranks_J[op_key] += 1
        by_op_ranks_cuts[op_key] += info["cut_count"]
        if info["all_16_TB3_S0"]:
            J_all16_tb3_S0 += 1
            cuts_all16_tb3_S0 += info["cut_count"]
        if info["all_16_4q_S0"]:
            J_all16_4q_S0 += 1
            cuts_all16_4q_S0 += info["cut_count"]
        j_per_root[tuple(info["r_pos"])].append(info["j_idx"])

    j_per_root_dist = Counter(len(v) for v in j_per_root.values())
    cut_mult_per_J_dist = Counter(info["cut_count"] for info in distinct_J_info)

    info_by_Jkey = {orient_to_Jkey[tuple(info["sample_orient"])]: info for info in distinct_J_info}
    orients_list_all = [c["orient"] for c in cuts]

    def find_bit_xor_bool(target_fn):
        matches = []
        for mask in range(1, 256):
            for const in (0, 1):
                if all(((sum(o[k] for k in range(8) if (mask >> k) & 1) + const) & 1) == target_fn(o) for o in orients_list_all):
                    matches.append({"bits": [k for k in range(8) if (mask >> k) & 1], "const": const})
        return matches

    def min_det_subset_bool(target_fn):
        for rlen in range(1, 9):
            subs = []
            for bits in itertools.combinations(range(8), rlen):
                mp = defaultdict(set)
                ok = True
                for o in orients_list_all:
                    key = tuple(o[k] for k in bits)
                    mp[key].add(target_fn(o))
                    if len(mp[key]) > 1:
                        ok = False
                        break
                if ok:
                    subs.append(list(bits))
            if subs:
                return {"min_size": rlen, "subsets": subs}
        return {"min_size": 8, "subsets": [list(range(8))]}

    tb_s0_xor = find_bit_xor_bool(lambda o: 1 if info_by_Jkey[orient_to_Jkey[o]]["all_16_TB3_S0"] else 0)
    tb_s0_det = min_det_subset_bool(lambda o: info_by_Jkey[orient_to_Jkey[o]]["all_16_TB3_S0"])
    pf_rank2_xor = find_bit_xor_bool(lambda o: 1 if info_by_Jkey[orient_to_Jkey[o]]["op_ranks"]["PF_D5A3"] == 2 else 0)
    pf_rank2_det = min_det_subset_bool(lambda o: info_by_Jkey[orient_to_Jkey[o]]["op_ranks"]["PF_D5A3"])

    bip_Jkey = orient_to_Jkey[bip_orient]
    hub_Jkey = orient_to_Jkey[(0, 0, 1, 1, 1, 1, 1, 1)]
    bip_info = info_by_Jkey[bip_Jkey]
    hub_info = info_by_Jkey[hub_Jkey]

    return {
        "total_cuts": 256,
        "distinct_J_count": len(distinct_J_info),
        "distinct_pm_J_classes": len(pm_classes),
        "distinct_roots_count": len(j_per_root),
        "J_per_root_distribution": {str(k): v for k, v in sorted(j_per_root_dist.items())},
        "cuts_per_J_distribution": {str(k): v for k, v in sorted(cut_mult_per_J_dist.items())},
        "J_all16_TB3_S0_count": J_all16_tb3_S0,
        "cuts_all16_TB3_S0_count": cuts_all16_tb3_S0,
        "J_all16_4q_S0_count": J_all16_4q_S0,
        "cuts_all16_4q_S0_count": cuts_all16_4q_S0,
        "op_ranks_PFD5A3_D5PFA3_PFD5A3_over_J": dict(by_op_ranks_J),
        "op_ranks_PFD5A3_D5PFA3_PFD5A3_over_cuts": dict(by_op_ranks_cuts),
        "profile_over_J": dict(by_profile_J),
        "profile_over_cuts": dict(by_profile_cuts),
        "TB3_S0_bit_xor_rules": tb_s0_xor,
        "TB3_S0_min_det_bits": tb_s0_det,
        "PF_rank2_bit_xor_rules": pf_rank2_xor,
        "PF_rank2_min_det_bits": pf_rank2_det,
        "bip_J_info": bip_info,
        "hub_J_info": hub_info,
        "distinct_J_list": distinct_J_info,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    sm_data = standard_model.build()

    p1, cuts = run_part1(sm_data)
    t1 = time.time()
    print(f"[t={t1 - t0:.2f}s] Part 1 complete: {p1['distinct_pos_roots_count']} distinct roots, "
          f"all_refl={p1['all_256_are_single_E8_reflections']}, dayVec_orth={p1['all_256_dayVec_orthogonal_to_r']}", flush=True)

    p2 = run_part2(sm_data)
    t2 = time.time()
    print(f"[t={t2 - t0:.2f}s] Part 2 complete: 6-design={p2['exact_poly6_240']}, "
          f"Delta4 mons={p2['delta4_exact_wire_formula']['nonzero_monomial_count']}, "
          f"min={p2['delta4_exact_wire_formula']['float_global_min_over_norm4']}, "
          f"max={p2['delta4_exact_wire_formula']['float_global_max_over_norm4']}", flush=True)

    p3 = run_part3(cuts)
    t3 = time.time()
    print(f"[t={t3 - t0:.2f}s] Part 3 complete: distinct_J={p3['distinct_J_count']}, "
          f"cuts_TB3_S0={p3['cuts_all16_TB3_S0_count']}/256, cuts_4q_S0={p3['cuts_all16_4q_S0_count']}/256", flush=True)

    results = {
        "runtime_seconds": round(t3 - t0, 3),
        "part1_256_halfday_reflections": p1,
        "part2_spherical_t_designs": p2,
        "part3_16d_J_lifts": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print("\n=== PART 1 SUMMARY ===")
    print("  all_256_are_single_E8_reflections:", p1["all_256_are_single_E8_reflections"])
    print("  all_256_dayVec_orthogonal_to_r:", p1["all_256_dayVec_orthogonal_to_r"])
    print("  distinct_pos_roots_count:", p1["distinct_pos_roots_count"])
    print("  multiplicity_distribution:", p1["multiplicity_distribution"])
    print("  PF_counts_distinct:", p1["PF_counts_distinct"], "| PF_counts_weighted:", p1["PF_counts_weighted"])
    print("  group_counts_distinct:", p1["group_counts_distinct"], "| weighted:", p1["group_counts_weighted"])
    print("  height_counts_distinct:", p1["height_counts_distinct"])
    print("  q8_counts_distinct:", p1["q8_counts_distinct"], "| weighted:", p1["q8_counts_weighted"])
    print("  wire_shape_distinct:", p1["wire_shape_distinct"], "| weighted:", p1["wire_shape_weighted"])
    print("  min_determining_bit_subset_size:", p1["min_determining_bit_subset_size"])
    print("  minimal_determining_bit_subsets:", p1["minimal_determining_bit_subsets"])
    print("  cube_xor_rules:", p1["cube_xor_rules"])
    print("  bit_flip_sensitivity:", p1["bit_flip_sensitivity"])
    print("  T_half_sq_counts:", p1["T_half_sq_counts"])
    print("  T_half_r_pair_counts:", p1["T_half_r_pair_counts"])
    print("  T_half_decomp_sq_counts:", p1["T_half_decomp_sq_counts"])
    print("  bip_cut:", p1["bip_cut"])
    print("  hub_cut:", p1["hub_cut"])

    print("\n=== PART 2 SUMMARY ===")
    print("  poly6_240:", p2["exact_poly6_240"], "| poly6_120:", p2["exact_poly6_120"])
    print("  delta4_exact_wire_formula:", p2["delta4_exact_wire_formula"])
    print("  delta4_on_all_240_roots:", p2["delta4_on_all_240_roots"])
    print("  delta4_kMatter:", p2["delta4_on_test_vectors"]["kMatter"],
          "| wire_e0:", p2["delta4_on_test_vectors"]["wire_e0"],
          "| electron_C1:", p2["delta4_on_test_vectors"]["electron_C1"])
    for sname, sinfo in p2["subsets"].items():
        print(f"  [{sname:12s}] n={sinfo['size']:3d} | 2des={sinfo['moment2_exact']['is_isotropic_c2_quarter']} "
              f"propI={sinfo['moment2_exact']['is_proportional_to_I8']} | "
              f"4des={sinfo['moment4_exact']['is_isotropic_4design']} "
              f"c4={sinfo['moment4_exact']['c4_if_iso']} "
              f"AB_fit={sinfo['moment4_exact']['is_A_norm4_plus_B_sum_v4']} "
              f"({sinfo['moment4_exact']['A_norm4']}, {sinfo['moment4_exact']['B_sum_v4']})")

    print("\n=== PART 3 SUMMARY ===")
    print("  distinct_J_count:", p3["distinct_J_count"], "| distinct_pm_J_classes:", p3["distinct_pm_J_classes"])
    print("  J_per_root_distribution:", p3["J_per_root_distribution"])
    print("  cuts_per_J_distribution:", p3["cuts_per_J_distribution"])
    print("  J_all16_TB3_S0_count:", p3["J_all16_TB3_S0_count"], "| cuts:", p3["cuts_all16_TB3_S0_count"])
    print("  J_all16_4q_S0_count:", p3["J_all16_4q_S0_count"], "| cuts:", p3["cuts_all16_4q_S0_count"])
    print("  op_ranks over J:", p3["op_ranks_PFD5A3_D5PFA3_PFD5A3_over_J"])
    print("  op_ranks over cuts:", p3["op_ranks_PFD5A3_D5PFA3_PFD5A3_over_cuts"])
    print("  profile over J:", p3["profile_over_J"])
    print("  profile over cuts:", p3["profile_over_cuts"])
    print("  TB3_S0_bit_xor_rules:", p3["TB3_S0_bit_xor_rules"])
    print("  TB3_S0_min_det_bits:", p3["TB3_S0_min_det_bits"])
    print("  PF_rank2_bit_xor_rules:", p3["PF_rank2_bit_xor_rules"])
    print("  PF_rank2_min_det_bits:", p3["PF_rank2_min_det_bits"])


if __name__ == "__main__":
    main()
