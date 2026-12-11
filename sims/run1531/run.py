"""Run 1531:
1. Exact relation dayVec(o) + r(o) = 2 * T_half(o) across all 256 EDGES9 cuts,
   mod-2 congruence, and distinguishing the 8 half-day weakpair roots among all 24.
2. Exact action of the 8 half-day weakpair reflections s_{r(a,b,c)} on the 64 matter
   roots (C1..C4) and 64 mirror roots (-C1..-C4) (SM/Yukawa words: shape, not a result).
3. 16D J(o) = U_W9(o)^{15} 4-qubit Pauli decomposition and exact entanglement spectra
   across all 4 quadrants and all 111 distinct J(o) matrices.

Clean crystal only: tower/ and sims/run1512, run1516, run1519, run1523, run1526, run1529.
Pure Python 3.9 stdlib only.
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

from tower import charges, e8, standard_model, wires
from sims.run1512.run import (
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    pair_mod2,
    q2_mat_det,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_T,
    q2_str,
    sp_to_mat,
)
from sims.run1519.run import (
    QC_ONE,
    QC_ZERO,
    build_U1_to_U9,
    build_tensor_basis_D5_x_A3,
    dyadic_pow,
    dyadic_to_q2_mat,
    eval_U_word_dyadic,
    permute_tensor_factors_2_4_2_to_4_4,
    permute_vec_2_4_2_to_4_4,
    qc_add,
    qc_conj,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_from_q2,
    qc_mat_trace,
    qc_mul,
    qc_rank,
    qc_str,
    qc_sub,
    qc_to_q2,
    topo_orders_for_orient,
)
from sims.run1523.run import fast_state_entanglement, qc_mat_mul
from sims.run1526.run import (
    coset_to_int,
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


def q_e8(v):
    """Exact quadratic form q(v) = (1/2) pair_8(v, v) mod 2 on Q(E8)."""
    s = sum(v[i] * v[i] for i in range(8))
    for i, j in e8.EDGES:
        s -= v[i - 1] * v[j - 1]
    return s % 2


def z_gut_form(v):
    return (F(5) * charges.weak(v) - F(3) * charges.hyper_A(v)) / 8


def bl_form(v):
    return F(charges.bl3(v), 3)


def hml_form(v):
    return F(v[5]) - F(2, 3) * F(v[3])


def root_charges(v):
    c1, c2 = charges.colour(v)
    T3 = charges.weak(v)
    Y = charges.hyper_A(v)
    Q = charges.electric(v)
    Z = z_gut_form(v)
    BL = bl_form(v)
    HML = hml_form(v)
    return {
        "c": (int(c1), int(c2)),
        "T3": T3,
        "Y": Y,
        "Q": Q,
        "Z_GUT": Z,
        "B_minus_L": BL,
        "HML": HML,
    }


# ===========================================================================
# PART 1: dayVec(o) + r(o) = 2 * T_half(o) across all 256 cuts + all 24 weakpair roots
# ===========================================================================
def run_part1(sm_data):
    RO = e8.ROOTS
    IDX = e8.INDEX
    POS_ROOTS = [r for r in RO if e8.height(r) > 0]

    refl_to_pos = {}
    for r in POS_ROOTS:
        Mr = e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))
        refl_to_pos[mat_key(Mr)] = r

    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]

    def reflect9_1based(j, v):
        if j <= 8:
            return e8.mirror_node(j - 1, v)
        return e8.add(e8.mirror_root(e8.THETA, v), e8.THETA)

    cuts = []
    exact_identity_count = 0
    mod2_congruence_count = 0
    q8_dayvec_30_count = 0
    q8_thalf_8_count = 0
    pair_thalf_r_1_count = 0
    q_e8_dayvec_1_count = 0
    q_e8_thalf_0_count = 0

    quadrant_charge_stats = Counter()
    hml_stats = Counter()

    for orient in itertools.product((0, 1), repeat=8):
        ord_1 = topo_orders_for_orient(orient)
        W9 = mat_eye(8)
        for j in ord_1:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow_int(W9, 15)
        r_pos = refl_to_pos[mat_key(W9_15)]

        v = (0,) * 8
        for _ in range(15):
            for j in ord_1:
                v = reflect9_1based(j, v)
        t_half = tuple(v)
        for _ in range(15):
            for j in ord_1:
                v = reflect9_1based(j, v)
        day_vec = tuple(v)

        lhs = tuple(a + b for a, b in zip(day_vec, r_pos))
        rhs = tuple(2 * x for x in t_half)
        if lhs == rhs:
            exact_identity_count += 1
        if tuple(a % 2 for a in day_vec) == tuple(b % 2 for b in r_pos):
            mod2_congruence_count += 1

        q8_day = e8.pair(day_vec, day_vec)
        q8_th = e8.pair(t_half, t_half)
        p_th_r = e8.pair(t_half, r_pos)
        q8_formula = 4 * q8_th - 4 * p_th_r + e8.pair(r_pos, r_pos)
        assert q8_day == q8_formula

        if q8_day == 30:
            q8_dayvec_30_count += 1
        if q8_th == 8:
            q8_thalf_8_count += 1
        if p_th_r == 1:
            pair_thalf_r_1_count += 1
        if q_e8(day_vec) == 1:
            q_e8_dayvec_1_count += 1
        if q_e8(t_half) == 0:
            q_e8_thalf_0_count += 1

        a = r_pos[1] - 1
        b = r_pos[4] - 2
        c = r_pos[6] - 1
        assert r_pos == (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)

        ch_d = root_charges(day_vec)
        ch_r = root_charges(r_pos)
        ch_t = root_charges(t_half)

        o2_eq_o3 = (orient[2] == orient[3])
        assert (ch_d["Z_GUT"] == 0) == o2_eq_o3
        assert (ch_r["Q"] == 0) == o2_eq_o3

        quadrant_charge_stats[(
            o2_eq_o3,
            b,
            fr(ch_r["T3"]),
            fr(ch_r["Y"]),
            fr(ch_r["Q"]),
            fr(ch_r["Z_GUT"]),
            fr(ch_d["Z_GUT"]),
            fr(ch_d["Q"]),
            fr(ch_t["Q"]),
            fr(ch_t["Z_GUT"]),
        )] += 1
        hml_stats[(fr(ch_r["HML"]), fr(ch_d["HML"]), fr(ch_t["HML"]))] += 1

        cuts.append({
            "orient": orient,
            "r_pos": r_pos,
            "abc": (a, b, c),
            "t_half": t_half,
            "day_vec": day_vec,
            "W9_15": W9_15,
            "o2_eq_o3": o2_eq_o3,
        })

    # All 24 weakpair roots in E8
    sm_rows = sm_data["rows"]
    tens = sm_data["tens"]  # trip -> (t_a, t_b)
    LAB = standard_model.LAB
    lab_names = {LAB[i]: f"C{i+1}" for i in range(4)}
    neg_lab_names = {tuple(-x for x in LAB[i]): f"-C{i+1}" for i in range(4)}
    halfday_set = {(1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1) for a in (0, 1) for b in (0, 1) for c in (0, 1)}

    weakpair_24 = []
    for row in sm_rows:
        if row["g"] != "weakpair":
            continue
        v = RO[row["i"]]
        trip = (v[5], v[6], v[7])
        neg_trip = tuple(-x for x in trip)
        if trip in tens:
            ta, tb = tens[trip]
            ten_label = f"{lab_names[ta]} + {lab_names[tb]}"
        elif neg_trip in tens:
            ta, tb = tens[neg_trip]
            ten_label = f"-({lab_names[ta]} + {lab_names[tb]})"
        else:
            ten_label = "other"
        ch = root_charges(v)
        is_hd = v in halfday_set
        abc = (v[1] - 1, v[4] - 2, v[6] - 1) if is_hd else None
        weakpair_24.append({
            "idx": row["i"],
            "root": list(v),
            "height": e8.height(v),
            "storey": e8.top(v),
            "trip": list(trip),
            "ten_label": ten_label,
            "is_halfday_root": is_hd,
            "abc": list(abc) if abc is not None else None,
            "pair_THETA": int(e8.pair(v, e8.THETA)),
            "pair_RHO": int(e8.pair(v, e8.RHO)),
            "pair_node8": int(e8.pair(v, e8.node(7))),
            "q_e8": int(q_e8(v)),
            "T3": fr(ch["T3"]),
            "Y": fr(ch["Y"]),
            "Q": fr(ch["Q"]),
            "Z_GUT": fr(ch["Z_GUT"]),
            "B_minus_L": fr(ch["B_minus_L"]),
            "HML": fr(ch["HML"]),
            "wires": frv(wires.to_wires(v)),
        })
    weakpair_24.sort(key=lambda d: (-d["height"], d["root"]))
    assert len(weakpair_24) == 24

    # Summary comparing the 8 halfday weakpairs vs 4 other positive vs 12 negative
    wp_distinguish = Counter()
    for d in weakpair_24:
        wp_distinguish[(
            "halfday_8" if d["is_halfday_root"] else ("pos_other_4" if d["height"] > 0 else "neg_12"),
            d["storey"],
            d["ten_label"],
            d["pair_THETA"],
            d["HML"],
        )] += 1

    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    hub_orient = (0, 0, 1, 1, 1, 1, 1, 1)
    bip_c = next(c for c in cuts if c["orient"] == bip_orient)
    hub_c = next(c for c in cuts if c["orient"] == hub_orient)

    part1_summary = {
        "total_cuts": len(cuts),
        "dayVec_plus_r_eq_2_Thalf_count": exact_identity_count,
        "dayVec_mod2_eq_r_mod2_count": mod2_congruence_count,
        "q8_dayVec_eq_30_count": q8_dayvec_30_count,
        "q8_Thalf_eq_8_count": q8_thalf_8_count,
        "pair_Thalf_r_eq_1_count": pair_thalf_r_1_count,
        "q_e8_dayVec_eq_1_count": q_e8_dayvec_1_count,
        "q_e8_Thalf_eq_0_count": q_e8_thalf_0_count,
        "quadrant_charge_table": [
            {
                "o2_eq_o3": k[0], "b": k[1],
                "r_T3": k[2], "r_Y": k[3], "r_Q": k[4], "r_Z_GUT": k[5],
                "day_Z_GUT": k[6], "day_Q": k[7],
                "Thalf_Q": k[8], "Thalf_Z_GUT": k[9],
                "cut_count": v,
            }
            for k, v in sorted(quadrant_charge_stats.items())
        ],
        "hml_stats_r_day_Thalf": {str(k): v for k, v in sorted(hml_stats.items())},
        "bip_check": {
            "orient": list(bip_orient),
            "r_pos": list(bip_c["r_pos"]),
            "t_half": list(bip_c["t_half"]),
            "day_vec": list(bip_c["day_vec"]),
            "2_thalf_minus_r": [2 * t - r for t, r in zip(bip_c["t_half"], bip_c["r_pos"])],
        },
        "hub_check": {
            "orient": list(hub_orient),
            "r_pos": list(hub_c["r_pos"]),
            "t_half": list(hub_c["t_half"]),
            "day_vec": list(hub_c["day_vec"]),
            "2_thalf_minus_r": [2 * t - r for t, r in zip(hub_c["t_half"], hub_c["r_pos"])],
        },
        "weakpair_24_summary": {str(k): v for k, v in sorted(wp_distinguish.items())},
        "weakpair_24_table": weakpair_24,
    }
    return part1_summary, cuts


# ===========================================================================
# PART 2: Action of s_{r(a, b, c)} on 64 matter roots, 64 mirror roots, and 112 PF=+1 roots
# ===========================================================================
def run_part2(sm_data):
    RO = e8.ROOTS
    COPY = sm_data["COPY"]
    MEMBER = sm_data["member"]
    SM_ROWS = sm_data["rows"]
    IDX = e8.INDEX
    LAB = standard_model.LAB
    MIRRORS = [tuple(-x for x in t) for t in LAB]

    copy_label = {}
    for i, t in enumerate(LAB, 1):
        copy_label[t] = ("matter", f"C{i}")
        copy_label[tuple(-x for x in t)] = ("mirror", f"-C{i}")

    matter_64 = [v for v in RO if COPY.get(v) in LAB]
    mirror_64 = [v for v in RO if COPY.get(v) in MIRRORS]
    pf_plus_112 = [v for v in RO if v[5] % 2 == 0]
    assert len(matter_64) == 64 and len(mirror_64) == 64 and len(pf_plus_112) == 112

    def member_of_any_128(v):
        t = COPY.get(v)
        if t in LAB:
            return MEMBER(v)
        if t in MIRRORS:
            return "-" + MEMBER(e8.neg(v))
        return None

    cube_actions = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                r = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
                ch_r = root_charges(r)
                is_neutral = (ch_r["Q"] == 0)

                moved_matter = 0
                fixed_matter = 0
                matter_to_mirror = 0
                matter_to_matter = 0
                preserves_colour = True

                species_transitions = Counter()
                copy_transitions = Counter()
                charge_deltas_moved = Counter()

                for v in matter_64:
                    w = tuple(int(x) for x in e8.mirror_root(r, v))
                    p_vr = int(e8.pair(v, r))
                    assert w[5] % 2 != 0  # preserves P_F = -1
                    if charges.colour(w) != charges.colour(v):
                        preserves_colour = False

                    from_kind, from_cp = copy_label[COPY[v]]
                    to_kind, to_cp = copy_label[COPY[w]]
                    m_from = member_of_any_128(v)
                    m_to = member_of_any_128(w)

                    if v == w:
                        fixed_matter += 1
                    else:
                        moved_matter += 1
                    if to_kind == "mirror":
                        matter_to_mirror += 1
                    else:
                        matter_to_matter += 1

                    sc_v = root_charges(v)
                    sc_w = root_charges(w)
                    dT3 = sc_w["T3"] - sc_v["T3"]
                    dY = sc_w["Y"] - sc_v["Y"]
                    dQ = sc_w["Q"] - sc_v["Q"]
                    dZ = sc_w["Z_GUT"] - sc_v["Z_GUT"]
                    dBL = sc_w["B_minus_L"] - sc_v["B_minus_L"]
                    dHML = sc_w["HML"] - sc_v["HML"]

                    copy_transitions[(from_cp, to_cp, p_vr)] += 1
                    species_transitions[(from_cp, m_from, to_cp, m_to, p_vr, fr(dT3), fr(dY), fr(dQ), fr(dZ), fr(dBL), fr(dHML))] += 1
                    if p_vr != 0:
                        charge_deltas_moved[(fr(dT3), fr(dY), fr(dQ), fr(dZ), fr(dBL), fr(dHML))] += 1

                # Also verify involution on mirror_64
                mirror_to_matter = sum(
                    1 for v in mirror_64
                    if copy_label[COPY[tuple(int(x) for x in e8.mirror_root(r, v))]][0] == "matter"
                )
                assert mirror_to_matter == matter_to_mirror

                # Check PF=+1 sector transitions
                pf_plus_group_map = Counter()
                for v in pf_plus_112:
                    w = tuple(int(x) for x in e8.mirror_root(r, v))
                    assert w[5] % 2 == 0
                    g_v = SM_ROWS[IDX[v]]["g"]
                    g_w = SM_ROWS[IDX[w]]["g"]
                    pf_plus_group_map[(g_v, g_w, "fixed" if v == w else "moved")] += 1

                # Summarize copy pairs and species maps cleanly
                copy_pair_summary = []
                for (fcp, tcp, pvr), cnt in sorted(copy_transitions.items()):
                    if fcp != tcp:
                        copy_pair_summary.append({
                            "from_copy": fcp,
                            "to_copy": tcp,
                            "pair_v_r": pvr,
                            "count": cnt,
                        })

                moved_species_rows = []
                fixed_species_rows = []
                for key, cnt in sorted(species_transitions.items()):
                    fcp, mf, tcp, mt, pvr, dT3, dY, dQ, dZ, dBL, dHML = key
                    rec = {
                        "from_copy": fcp, "from_member": mf,
                        "to_copy": tcp, "to_member": mt,
                        "pair_v_r": pvr, "count": cnt,
                        "dT3": dT3, "dY": dY, "dQ": dQ,
                        "dZ_GUT": dZ, "dBL": dBL, "dHML": dHML,
                    }
                    if pvr != 0:
                        moved_species_rows.append(rec)
                    else:
                        fixed_species_rows.append(rec)

                cube_actions.append({
                    "abc": [a, b, c],
                    "r_pos": list(r),
                    "T3": fr(ch_r["T3"]),
                    "Y": fr(ch_r["Y"]),
                    "Q": fr(ch_r["Q"]),
                    "Z_GUT": fr(ch_r["Z_GUT"]),
                    "B_minus_L": fr(ch_r["B_minus_L"]),
                    "HML": fr(ch_r["HML"]),
                    "is_neutral": is_neutral,
                    "is_bip": ([a, b, c] == [1, 0, 1]),
                    "is_hub": ([a, b, c] == [1, 0, 0]),
                    "preserves_colour": preserves_colour,
                    "moved_matter_count": moved_matter,
                    "fixed_matter_count": fixed_matter,
                    "matter_to_mirror_count": matter_to_mirror,
                    "matter_to_matter_count": matter_to_matter,
                    "copy_pairs_moved": copy_pair_summary,
                    "moved_species_transitions": moved_species_rows,
                    "fixed_species_summary": fixed_species_rows,
                    "charge_deltas_moved": {str(k): v for k, v in sorted(charge_deltas_moved.items())},
                    "pf_plus_112_transitions": {str(k): v for k, v in sorted(pf_plus_group_map.items())},
                })

    return {"cube_actions": cube_actions}


# ===========================================================================
# PART 3: 16D J(o) = U_W9(o)^{15} circuit anatomy across ALL 4 quadrants and 111 distinct J
# ===========================================================================
def run_part3(cuts):
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)
    P, PH, plus_idx, minus_idx = build_tensor_basis_D5_x_A3(ctx, U_exact)

    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]

    coset_mats_q2 = {c: q2_mat_from_int(sp_to_mat(rho_B_q_coset[c])) for c in cosets}

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    # 3a. Exact dictionary between E8 cosets / simple roots (mod 2) and 4-qubit Paulis (PF, D5_0, D5_1, A3)
    def identify_single_pauli(M_tb):
        p4 = pauli_expand_qc(M_tb, 4)
        assert len(p4) == 1
        lbl, coef = next(iter(p4.items()))
        return lbl, qc_str(coef), coef

    a1, a2, a3, a4, a5 = [e8.node(i) for i in range(5)]
    c_ZD = tuple((a1[k] + a4[k]) % 2 for k in range(8))
    c_XD = tuple((a1[k] + a2[k] + a3[k]) % 2 for k in range(8))
    d5_span = sorted({
        tuple(sum(e8.node(b)[k] for b in range(5) if (mask >> b) & 1) % 2 for k in range(8))
        for mask in range(32)
    })
    cent_ZX = [
        c for c in d5_span
        if any(c) and c != c_PF and pair_mod2(c, c_ZD) == 0 and pair_mod2(c, c_XD) == 0
    ]
    c_iD = next(c for c in cent_ZX if q_e8(c) == 1)
    c_jD = next(c for c in cent_ZX if q_e8(c) == 1 and pair_mod2(c, c_iD) == 1)

    basis_cosets_dict = {}
    for name, c in [
        ("c_PF", c_PF),
        ("c_ZD", c_ZD),
        ("c_XD", c_XD),
        ("c_iD", c_iD),
        ("c_jD", c_jD),
    ] + [(f"alpha_{j+1}_mod2", tuple(x % 2 for x in e8.node(j))) for j in range(8)] + [
        ("THETA_mod2", tuple(x % 2 for x in e8.THETA)),
    ]:
        lbl, cstr, _ = identify_single_pauli(to_tb(coset_mats_q2[c]))
        basis_cosets_dict[name] = {"coset": list(c), "q_e8": q_e8(c), "pauli_4q": lbl, "coeff": cstr}

    # Also compute exact 4-qubit Pauli for all 8 half-day roots r(a,b,c) mod 2
    r_mod2_paulis = {}
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                r = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
                r_c = tuple(x % 2 for x in r)
                lbl, cstr, _ = identify_single_pauli(to_tb(coset_mats_q2[r_c]))
                r_mod2_paulis[(a, b, c)] = {"r_mod2": list(r_c), "pauli_4q": lbl, "coeff": cstr}

    # 3b. Build J(o) across all 256 cuts via SO(16) source/sink conjugation
    U_dy = [_dyadic_from_q2(M) for M in U_exact]
    UT_dy = [_dyadic_from_q2(q2_mat_T(M)) for M in U_exact]
    EDGES9_1BASED = e8.EDGES + [(8, 9)]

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

    J_q2_by_key = {}
    key_to_cuts = defaultdict(list)
    orient_to_Jkey = {}
    cut_by_orient = {c["orient"]: c for c in cuts}
    for o, J_dy in J_dy_by_orient.items():
        J_q2 = dyadic_to_q2_mat(J_dy)
        k = q2_key(J_q2)
        J_q2_by_key[k] = J_q2
        key_to_cuts[k].append(cut_by_orient[o])
        orient_to_Jkey[o] = k
    assert len(J_q2_by_key) == 111

    # Pauli product modulo phase (to verify P1 * P2 == r(o) mod 2)
    PAULI_XOR = {}
    for p1 in ("I", "X", "Y", "Z"):
        for p2 in ("I", "X", "Y", "Z"):
            if p1 == p2:
                PAULI_XOR[(p1, p2)] = "I"
            elif p1 == "I":
                PAULI_XOR[(p1, p2)] = p2
            elif p2 == "I":
                PAULI_XOR[(p1, p2)] = p1
            else:
                PAULI_XOR[(p1, p2)] = next(x for x in ("X", "Y", "Z") if x not in (p1, p2))

    # Fast exact entanglement check for a 16D state in (PF, D5_0, D5_1, A3)
    # idx = 8*pf + 4*a0 + 2*a1 + b
    # Charpoly of Bell state rho (2x2 or 4x4):
    CP_2_S0 = (Q2_ONE, (F(-1), F(0)), Q2_ZERO)  # x^2 - x
    CP_2_BELL = (Q2_ONE, (F(-1), F(0)), (F(1, 4), F(0)))  # x^2 - x + 1/4 = (x - 1/2)^2
    CP_4_S0 = (Q2_ONE, (F(-1), F(0)), Q2_ZERO, Q2_ZERO, Q2_ZERO)  # x^4 - x^3
    CP_4_BELL = (Q2_ONE, (F(-1), F(0)), (F(1, 4), F(0)), Q2_ZERO, Q2_ZERO)  # x^2 (x - 1/2)^2

    def check_2x8_spectrum(vec16, group_fn):
        """Exact 2x8 reduced density matrix R = Psi * Psi^H."""
        Psi = [[], []]
        for idx in range(16):
            row_idx, _ = group_fn(idx)
            Psi[row_idx].append(vec16[idx])
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
        tr = qc_to_q2(qc_add(R[0][0], R[1][1]))
        det = qc_to_q2(qc_sub(qc_mul(R[0][0], R[1][1]), qc_mul(R[0][1], R[1][0])))
        assert tr == Q2_ONE
        if det == Q2_ZERO:
            return 1, "0", CP_2_S0
        if det == (F(1, 4), F(0)):
            return 2, "1", CP_2_BELL
        # Fallback if anything unexpected ever appeared
        info = fast_state_entanglement(vec16, 2, 8)
        return info["rank"], str(round(info["entropy"] / math.log(2.0), 8)), info["charpoly"]

    def check_4x4_D5_spectrum(col):
        col_p = permute_vec_2_4_2_to_4_4(col)
        Psi = [[col_p[4 * a + c] for c in range(4)] for a in range(4)]
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
        # Fast trace check R^2 vs R
        R2 = qc_mat_mul(R, R)
        tr = qc_to_q2(qc_mat_trace(R))
        tr2 = qc_to_q2(qc_mat_trace(R2))
        assert tr == Q2_ONE
        if tr2 == Q2_ONE:
            # Pure state (rank 1)
            return 1, "0"
        if tr2 == (F(1, 2), F(0)):
            # Check R^3 trace = 1/4 and R^4 trace = 1/8 -> (1/2, 1/2, 0, 0)
            R3_tr = qc_to_q2(qc_mat_trace(qc_mat_mul(R2, R)))
            if R3_tr == (F(1, 4), F(0)):
                info = fast_state_entanglement(col_p, 4, 4)
                if info["rank"] == 2 and tuple(info["eigs"]) == (0.5, 0.5, 0.0, 0.0):
                    return 2, "1"
        info = fast_state_entanglement(col_p, 4, 4)
        return info["rank"], str(round(info["entropy"] / math.log(2.0), 8))

    # Analyze ALL 111 distinct J(o)
    all_J_two_terms = True
    all_J_coeff_inv_sqrt2 = True
    all_J_xor_matches_r = True

    quadrant_pauli_patterns = defaultdict(Counter)
    quadrant_ent_spectra = defaultdict(Counter)
    quadrant_J_counts = Counter()
    quadrant_cut_counts = Counter()
    quadrant_examples = {}
    distinct_J_records = []

    bip_Jkey = orient_to_Jkey[bip_orient]
    hub_Jkey = orient_to_Jkey[(0, 0, 1, 1, 1, 1, 1, 1)]

    for j_idx, (k, J_q2) in enumerate(sorted(J_q2_by_key.items(), key=lambda kv: str(key_to_cuts[kv[0]][0]["orient"]))):
        clist = key_to_cuts[k]
        o_rep = clist[0]["orient"]
        abc = clist[0]["abc"]
        a, b, c = abc
        o2_eq_o3 = clist[0]["o2_eq_o3"]
        assert all(ct["abc"] == abc and ct["o2_eq_o3"] == o2_eq_o3 for ct in clist)

        quad_key = (o2_eq_o3, b)
        quadrant_J_counts[quad_key] += 1
        quadrant_cut_counts[quad_key] += len(clist)

        J_tb = to_tb(J_q2)
        p4 = pauli_expand_qc(J_tb, 4)
        if len(p4) != 2:
            all_J_two_terms = False

        items = sorted(p4.items())
        for _, coef in items:
            # Check |coef|^2 == 1/2 and real (i.e. +-(0, 1/2, 0, 0))
            if coef not in ((F(0), F(1, 2), F(0), F(0)), (F(0), F(-1, 2), F(0), F(0))):
                all_J_coeff_inv_sqrt2 = False

        p1_lbl, p1_coef = items[0]
        p2_lbl, p2_coef = items[1]
        xor_lbl = "".join(PAULI_XOR[(x, y)] for x, y in zip(p1_lbl, p2_lbl))
        expected_r_lbl = r_mod2_paulis[abc]["pauli_4q"]
        if xor_lbl != expected_r_lbl:
            all_J_xor_matches_r = False

        # Per-qubit Pauli pair unordered signature (sorted pair of Paulis on each qubit)
        qubit_pairs = tuple("".join(sorted([p1_lbl[q], p2_lbl[q]])) for q in range(4))
        quadrant_pauli_patterns[quad_key][(qubit_pairs, expected_r_lbl)] += 1

        # Entanglement spectra across all 16 computational states |pf>|a0>|a1>|b>
        for col_idx in range(16):
            col = [J_tb[r][col_idx] for r in range(16)]
            # (PF, D5) | A3 -> A3 is bit 0 (idx & 1)
            r_a3, s_a3, _ = check_2x8_spectrum(col, lambda idx: (idx & 1, idx >> 1))
            # PF | (D5, A3) -> PF is bit 3 ((idx >> 3) & 1)
            r_pf, s_pf, _ = check_2x8_spectrum(col, lambda idx: ((idx >> 3) & 1, idx & 7))
            # D5_0 | rest -> D5_0 is bit 2 ((idx >> 2) & 1)
            r_d50, s_d50, _ = check_2x8_spectrum(col, lambda idx: ((idx >> 2) & 1, idx & 11))
            # D5_1 | rest -> D5_1 is bit 1 ((idx >> 1) & 1)
            r_d51, s_d51, _ = check_2x8_spectrum(col, lambda idx: ((idx >> 1) & 1, idx & 13))
            # D5 | (PF, A3)
            r_d5, s_d5 = check_4x4_D5_spectrum(col)

            quadrant_ent_spectra[quad_key][(
                (r_a3, s_a3),
                (r_d5, s_d5),
                (r_pf, s_pf),
                (r_d50, s_d50),
                (r_d51, s_d51),
            )] += 1

        rec = {
            "j_idx": j_idx,
            "cut_count": len(clist),
            "sample_orient": list(o_rep),
            "abc": list(abc),
            "o2_eq_o3": o2_eq_o3,
            "Q_r": -1 + a + b,
            "Y_r": "-1/2" if b == 0 else "1/2",
            "pauli_terms": {lbl: qc_str(coef) for lbl, coef in items},
            "xor_pauli": xor_lbl,
            "r_mod2_pauli": expected_r_lbl,
            "qubit_pauli_pairs": list(qubit_pairs),
        }
        distinct_J_records.append(rec)

        if k == bip_Jkey:
            quadrant_examples["bip"] = rec
        elif k == hub_Jkey:
            quadrant_examples["hub"] = rec
        if quad_key not in quadrant_examples:
            quadrant_examples[quad_key] = rec

    quadrant_summary = []
    for (o2_eq_o3, b) in [(True, 0), (True, 1), (False, 0), (False, 1)]:
        qk = (o2_eq_o3, b)
        quadrant_summary.append({
            "o2_eq_o3": o2_eq_o3,
            "Q_r": "0" if o2_eq_o3 else "+-1",
            "b": b,
            "Y_r": "-1/2" if b == 0 else "+1/2",
            "distinct_J": quadrant_J_counts[qk],
            "cut_count": quadrant_cut_counts[qk],
            "pauli_pair_patterns": [
                {
                    "qubit_pairs_PF_D50_D51_A3": list(kp[0]),
                    "r_mod2_pauli": kp[1],
                    "J_count": cnt,
                }
                for kp, cnt in sorted(quadrant_pauli_patterns[qk].items())
            ],
            "entanglement_spectra_over_J_x_16states": [
                {
                    "PFD5_vs_A3_rank_Sbits": list(sp[0]),
                    "D5_vs_PFA3_rank_Sbits": list(sp[1]),
                    "PF_vs_D5A3_rank_Sbits": list(sp[2]),
                    "D50_vs_rest_rank_Sbits": list(sp[3]),
                    "D51_vs_rest_rank_Sbits": list(sp[4]),
                    "state_count": cnt,
                }
                for sp, cnt in sorted(quadrant_ent_spectra[qk].items())
            ],
            "sample_J": quadrant_examples[qk],
        })

    return {
        "distinct_J_count": len(distinct_J_records),
        "all_111_J_have_exactly_2_pauli_terms": all_J_two_terms,
        "all_111_J_coeffs_are_pm_inv_sqrt2": all_J_coeff_inv_sqrt2,
        "all_111_J_xor_matches_r_mod2_pauli": all_J_xor_matches_r,
        "basis_cosets_to_4q_pauli": basis_cosets_dict,
        "r_mod2_cube_to_4q_pauli": {str(k): v for k, v in sorted(r_mod2_paulis.items())},
        "bip_J": quadrant_examples["bip"],
        "hub_J": quadrant_examples["hub"],
        "quadrants": quadrant_summary,
        "all_111_J_list": distinct_J_records,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    sm_data = standard_model.build()

    p1, cuts = run_part1(sm_data)
    t1 = time.time()
    print(
        f"[t={t1 - t0:.2f}s] Part 1 complete: "
        f"dayVec+r==2*Thalf={p1['dayVec_plus_r_eq_2_Thalf_count']}/256, "
        f"mod2={p1['dayVec_mod2_eq_r_mod2_count']}/256, "
        f"q8(dayVec)=30 ({p1['q8_dayVec_eq_30_count']}/256)",
        flush=True,
    )

    p2 = run_part2(sm_data)
    t2 = time.time()
    print(f"[t={t2 - t0:.2f}s] Part 2 complete: {len(p2['cube_actions'])} weakpair reflections audited", flush=True)

    p3 = run_part3(cuts)
    t3 = time.time()
    print(
        f"[t={t3 - t0:.2f}s] Part 3 complete: distinct_J={p3['distinct_J_count']}, "
        f"all_2terms={p3['all_111_J_have_exactly_2_pauli_terms']}, "
        f"all_xor_match={p3['all_111_J_xor_matches_r_mod2_pauli']}",
        flush=True,
    )

    results = {
        "runtime_seconds": round(t3 - t0, 3),
        "part1_dayvec_halfday_weakpairs": p1,
        "part2_weakpair_on_matter_mirrors": p2,
        "part3_16d_circuit_anatomy": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print("\n=== PART 1 SUMMARY ===")
    for k in (
        "dayVec_plus_r_eq_2_Thalf_count",
        "dayVec_mod2_eq_r_mod2_count",
        "q8_dayVec_eq_30_count",
        "q8_Thalf_eq_8_count",
        "pair_Thalf_r_eq_1_count",
        "q_e8_dayVec_eq_1_count",
        "q_e8_Thalf_eq_0_count",
        "hml_stats_r_day_Thalf",
        "weakpair_24_summary",
    ):
        print(f"  {k}: {p1[k]}")
    print("  quadrant_charge_table:")
    for row in p1["quadrant_charge_table"]:
        print("   ", row)
    print("  weakpair_24 (positive 12):")
    for row in p1["weakpair_24_table"]:
        if row["height"] > 0:
            print(f"    h={row['height']:2d} st={row['storey']} hd={str(row['is_halfday_root']):5s} abc={str(row['abc']):9s} "
                  f"ten={row['ten_label']:10s} pTH={row['pair_THETA']:+d} T3={str(row['T3']):>4s} Y={str(row['Y']):>4s} "
                  f"Q={str(row['Q']):>2s} BL={str(row['B_minus_L']):>4s} HML={str(row['HML']):>4s} root={row['root']}")

    print("\n=== PART 2 SUMMARY ===")
    for ca in p2["cube_actions"]:
        print(f"  abc={ca['abc']} r={ca['r_pos']} (T3={ca['T3']}, Y={ca['Y']}, Q={ca['Q']}, Z={ca['Z_GUT']}, BL={ca['B_minus_L']}, HML={ca['HML']})")
        print(f"    moved={ca['moved_matter_count']}/64, fixed={ca['fixed_matter_count']}/64, matter->mirror={ca['matter_to_mirror_count']}, copy_pairs={ca['copy_pairs_moved']}")
        for mr in ca["moved_species_transitions"]:
            print(f"      {mr['from_copy']} {mr['from_member']:4s} -> {mr['to_copy']} {mr['to_member']:5s} (x{mr['count']}, p={mr['pair_v_r']:+d}): "
                  f"dT3={mr['dT3']}, dY={mr['dY']}, dQ={mr['dQ']}, dZ={mr['dZ_GUT']}, dBL={mr['dBL']}, dHML={mr['dHML']}")

    print("\n=== PART 3 SUMMARY ===")
    print("  basis_cosets_to_4q_pauli:", p3["basis_cosets_to_4q_pauli"])
    print("  r_mod2_cube_to_4q_pauli:", p3["r_mod2_cube_to_4q_pauli"])
    print("  bip_J:", p3["bip_J"])
    print("  hub_J:", p3["hub_J"])
    for qd in p3["quadrants"]:
        print(f"  Quadrant o2==o3:{qd['o2_eq_o3']} (Q={qd['Q_r']}), b={qd['b']} (Y={qd['Y_r']}): {qd['distinct_J']} J, {qd['cut_count']} cuts")
        print("    pauli patterns:", qd["pauli_pair_patterns"])
        print("    entanglement spectra:", qd["entanglement_spectra_over_J_x_16states"])


if __name__ == "__main__":
    main()
