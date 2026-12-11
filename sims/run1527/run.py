"""Run 1527: Crossing the 5-Rung Turning-Pocket Ladder with SM Partitions,
Spin(8) Triality on Copies and Pockets, and Tits Double-Cover Lift on E13_Phi8 & E11..E13.

Clean crystal only: tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py,
tower/wires.py, and sims/run1517/run.py.
Pure Python 3.9 stdlib (exact integers and Fractions).
"""
import json
import os
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model, wires
from sims.run1517.run import (
    LAB,
    MEMBERS,
    analyze_pocket,
    bipartite_mats,
    cartan_N,
    cyclotomic_polys,
    edges_of_C,
    fast_form,
    integer_nullspace_saturated,
    inv_mat_frac,
    lll_reduce_zbasis,
    mat_eval_poly,
    mat_mul,
    mat_vec,
    matter_copies,
    mirror_copies,
    SM,
)

RO = e8.ROOTS
IDX = e8.INDEX
COPY_OF = SM["COPY"]
MEMBER_OF = SM["member"]
BLOCK_OF = SM["BLOCK"]


def f_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def stats_exact(vals):
    """Exact Fraction stats (count, mean, var, min, max, dist) for a list of Fractions."""
    n = len(vals)
    assert n > 0
    s1 = sum(vals, F(0))
    s2 = sum((v * v for v in vals), F(0))
    mean = s1 / n
    var = s2 / n - mean * mean
    cnt = Counter(vals)
    return {
        "count": n,
        "mean": f_str(mean),
        "var": f_str(var),
        "min": f_str(min(vals)),
        "max": f_str(max(vals)),
        "dist": {f_str(k): cnt[k] for k in sorted(cnt)},
    }


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_key(M):
    return tuple(tuple(row) for row in M)


# ---------------------------------------------------------------------------
# Part 1: 5-Rung Turning-Pocket Ladder x SM / Clean-Crystal Partitions
# ---------------------------------------------------------------------------

def run_part1(pockets_data):
    """Cross all 5 turning pockets with P_F, SM root groups, quarks/leptons, L/R, up/down, and 8 species."""
    # Partition all 240 roots
    pf_minus = [r for r in RO if r[5] % 2 != 0]
    pf_plus = [r for r in RO if r[5] % 2 == 0]
    assert len(pf_minus) == 128 and len(pf_plus) == 112
    # Verify kMatter = alpha_2 + alpha_5 gives the exact same split
    k_matter = e8.add(e8.node(1), e8.node(4))
    assert all(e8.pair(r, k_matter) % 2 == r[5] % 2 for r in RO)
    assert set(pf_minus) == {r for r in RO if SM["rows"][IDX[r]]["g"] == "matter"}

    # Check wires.UP[1] (alpha_2 + alpha_3) and weak (alpha_2) parities too
    k_up1 = e8.add(e8.node(1), e8.node(2))
    k_weak = e8.node(1)
    up1_minus = [r for r in RO if e8.pair(r, k_up1) % 2 != 0]
    up1_plus = [r for r in RO if e8.pair(r, k_up1) % 2 == 0]
    weak_minus = [r for r in RO if e8.pair(r, k_weak) % 2 != 0]
    weak_plus = [r for r in RO if e8.pair(r, k_weak) % 2 == 0]
    assert len(up1_minus) == 128 and len(weak_minus) == 112

    # SM groups on all 240 roots
    sm_groups = defaultdict(list)
    for r in RO:
        sm_groups[SM["rows"][IDX[r]]["g"]].append(r)
    matter64 = [r for ci in (1, 2, 3, 4) for r in matter_copies[ci]]
    mirror64 = [r for ci in (1, 2, 3, 4) for r in mirror_copies[ci]]
    assert len(matter64) == 64 and len(mirror64) == 64

    # Inside the 64 matter roots
    quarks_set = {"u", "d", "u^c", "d^c"}
    leptons_set = {"nu", "e", "e^c", "nu^c"}
    left_set = {"u", "d", "nu", "e"}
    right_set = {"u^c", "d^c", "e^c", "nu^c"}
    up_all_set = {"u", "u^c", "nu", "nu^c"}
    down_all_set = {"d", "d^c", "e", "e^c"}
    su5_10_set = {"u", "d", "u^c", "e^c"}
    su5_5bar_set = {"d^c", "nu", "e"}
    su5_1_set = {"nu^c"}

    # Check SU(5) cell membership in SM
    cell_species = defaultdict(Counter)
    for r in matter64:
        cell_species[SM["rows"][IDX[r]]["cell"]][MEMBER_OF(r)] += 1

    ladder_specs = [
        ("E9_Phi5", 9),
        ("E13_Phi8", 13),
        ("E18_Phi12", 18),
        ("E25_Phi18", 25),
        ("E38_Phi30", 38),
    ]

    out = {"cell_species_in_matter64": {k: dict(v) for k, v in cell_species.items()}, "pockets": {}}

    # Check 2-design isotropy of PF_minus (128), PF_plus (112), UP1_minus (128), weak_minus (112)
    def check_isotropy(root_list):
        # Compute 8x8 matrix M_ij = sum_{r in root_list} pair(e_i, r) * pair(e_j, r)
        # Isotropic iff M == c * C8!
        M = [[sum(e8.pair(e8.node(i), r) * e8.pair(e8.node(j), r) for r in root_list) for j in range(8)] for i in range(8)]
        ratio = F(M[0][0], e8.CARTAN[0][0])
        is_iso = all(M[i][j] == ratio * e8.CARTAN[i][j] for i in range(8) for j in range(8))
        return {"is_isotropic": is_iso, "ratio_to_C8": f_str(ratio) if is_iso else None, "diag": [M[i][i] for i in range(8)]}

    out["isotropy_2design"] = {
        "all_240": check_isotropy(RO),
        "PF_minus_128": check_isotropy(pf_minus),
        "PF_plus_112": check_isotropy(pf_plus),
        "UP1_minus_128": check_isotropy(up1_minus),
        "UP1_plus_112": check_isotropy(up1_plus),
        "weak_minus_112": check_isotropy(weak_minus),
        "weak_plus_128": check_isotropy(weak_plus),
    }

    # Check quark vs lepton barycenters inside each copy
    bary_diffs = {}
    for ci in (1, 2, 3, 4):
        qs = [r for r in matter_copies[ci] if MEMBER_OF(r) in quarks_set]
        ls = [r for r in matter_copies[ci] if MEMBER_OF(r) in leptons_set]
        qb = [F(sum(r[k] for r in qs), len(qs)) for k in range(8)]
        lb = [F(sum(r[k] for r in ls), len(ls)) for k in range(8)]
        bary_diffs[f"C{ci}"] = [f_str(a - b) for a, b in zip(qb, lb)]
    out["quark_minus_lepton_barycenter"] = bary_diffs

    for label, N in ladder_specs:
        res = pockets_data[label]
        d = res["dim"]
        B = [tuple(b["vec"]) for b in res["basis"]]
        Gram_inv = inv_mat_frac(res["Gram"])
        C = cartan_N(N)
        edges = edges_of_C(C)

        # Verify algebraic identity: form_N(b, v_r) == pair_8(x(b), r)
        for bk in B:
            xk = tuple(bk[i] - bk[8] * stack.DELTA[i] for i in range(8))
            for r in RO[:20]:
                vN = r + (0,) * (N - 8)
                assert fast_form(edges, bk, vN) == e8.pair(xk, r)

        sq_of = {}
        for r in RO:
            vN = r + (0,) * (N - 8)
            p = tuple(fast_form(edges, bk, vN) for bk in B)
            sq_of[r] = sum(F(p[i]) * Gram_inv[i][j] * F(p[j]) for i in range(d) for j in range(d))

        # 1a. P_F, UP[1], weak, and SM 7 groups on 240 roots
        part_240 = {
            "all_240": stats_exact([sq_of[r] for r in RO]),
            "PF_minus_128": stats_exact([sq_of[r] for r in pf_minus]),
            "PF_plus_112": stats_exact([sq_of[r] for r in pf_plus]),
            "UP1_minus_128": stats_exact([sq_of[r] for r in up1_minus]),
            "UP1_plus_112": stats_exact([sq_of[r] for r in up1_plus]),
            "weak_minus_112": stats_exact([sq_of[r] for r in weak_minus]),
            "weak_plus_128": stats_exact([sq_of[r] for r in weak_plus]),
            "matter_64": stats_exact([sq_of[r] for r in matter64]),
            "mirror_64": stats_exact([sq_of[r] for r in mirror64]),
        }
        for gname in sorted(sm_groups):
            part_240[f"group_{gname}"] = stats_exact([sq_of[r] for r in sm_groups[gname]])

        # Check exact s_6 invariance of E13_Phi8 (and why PF_- vs PF_+ behaves as it does)
        s6_cross_diff = Counter()
        for r in RO:
            r6 = e8.mirror_node(5, r)
            s6_cross_diff[sq_of[r6] - sq_of[r]] += 1

        # 1b. Inside 64 matter roots: pooled and per copy
        def analyze_matter_subset(roots_sub):
            sub_res = {
                "all": stats_exact([sq_of[r] for r in roots_sub]),
                "quarks": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in quarks_set]),
                "leptons": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in leptons_set]),
                "left_doublets": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in left_set]),
                "right_singlets": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in right_set]),
                "up_type_all": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in up_all_set]),
                "down_type_all": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in down_all_set]),
                "quarks_up_u_uc": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"u", "u^c"}]),
                "quarks_down_d_dc": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"d", "d^c"}]),
                "left_up_u_nu": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"u", "nu"}]),
                "left_down_d_e": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"d", "e"}]),
                "right_up_uc_nuc": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"u^c", "nu^c"}]),
                "right_down_dc_ec": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in {"d^c", "e^c"}]),
                "su5_10": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in su5_10_set]),
                "su5_5bar": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in su5_5bar_set]),
                "su5_1": stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) in su5_1_set]),
                "by_species": {
                    sp: stats_exact([sq_of[r] for r in roots_sub if MEMBER_OF(r) == sp])
                    for sp in MEMBERS
                },
            }
            return sub_res

        matter_part = {
            "pooled_64": analyze_matter_subset(matter64),
            "copies_123_48": analyze_matter_subset([r for ci in (1, 2, 3) for r in matter_copies[ci]]),
            "by_copy": {f"C{ci}": analyze_matter_subset(matter_copies[ci]) for ci in (1, 2, 3, 4)},
        }

        # Check if F_N or G_N preserves D_5 (and hence if pocket is W(D_5)-invariant or only <F_5, G_5>)
        # Check exact distributions of pairs (u, d) colour-by-colour
        doublet_diffs = {}
        for ci in (1, 2, 3, 4):
            diffs = []
            for r in matter_copies[ci]:
                if MEMBER_OF(r) in {"u", "nu"}:
                    r_down = e8.mirror_node(1, r)
                    diffs.append((MEMBER_OF(r), MEMBER_OF(r_down), f_str(sq_of[r] - sq_of[r_down])))
            doublet_diffs[f"C{ci}"] = diffs

        out["pockets"][label] = {
            "dim": d,
            "zero_nodes": res["zero_nodes"],
            "part_240": part_240,
            "s6_sq_diff_240": {f_str(k): v for k, v in sorted(s6_cross_diff.items())},
            "matter_partitions": matter_part,
            "doublet_s2_diffs": doublet_diffs,
        }

    return out


# ---------------------------------------------------------------------------
# Part 2: Spin(8) Triality w_tri in W(E8) on 4 Copies, SM Names, and 5 Pockets
# ---------------------------------------------------------------------------

def build_triality_elements():
    """Reconstruct run 1512's w_tri AND enumerate ALL W(E8) elements cycling a2->a3->a5->a2, a4->a4."""
    S8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]

    def mat_of_word(word):
        M = mat_eye(8)
        for j in word:
            M = mat_mul(S8[j], M)
        return M

    # 2A. Reconstruct exact w_tri from sims/run1512/run.py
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
        w = p_root[r]
        return list(reversed(w)) + [0] + w

    spinor_map = {}
    for r in RO:
        w = wires.to_wires(r)
        if all(abs(x) == F(1, 2) for x in w):
            spinor_map[w] = r
    h = F(1, 2)
    cand_w1 = (h, h, h, h, h, h, h, h)
    cand_w2 = (h, h, h, h, -h, -h, -h, -h)
    cand_w3 = (-h, h, h, h, h, -h, -h, -h)
    cand_w4 = (-h, h, h, h, -h, h, h, h)
    word_s1s2 = refl_word_for_root(spinor_map[cand_w1]) + refl_word_for_root(spinor_map[cand_w2])
    word_s3s4 = refl_word_for_root(spinor_map[cand_w3]) + refl_word_for_root(spinor_map[cand_w4])
    M_12 = mat_of_word(word_s1s2)
    M_34 = mat_of_word(word_s3s4)
    M_1234 = mat_mul(M_34, M_12)
    M_3412 = mat_mul(M_12, M_34)

    wd4_enum = {mat_key(mat_eye(8)): []}
    q_d4 = deque([mat_eye(8)])
    while q_d4:
        cur = q_d4.popleft()
        cur_w = wd4_enum[mat_key(cur)]
        for j in (1, 2, 3, 4):
            nxt = mat_mul(S8[j], cur)
            k = mat_key(nxt)
            if k not in wd4_enum:
                wd4_enum[k] = cur_w + [j]
                q_d4.append(nxt)
    assert len(wd4_enum) == 192

    a2, a3, a4, a5 = e8.node(1), e8.node(2), e8.node(3), e8.node(4)
    M_tri_1512 = None
    word_tri_1512 = None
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
                word_tri_1512 = base_w + w_d4
                M_tri_1512 = M_cand
                break
        if M_tri_1512 is not None:
            break
    assert M_tri_1512 is not None
    assert mat_mul(M_tri_1512, mat_mul(M_tri_1512, M_tri_1512)) == mat_eye(8)

    # 2B. Enumerate ALL W(E8) elements mapping (a2, a3, a5, a4) -> (a3, a5, a2, a4)
    # In E8, Aut(E8) = W(E8) since E8 has no diagram automorphisms and -I in W(E8).
    # Simply match images of alpha_1, alpha_6, alpha_7, alpha_8!
    r1_cands = [r for r in RO if e8.pair(r, a5) == -1 and all(e8.pair(r, x) == 0 for x in (a2, a3, a4))]
    r6_cands = [r for r in RO if e8.pair(r, a2) == -1 and all(e8.pair(r, x) == 0 for x in (a3, a4, a5))]
    all_tri_mats = []
    ord3_tri_mats = []
    for r1 in r1_cands:
        for r6 in r6_cands:
            if e8.pair(r1, r6) != 0:
                continue
            r7_cands = [r for r in RO if e8.pair(r, r6) == -1 and all(e8.pair(r, x) == 0 for x in (a2, a3, a4, a5, r1))]
            for r7 in r7_cands:
                r8_cands = [r for r in RO if e8.pair(r, r7) == -1 and all(e8.pair(r, x) == 0 for x in (a2, a3, a4, a5, r1, r6))]
                for r8 in r8_cands:
                    cols = [r1, a3, a5, a4, a2, r6, r7, r8]
                    M = [[cols[j][i] for j in range(8)] for i in range(8)]
                    # Verify Cartan preservation
                    all_tri_mats.append(M)
                    M2 = mat_mul(M, M)
                    M3 = mat_mul(M2, M)
                    if M3 == mat_eye(8) and M != mat_eye(8):
                        ord3_tri_mats.append(M)

    # Verify M_tri_1512 is in ord3_tri_mats
    assert mat_key(M_tri_1512) in {mat_key(M) for M in ord3_tri_mats}
    # Check orders of all_tri_mats
    orders_cnt = Counter()
    for M in all_tri_mats:
        cur = mat_eye(8)
        for k in range(1, 31):
            cur = mat_mul(cur, M)
            if cur == mat_eye(8):
                orders_cnt[k] += 1
                break
        else:
            orders_cnt["gt30"] += 1

    # Also check pointwise stabilizer of D_4 = {a2, a3, a4, a5} in W(E8)
    s1_cands = [r for r in RO if e8.pair(r, a3) == -1 and all(e8.pair(r, x) == 0 for x in (a2, a4, a5))]
    s6_cands = [r for r in RO if e8.pair(r, a5) == -1 and all(e8.pair(r, x) == 0 for x in (a2, a3, a4))]
    stab_d4_mats = []
    for r1 in s1_cands:
        for r6 in s6_cands:
            if e8.pair(r1, r6) != 0:
                continue
            for r7 in RO:
                if e8.pair(r7, r6) == -1 and all(e8.pair(r7, x) == 0 for x in (a2, a3, a4, a5, r1)):
                    for r8 in RO:
                        if e8.pair(r8, r7) == -1 and all(e8.pair(r8, x) == 0 for x in (a2, a3, a4, a5, r1, r6)):
                            cols = [r1, a2, a3, a4, a5, r6, r7, r8]
                            stab_d4_mats.append([[cols[j][i] for j in range(8)] for i in range(8)])

    return {
        "M_tri_1512": M_tri_1512,
        "word_len_1512": len(word_tri_1512),
        "all_tri_count": len(all_tri_mats),
        "all_tri_orders": dict(orders_cnt),
        "ord3_tri_mats": ord3_tri_mats,
        "stab_d4_count": len(stab_d4_mats),
        "S8": S8,
    }


def run_part2(pockets_data):
    tri_info = build_triality_elements()
    M_tri = tri_info["M_tri_1512"]
    ord3_mats = tri_info["ord3_tri_mats"]
    S8 = tri_info["S8"]

    # Check what M_tri does to the 240 roots, 4 copies, SM groups, 64-blocks, first4/second4, D5, A3
    first4 = [r for r in RO if all(x == 0 for x in wires.to_wires(r)[4:])]
    second4 = [r for r in RO if all(x == 0 for x in wires.to_wires(r)[:4])]
    d5_roots = [r for r in RO if e8.top(r) <= 5]
    a3_roots = e8.blind(5)

    def summarize_element(M):
        # Action on SM groups, blocks, copies, species
        group_flow = defaultdict(Counter)
        block_flow = defaultdict(Counter)
        copy_flow = defaultdict(Counter)
        species_flow = defaultdict(Counter)
        pf_flow = Counter()
        for r in RO:
            mr = mat_vec(M, r)
            assert mr in e8.ROOTSET
            g_src = SM["rows"][IDX[r]]["g"]
            g_dst = SM["rows"][IDX[mr]]["g"]
            group_flow[g_src][g_dst] += 1
            b_src = BLOCK_OF[r]
            b_dst = BLOCK_OF[mr]
            block_flow[b_src][b_dst] += 1
            pf_src = "-1" if r[5] % 2 != 0 else "+1"
            pf_dst = "-1" if mr[5] % 2 != 0 else "+1"
            pf_flow[(pf_src, pf_dst)] += 1
            if COPY_OF.get(r) in LAB:
                c_src = f"C{LAB.index(COPY_OF[r]) + 1}"
                if COPY_OF.get(mr) in LAB:
                    c_dst = f"C{LAB.index(COPY_OF[mr]) + 1}"
                elif COPY_OF.get(mr) is not None:
                    c_dst = f"-C{LAB.index(tuple(-x for x in COPY_OF[mr])) + 1}"
                else:
                    c_dst = f"noncopy:{g_dst}"
                copy_flow[c_src][c_dst] += 1
                species_flow[MEMBER_OF(r)][f"{MEMBER_OF(mr) or g_dst}"] += 1

        d5_img_groups = Counter(SM["rows"][IDX[mat_vec(M, r)]]["g"] for r in d5_roots)
        a3_img_groups = Counter(SM["rows"][IDX[mat_vec(M, r)]]["g"] for r in a3_roots)
        a3_img_tops = Counter(e8.top(mat_vec(M, r)) for r in a3_roots)
        d5_overlap = len({mat_vec(M, r) for r in d5_roots} & set(d5_roots))
        a3_overlap = len({mat_vec(M, r) for r in a3_roots} & set(a3_roots))
        first4_pres = {mat_vec(M, r) for r in first4} == set(first4)
        second4_pres = {mat_vec(M, r) for r in second4} == set(second4)
        return {
            "first4_preserved": first4_pres,
            "second4_preserved": second4_pres,
            "d5_self_overlap_of_40": d5_overlap,
            "a3_self_overlap_of_12": a3_overlap,
            "d5_image_groups": dict(d5_img_groups),
            "a3_image_groups": dict(a3_img_groups),
            "a3_image_tops": dict(a3_img_tops),
            "pf_flow": {f"{k[0]}->{k[1]}": v for k, v in sorted(pf_flow.items())},
            "block_flow": {k: dict(v) for k, v in sorted(block_flow.items())},
            "group_flow": {k: dict(v) for k, v in sorted(group_flow.items())},
            "copy_flow": {k: dict(v) for k, v in sorted(copy_flow.items())},
            "species_flow": {k: dict(v) for k, v in sorted(species_flow.items())},
        }

    tri_1512_summary = summarize_element(M_tri)

    # Check ALL order-3 triality elements: do ANY preserve LAB, P_F, or ANY turning pocket?
    # Build pocket sq_of functions and x-subspace projections
    pocket_objs = {}
    for label in ("E9_Phi5", "E13_Phi8", "E18_Phi12", "E25_Phi18", "E38_Phi30"):
        res = pockets_data[label]
        N = res["N"]
        d = res["dim"]
        B = [tuple(b["vec"]) for b in res["basis"]]
        Gram_inv = inv_mat_frac(res["Gram"])
        C = cartan_N(N)
        edges = edges_of_C(C)
        sq_of = {}
        zero_roots = set()
        for r in RO:
            vN = r + (0,) * (N - 8)
            p = tuple(fast_form(edges, bk, vN) for bk in B)
            sq = sum(F(p[i]) * Gram_inv[i][j] * F(p[j]) for i in range(d) for j in range(d))
            sq_of[r] = sq
            if sq == 0:
                zero_roots.add(r)
        # x(b_k) span in Q^8
        x_basis = [tuple(bk[i] - bk[8] * stack.DELTA[i] for i in range(8)) for bk in B]
        pocket_objs[label] = {"sq_of": sq_of, "zero_roots": zero_roots, "x_basis": x_basis}

    # Check all order-3 triality elements against:
    # 1) P_F invariance / block_flow
    # 2) LAB preservation
    # 3) Pocket sq_of preservation, zero_roots preservation, and image copy projection distributions!
    ord3_stats = {
        "count": len(ord3_mats),
        "any_preserves_PF": 0,
        "any_preserves_LAB": 0,
        "block_flow_types": Counter(),
        "pocket_sq_preserved_counts": Counter(),
        "pocket_zeros_preserved_counts": Counter(),
    }

    # Also test M_tri (from 1512) specifically on the 5 pockets!
    tri_1512_on_pockets = {}
    for label, po in pocket_objs.items():
        sq_of = po["sq_of"]
        zroots = po["zero_roots"]
        # Image of each copy under M_tri and M_tri^-1
        M_tri_inv = mat_mul(M_tri, M_tri)
        copy_img_proj = {}
        for ci in (1, 2, 3, 4):
            copy_img_proj[f"w_tri(C{ci})"] = stats_exact([sq_of[mat_vec(M_tri, r)] for r in matter_copies[ci]])
            copy_img_proj[f"w_tri_inv(C{ci})"] = stats_exact([sq_of[mat_vec(M_tri_inv, r)] for r in matter_copies[ci]])
        sq_pres = all(sq_of[mat_vec(M_tri, r)] == sq_of[r] for r in RO)
        zr_pres = ({mat_vec(M_tri, r) for r in zroots} == zroots)
        # Check which roots map to zero_roots under M_tri
        pre_zeros = [(IDX[r], SM["rows"][IDX[r]]["g"], MEMBER_OF(r), COPY_OF.get(r)) for r in RO if mat_vec(M_tri, r) in zroots]
        # Check subspace preservation in R^8: does M_tri(x_basis) lie in span(x_basis)?
        # Express via rank of x_basis + [M_tri(x) for x in x_basis]
        xb = po["x_basis"]
        def rref_rank(vecs):
            M = [[F(x) for x in v] for v in vecs]
            m, n = len(M), len(M[0])
            rk = 0
            for c in range(n):
                p = next((i for i in range(rk, m) if M[i][c] != 0), None)
                if p is None:
                    continue
                M[rk], M[p] = M[p], M[rk]
                pv = M[rk][c]
                M[rk] = [x / pv for x in M[rk]]
                for i in range(m):
                    if i != rk and M[i][c] != 0:
                        fac = M[i][c]
                        M[i] = [M[i][k] - fac * M[rk][k] for k in range(n)]
                rk += 1
            return rk
        rk_orig = rref_rank(xb)
        rk_comb = rref_rank(xb + [mat_vec(M_tri, v) for v in xb])
        tri_1512_on_pockets[label] = {
            "sq_preserved": sq_pres,
            "zero_roots_preserved": zr_pres,
            "x_subspace_dim": rk_orig,
            "x_subspace_plus_image_dim": rk_comb,
            "x_subspace_preserved": (rk_orig == rk_comb),
            "preimages_of_zeros": [[int(a), str(b), str(c), list(d) if d else None] for a, b, c, d in pre_zeros],
            "copy_image_proj": copy_img_proj,
        }

    # Check all order-3 triality mats
    for M in ord3_mats:
        if all((mat_vec(M, r)[5] % 2) == (r[5] % 2) for r in RO):
            ord3_stats["any_preserves_PF"] += 1
        if all(COPY_OF.get(mat_vec(M, r)) in LAB for ci in (1, 2, 3, 4) for r in matter_copies[ci]):
            ord3_stats["any_preserves_LAB"] += 1
        bf = tuple(sorted((b, Counter(BLOCK_OF[mat_vec(M, r)] for r in RO if BLOCK_OF[r] == b).most_common(1)[0][0]) for b in ("first four", "second four", "block 0", "block 1", "block 2")))
        ord3_stats["block_flow_types"][str(bf)] += 1
        for label, po in pocket_objs.items():
            sq_of = po["sq_of"]
            zroots = po["zero_roots"]
            if all(sq_of[mat_vec(M, r)] == sq_of[r] for r in RO):
                ord3_stats["pocket_sq_preserved_counts"][label] += 1
            if {mat_vec(M, r) for r in zroots} == zroots:
                ord3_stats["pocket_zeros_preserved_counts"][label] += 1

    ord3_stats["block_flow_types"] = dict(ord3_stats["block_flow_types"])
    ord3_stats["pocket_sq_preserved_counts"] = dict(ord3_stats["pocket_sq_preserved_counts"])
    ord3_stats["pocket_zeros_preserved_counts"] = dict(ord3_stats["pocket_zeros_preserved_counts"])

    # 2C. Compare with Turn of 24 (P24^8 = s_7 * s_8, CRY-217) and W(A_3) = <s_7, s_8, s_THETA>
    # In evaluation order, P24^8 = mirror_node(6, mirror_node(7, v)) (s_7 after s_8)
    M_s7 = S8[6]
    M_s8 = S8[7]
    M_sTH = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    M_p24_8 = mat_mul(M_s7, M_s8)
    assert mat_mul(M_p24_8, mat_mul(M_p24_8, M_p24_8)) == mat_eye(8)
    p24_8_summary = summarize_element(M_p24_8)

    # Check P24^8, s_7, s_8, s_THETA on the 5 pockets' sq_of and zero_roots!
    wa3_and_p24_on_pockets = {}
    for label, po in pocket_objs.items():
        sq_of = po["sq_of"]
        zroots = po["zero_roots"]
        wa3_and_p24_on_pockets[label] = {}
        for op_name, M_op in [("P24_8", M_p24_8), ("s7", M_s7), ("s8", M_s8), ("sTHETA", M_sTH)]:
            wa3_and_p24_on_pockets[label][op_name] = {
                "sq_preserved": all(sq_of[mat_vec(M_op, r)] == sq_of[r] for r in RO),
                "zeros_preserved": ({mat_vec(M_op, r) for r in zroots} == zroots),
            }

    return {
        "triality_enum": {
            "M_tri_1512_word_len": tri_info["word_len_1512"],
            "all_d4_triality_in_WE8_count": tri_info["all_tri_count"],
            "all_d4_triality_orders": {str(k): v for k, v in tri_info["all_tri_orders"].items()},
            "order3_triality_count": len(ord3_mats),
            "pointwise_stabilizer_of_D4_in_WE8_count": tri_info["stab_d4_count"],
        },
        "M_tri_1512_E8_action": tri_1512_summary,
        "M_tri_1512_on_pockets": tri_1512_on_pockets,
        "all_order3_triality_stats": ord3_stats,
        "CRY217_P24_pow8_E8_action": p24_8_summary,
        "WA3_and_P24_8_on_pockets": wa3_and_p24_on_pockets,
    }


# ---------------------------------------------------------------------------
# Part 3: Tits Double-Cover Lift on Z^{11}, Z^{12}, Z^{13} and Turning Pockets
# ---------------------------------------------------------------------------

def tits_step(C, nbrs, nbrs_gt, idx, power, v, sgn):
    """Exact universal Tits step n_i^{+/-1}(v, sgn) matching TitsShift.lean."""
    p = 2 * v[idx]
    for j in nbrs[idx]:
        p -= v[j]
    b = 0
    for j in nbrs_gt[idx]:
        b -= v[j]
    nv = list(v)
    nv[idx] -= p
    if power == 1:
        exp = ((p * (p + 1)) >> 1) + p * b
    elif power == -1:
        exp = ((p * (p - 1)) >> 1) + p * b
    else:
        raise ValueError(power)
    return tuple(nv), (sgn if (exp & 1) == 0 else -sgn)


def apply_tits_word(C, nbrs, nbrs_gt, word, v, sgn=1):
    cur_v, cur_s = tuple(v), sgn
    for idx, power in word:
        cur_v, cur_s = tits_step(C, nbrs, nbrs_gt, idx, power, cur_v, cur_s)
    return cur_v, cur_s


def verify_tits_relations(N):
    """Check n_i^2 = h_i(-1), n_i^4 = +I, off-edge comm, edge braids, and P_F on Z^N."""
    C = cartan_N(N)
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
    nbrs_gt = [tuple(j for j in range(i + 1, N) if C[i][j] == -1) for i in range(N)]

    # Test vectors: standard basis e_0..e_{N-1}, all pairs e_a + e_b, all negatives, and 240 E8 roots + tail
    test_vecs = []
    for i in range(N):
        ei = tuple(1 if k == i else 0 for k in range(N))
        test_vecs.append(ei)
        test_vecs.append(tuple(-x for x in ei))
    for i in range(N):
        for j in range(i + 1, N):
            test_vecs.append(tuple((1 if k == i else 0) + (1 if k == j else 0) for k in range(N)))
    for r in RO[:40]:
        test_vecs.append(r + (0,) * (N - 8))
        test_vecs.append(r + (1,) + (0,) * (N - 9))

    n_sq_ok = 0
    n_pow4_ok = 0
    comm_ok = 0
    braid_ok = 0
    pf_comm_ok = 0
    pf_n6_twist_ok = 0

    # P_F = n_2^2 * n_5^2 (0-based 1 and 4)
    PF_word = [(4, 1), (4, 1), (1, 1), (1, 1)]
    k_matter_N = (0, 1, 0, 0, 1) + (0,) * (N - 5)

    for v in test_vecs:
        # Check P_F(v, 1) == (v, (-1)^(pair_N(v, k_matter_N)))
        pv, ps = apply_tits_word(C, nbrs, nbrs_gt, PF_word, v, 1)
        assert pv == v
        expected_ps = -1 if (fast_form(edges_of_C(C), v, k_matter_N) & 1) else 1
        assert ps == expected_ps

        for i in range(N):
            p_val = 2 * v[i] - sum(v[j] for j in nbrs[i])
            v2, s2 = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1), (i, 1)], v, 1)
            assert v2 == v and s2 == (-1 if (p_val & 1) else 1)
            n_sq_ok += 1

            v4, s4 = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1)] * 4, v, 1)
            assert v4 == v and s4 == 1
            n_pow4_ok += 1

            # Check n_i * n_i^{-1} = I
            vi, si = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1), (i, -1)], v, 1)
            assert vi == v and si == 1

            # P_F commutation / node-6 twist
            if i != 5:
                lhs = apply_tits_word(C, nbrs, nbrs_gt, PF_word + [(i, 1)], v, 1)
                rhs = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1)] + PF_word, v, 1)
                assert lhs == rhs
                pf_comm_ok += 1
            else:
                lhs = apply_tits_word(C, nbrs, nbrs_gt, PF_word + [(5, 1)], v, 1)
                rhs = apply_tits_word(C, nbrs, nbrs_gt, [(5, 1)] + PF_word + [(5, 1), (5, 1)], v, 1)
                assert lhs == rhs
                pf_n6_twist_ok += 1

        for i in range(N):
            for j in range(i + 1, N):
                if C[i][j] == 0:
                    lhs = apply_tits_word(C, nbrs, nbrs_gt, [(j, 1), (i, 1)], v, 1)
                    rhs = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1), (j, 1)], v, 1)
                    assert lhs == rhs
                    comm_ok += 1
                elif C[i][j] == -1:
                    lhs = apply_tits_word(C, nbrs, nbrs_gt, [(i, 1), (j, 1), (i, 1)], v, 1)
                    rhs = apply_tits_word(C, nbrs, nbrs_gt, [(j, 1), (i, 1), (j, 1)], v, 1)
                    assert lhs == rhs
                    braid_ok += 1

    return {
        "N": N,
        "test_vecs": len(test_vecs),
        "n_sq_ok": n_sq_ok,
        "n_pow4_ok": n_pow4_ok,
        "off_edge_comm_ok": comm_ok,
        "edge_braid_ok": braid_ok,
        "PF_comm_non6_ok": pf_comm_ok,
        "PF_node6_twist_ok": pf_n6_twist_ok,
    }


def analyze_tits_on_pocket(label, N, k_phi, B, shortest_vecs_coords):
    """Evaluate tilde_F_N, tilde_G_N, tilde_T_N = tilde_G_N * tilde_F_N, and P_F on pocket lattice."""
    C = cartan_N(N)
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
    nbrs_gt = [tuple(j for j in range(i + 1, N) if C[i][j] == -1) for i in range(N)]
    f_nodes, g_nodes, F_mat, G_mat, T_mat = bipartite_mats(C)
    d = len(B)

    # Words in evaluation order (left-to-right)
    F_word = [(i - 1, 1) for i in f_nodes]
    G_word = [(i - 1, 1) for i in g_nodes]
    T_word = F_word + G_word             # tilde_G * tilde_F
    T_rev_word = G_word + F_word         # tilde_F * tilde_G
    T_inv_word = [(i - 1, -1) for i in reversed(g_nodes)] + [(i - 1, -1) for i in reversed(f_nodes)]
    PF_word = [(4, 1), (4, 1), (1, 1), (1, 1)]

    # Verify T_word^{-1} is T_inv_word
    for b in B:
        v_chk, s_chk = apply_tits_word(C, nbrs, nbrs_gt, T_word + T_inv_word, b, 1)
        assert v_chk == b and s_chk == 1

    def vec_of_coords(c):
        return tuple(sum(c[i] * B[i][k] for i in range(d)) for k in range(N))

    shortest_vecs = [vec_of_coords(c) for c in shortest_vecs_coords]

    # Basis vectors, shortest vectors, all 2^d F_2-cosets {0,1}^d (if d <= 6), and {-1,0,1}^d (if d <= 4)
    import itertools
    coset_vecs = [(c, vec_of_coords(c)) for c in itertools.product((0, 1), repeat=d) if any(c)] if d <= 6 else []
    box3_vecs = [(c, vec_of_coords(c)) for c in itertools.product((-1, 0, 1), repeat=d) if any(c)] if d <= 4 else []

    def eval_signs(vec_list, word, power):
        signs = []
        v_match = True
        for v in vec_list:
            cur_v, cur_s = v, 1
            for _ in range(power):
                cur_v, cur_s = apply_tits_word(C, nbrs, nbrs_gt, word, cur_v, cur_s)
            if cur_v != v and cur_v != tuple(-x for x in v):
                v_match = False
            signs.append((cur_v == v, cur_v == tuple(-x for x in v), cur_s))
        return v_match, signs

    def eval_on_set(named_vecs):
        rows = []
        for tag, v in named_vecs:
            _, s_pf = apply_tits_word(C, nbrs, nbrs_gt, PF_word, v, 1)
            vf2, sf2 = apply_tits_word(C, nbrs, nbrs_gt, F_word + F_word, v, 1)
            vg2, sg2 = apply_tits_word(C, nbrs, nbrs_gt, G_word + G_word, v, 1)
            assert vf2 == v and vg2 == v
            row = {"tag": tag, "PF": s_pf, "F2": sf2, "G2": sg2}
            if k_phi % 2 == 0:
                hk = k_phi // 2
                vh, sh = apply_tits_word(C, nbrs, nbrs_gt, T_word * hk, v, 1)
                vf, sf = apply_tits_word(C, nbrs, nbrs_gt, T_word * k_phi, v, 1)
                vd, sd = apply_tits_word(C, nbrs, nbrs_gt, T_word * (2 * k_phi), v, 1)
                vhr, shr = apply_tits_word(C, nbrs, nbrs_gt, T_rev_word * hk, v, 1)
                vfr, sfr = apply_tits_word(C, nbrs, nbrs_gt, T_rev_word * k_phi, v, 1)
                assert vh == tuple(-x for x in v) and vf == v and vd == v
                assert vhr == tuple(-x for x in v) and vfr == v
                row.update({
                    f"T^{hk}_neg": sh,
                    f"T^{k_phi}": sf,
                    f"T^{2*k_phi}": sd,
                    f"Trev^{hk}_neg": shr,
                    f"Trev^{k_phi}": sfr,
                })
            else:
                vf, sf = apply_tits_word(C, nbrs, nbrs_gt, T_word * k_phi, v, 1)
                vd, sd = apply_tits_word(C, nbrs, nbrs_gt, T_word * (2 * k_phi), v, 1)
                vfr, sfr = apply_tits_word(C, nbrs, nbrs_gt, T_rev_word * k_phi, v, 1)
                assert vf == v and vd == v and vfr == v
                row.update({
                    f"T^{k_phi}": sf,
                    f"T^{2*k_phi}": sd,
                    f"Trev^{k_phi}": sfr,
                })
            rows.append(row)
        return rows

    basis_rows = eval_on_set([(f"b{i}", B[i]) for i in range(d)] + [(f"-b{i}", tuple(-x for x in B[i])) for i in range(d)])
    shortest_rows = eval_on_set([(f"c={list(c)}", vec_of_coords(c)) for c in shortest_vecs_coords])
    coset_rows = eval_on_set([(f"c={list(c)}", v) for c, v in coset_vecs])
    box3_rows = eval_on_set([(f"c={list(c)}", v) for c, v in box3_vecs])

    def summarize_rows(rows):
        if not rows:
            return {}
        keys = [k for k in rows[0] if k != "tag"]
        return {k: dict(Counter(r[k] for r in rows)) for k in keys}

    # Check explicit quadratic / linear form of T^k_phi sign on Z_2^d cosets!
    # Also check cocycle law for T^k_phi: does sign(u + w) == sign(u) * sign(w) * (-1)^{...}?
    t_pow_key = f"T^{k_phi}"
    is_linear_char = None
    if coset_rows:
        coset_map = {tuple(int(x) for x in eval(r["tag"][2:])): r[t_pow_key] for r in coset_rows}
        coset_map[(0,) * d] = 1
        is_linear_char = True
        for c1 in itertools.product((0, 1), repeat=d):
            for c2 in itertools.product((0, 1), repeat=d):
                c12 = tuple((a ^ b) for a, b in zip(c1, c2))
                if coset_map[c12] != coset_map[c1] * coset_map[c2]:
                    is_linear_char = False
                    break
            if not is_linear_char:
                break

    # Check on actual Z^N sum b_i + b_j (not reduced mod 2):
    # Does sign(u + w) * sign(u) * sign(w) match (-1)^{pair(u, w)} or something?
    bilin_vs_pair = Counter()
    for i in range(d):
        for j in range(i + 1, d):
            ui, uj = B[i], B[j]
            uij = tuple(a + b for a, b in zip(ui, uj))
            _, si = apply_tits_word(C, nbrs, nbrs_gt, T_word * k_phi, ui, 1)
            _, sj = apply_tits_word(C, nbrs, nbrs_gt, T_word * k_phi, uj, 1)
            _, sij = apply_tits_word(C, nbrs, nbrs_gt, T_word * k_phi, uij, 1)
            pij = fast_form(edges_of_C(C), ui, uj)
            bilin_vs_pair[(sij * si * sj, pij % 2)] += 1

    # Also check order of tilde_T_N on each basis vector and shortest vector (does X_v return with +1 at k_phi or 2*k_phi?)
    return {
        "label": label,
        "N": N,
        "k_phi": k_phi,
        "dim": d,
        "f_nodes": f_nodes,
        "g_nodes": g_nodes,
        "basis_details": basis_rows,
        "shortest_summary": summarize_rows(shortest_rows),
        "coset_2powd_summary": summarize_rows(coset_rows),
        "box3_summary": summarize_rows(box3_rows),
        f"T^{k_phi}_is_Z2_linear_char_on_cosets": is_linear_char,
        f"T^{k_phi}_sum_sign_vs_pair_mod2": {str(k): v for k, v in bilin_vs_pair.items()},
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)

    # Load run 1517 results for cross-check AND recompute the 5 pockets cleanly
    with open("<local-path>") as f:
        r1517 = json.load(f)

    phis = cyclotomic_polys(30)
    ladder_specs = [
        ("E9_Phi5", 9, 5),
        ("E13_Phi8", 13, 8),
        ("E18_Phi12", 18, 12),
        ("E25_Phi18", 25, 18),
        ("E38_Phi30", 38, 30),
    ]
    pockets_data = {}
    for label, N, k_phi in ladder_specs:
        res = analyze_pocket(label, N, k_phi, phis)
        pockets_data[label] = res
        ref = r1517["pockets"][label]
        assert res["Gram"] == ref["Gram"]
        assert res["det_Gram"] == ref["det_Gram"]
        assert res["basis"] == ref["basis"]

    # Also build E12_Phi3 and E13_Phi2 for Part 3 completeness
    C12 = cartan_N(12)
    _, _, _, _, T12 = bipartite_mats(C12)
    B12_phi3 = lll_reduce_zbasis(integer_nullspace_saturated(mat_eval_poly(phis[3], T12)), edges_of_C(C12))
    C13 = cartan_N(13)
    _, _, _, _, T13 = bipartite_mats(C13)
    B13_phi2 = lll_reduce_zbasis(integer_nullspace_saturated(mat_eval_poly(phis[2], T13)), edges_of_C(C13))

    p1 = run_part1(pockets_data)
    print(f"[{time.time()-t0:.2f}s] Finished Part 1 (5-rung pocket ladder x SM partitions)", flush=True)

    p2 = run_part2(pockets_data)
    print(f"[{time.time()-t0:.2f}s] Finished Part 2 (Spin(8) triality on copies and pockets)", flush=True)

    # Part 3: Tits lift on E11, E12, E13 and turning pockets
    tits_checks = {f"E{N}": verify_tits_relations(N) for N in (9, 11, 12, 13, 18)}
    print(f"[{time.time()-t0:.2f}s] Verified Tits relations on Z^9, Z^11, Z^12, Z^13, Z^18", flush=True)

    pocket_tits = {}
    for label in ("E9_Phi5", "E13_Phi8", "E18_Phi12", "E25_Phi18", "E38_Phi30"):
        res = pockets_data[label]
        B = [tuple(b["vec"]) for b in res["basis"]]
        sv_coords = [tuple(pt["coords"]) for orb in res["shortest_orbits"] for pt in orb["points"]]
        pocket_tits[label] = analyze_tits_on_pocket(label, res["N"], res["k_phi"], B, sv_coords)

    pocket_tits["E12_Phi3"] = analyze_tits_on_pocket("E12_Phi3", 12, 3, B12_phi3, [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)])
    pocket_tits["E13_Phi2"] = analyze_tits_on_pocket("E13_Phi2", 13, 2, B13_phi2, [(1,), (-1,)])
    print(f"[{time.time()-t0:.2f}s] Finished Part 3 (Tits double-cover lift on pockets)", flush=True)

    elapsed = round(time.time() - t0, 4)
    results = {
        "meta": {
            "run": 1527,
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_pockets_x_sm": p1,
        "part2_triality_on_copies_and_pockets": p2,
        "part3_tits_on_E11_to_E13_and_pockets": {
            "universal_checks": tits_checks,
            "pockets": pocket_tits,
        },
    }
    with open("<local-path>", "w") as f:
        json.dump(results, f, indent=2)

    # Clear summary printout
    print("\n=== PART 1: POCKETS x 240 ROOTS & SM SPECIES ===")
    print("2-design isotropy:", p1["isotropy_2design"])
    print("Quark minus lepton barycenter per copy:", p1["quark_minus_lepton_barycenter"])
    for label, _, _ in ladder_specs:
        pd = p1["pockets"][label]
        p240 = pd["part_240"]
        print(f"\n[{label}] (dim={pd['dim']}, zero={pd['zero_nodes']}):")
        print(f"  240: all mean={p240['all_240']['mean']}, PF=-1(128) mean={p240['PF_minus_128']['mean']}, PF=+1(112) mean={p240['PF_plus_112']['mean']}")
        print(f"  PF=-1 dist={p240['PF_minus_128']['dist']}")
        print(f"  PF=+1 dist={p240['PF_plus_112']['dist']}")
        print(f"  UP1=-1 mean={p240['UP1_minus_128']['mean']} vs UP1=+1 mean={p240['UP1_plus_112']['mean']}")
        print(f"  weak=-1 mean={p240['weak_minus_112']['mean']} vs weak=+1 mean={p240['weak_plus_128']['mean']}")
        print(f"  s6 sq_diff on 240: {pd['s6_sq_diff_240']}")
        for gn in ("matter", "carriers", "leptoquark", "slab5", "weakpair", "coltrip", "nocharge"):
            gs = p240[f"group_{gn}"]
            print(f"    {gn:10s} ({gs['count']:3d}): mean={gs['mean']:8s} range=[{gs['min']}, {gs['max']}]")
        mp = pd["matter_partitions"]["pooled_64"]
        print(f"  Matter 64 pooled: quarks={mp['quarks']['mean']} vs leptons={mp['leptons']['mean']} | L={mp['left_doublets']['mean']} vs R={mp['right_singlets']['mean']}")
        print(f"    up_all={mp['up_type_all']['mean']} vs down_all={mp['down_type_all']['mean']} | q_up={mp['quarks_up_u_uc']['mean']} vs q_dn={mp['quarks_down_d_dc']['mean']}")
        print(f"    SU5: 10={mp['su5_10']['mean']} 5bar={mp['su5_5bar']['mean']} 1={mp['su5_1']['mean']}")
        print("    species pooled:", {sp: mp["by_species"][sp]["mean"] for sp in MEMBERS})
        for ci in (1, 2, 3, 4):
            cp = pd["matter_partitions"]["by_copy"][f"C{ci}"]
            print(f"    C{ci}: q={cp['quarks']['mean']} l={cp['leptons']['mean']} | L={cp['left_doublets']['mean']} R={cp['right_singlets']['mean']} | sp={{sp:mean}}:",
                  {sp: cp["by_species"][sp]["mean"] for sp in MEMBERS})

    print("\n=== PART 2: SPIN(8) TRIALITY ON COPIES AND POCKETS ===")
    print("Triality enumeration:", p2["triality_enum"])
    print("M_tri_1512 E8 action:")
    m15 = p2["M_tri_1512_E8_action"]
    print("  first4_pres:", m15["first4_preserved"], "second4_pres:", m15["second4_preserved"],
          "d5_overlap:", m15["d5_self_overlap_of_40"], "a3_overlap:", m15["a3_self_overlap_of_12"])
    print("  PF flow:", m15["pf_flow"])
    print("  block flow:", m15["block_flow"])
    print("  group flow:", m15["group_flow"])
    print("  copy flow:", m15["copy_flow"])
    print("  species flow:", m15["species_flow"])
    print("All order-3 triality stats:", p2["all_order3_triality_stats"])
    print("M_tri_1512 on pockets:")
    for lbl, info in p2["M_tri_1512_on_pockets"].items():
        print(f"  {lbl}: sq_pres={info['sq_preserved']}, zeros_pres={info['zero_roots_preserved']}, x_sub_pres={info['x_subspace_preserved']} ({info['x_subspace_dim']}->{info['x_subspace_plus_image_dim']})")
        print(f"    preimages_of_zeros={info['preimages_of_zeros']}")
        print(f"    copy_image_means={{k: v['mean'] for k, v in info['copy_image_proj'].items()}}:", {k: v["mean"] for k, v in info["copy_image_proj"].items()})
    print("CRY-217 P24^8 block flow:", p2["CRY217_P24_pow8_E8_action"]["block_flow"])
    print("CRY-217 P24^8 copy flow:", p2["CRY217_P24_pow8_E8_action"]["copy_flow"])
    print("WA3 and P24^8 on pockets:", p2["WA3_and_P24_8_on_pockets"])

    print("\n=== PART 3: TITS DOUBLE-COVER LIFT ===")
    for k, v in tits_checks.items():
        print(f"  {k}: {v}")
    for lbl, pt in pocket_tits.items():
        print(f"\n[{lbl}] (N={pt['N']}, k_phi={pt['k_phi']}):")
        for b in pt["basis_details"][:pt["dim"]]:
            print(f"  {b}")
        print("  shortest:", pt["shortest_summary"])
        print("  cosets_2^d:", pt["coset_2powd_summary"])
        print("  box3:", pt["box3_summary"])
        print("  Z2 linear char?:", pt[f"T^{pt['k_phi']}_is_Z2_linear_char_on_cosets"])
        print("  sum sign vs pair mod 2:", pt[f"T^{pt['k_phi']}_sum_sign_vs_pair_mod2"])

    print(f"\nTotal runtime: {elapsed}s")


if __name__ == "__main__":
    main()
