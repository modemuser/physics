"""Run 1535:
1. Half-day weakpair subgroup <s_{r(a,b,c)}> in W(E8) (and H_neutral, H_charged,
   128 matter+mirror orbits) and <J(o)> in G_E8 <= SO(16) (all 111, neutral 54, charged 57).
2. Full 30-step lifted day U_W9(o)^k (k = 0..30) entanglement across all 5 bipartitions
   and exact <P_F>(k) on canonical representatives of all 4 quadrants (o_2 == o_3, b).
3. Universal Tits double-cover lifts n_{r(a,b,c)} acting on the 240 roots (64 matter + 64 mirror):
   spinor signs n_r^2 = -1 on Yukawa-moved L <-> R roots, P_F commutation, and 8x8 commutator/braid table.

Clean crystal only: tower/ and sims/run1512, run1519, run1523, run1526, run1529, run1531.
Pure Python 3.9 stdlib only (int, Fraction, Q(sqrt(2)), dyadic Z[sqrt(2)], Q(sqrt(2), i)).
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

from tower import charges, e8, standard_model
from sims.run1512.run import (
    Q2_ONE,
    Q2_ZERO,
    _dyadic_from_q2,
    _dyadic_mul,
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    q2_add,
    q2_mat_eye,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_neg,
    q2_mat_T,
    q2_str,
    q2_sub,
    q2_to_float,
    sp_inv,
    sp_mul,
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
    permute_vec_2_4_2_to_4_4,
    qc_add,
    qc_conj,
    qc_is_zero,
    qc_mat_conj_T,
    qc_mat_eye,
    qc_mat_from_q2,
    qc_mat_trace,
    qc_mul,
    qc_rank,
    qc_sub,
    qc_to_q2,
    topo_orders_for_orient,
)
from sims.run1523.run import fast_state_entanglement, qc_mat_mul
from sims.run1526.run import (
    coset_to_int,
    f2_mat_apply_int,
    f2_mat_eye,
    f2_mat_mul,
    int_to_coset,
    schreier_sims_gl8_f2,
)


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def mat_key(M):
    return tuple(tuple(row) for row in M)


def q2_key(M_q2):
    return tuple(x for row in M_q2 for x in row)


def mat_vec(M, v):
    return tuple(sum(M[i][k] * v[k] for k in range(len(v))) for i in range(len(M)))


def q_e8(v):
    s = sum(v[i] * v[i] for i in range(8))
    for i, j in e8.EDGES:
        s -= v[i - 1] * v[j - 1]
    return s % 2


def hml_form(v):
    return F(v[5]) - F(2, 3) * F(v[3])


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
    return len(pivots), pivots


# ===========================================================================
# PART 1A: Half-day weakpair subgroups in W(E8) and 128 matter+mirror orbits
# ===========================================================================
def run_part1a(sm_data):
    RO = e8.ROOTS
    IDX = e8.INDEX
    sm_rows = sm_data["rows"]
    LAB = standard_model.LAB
    lab_names = {LAB[i]: f"C{i+1}" for i in range(4)}
    neg_lab_names = {tuple(-x for x in LAB[i]): f"-C{i+1}" for i in range(4)}

    # Build the 8 half-day weakpair roots r(a, b, c)
    hd_roots = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                r = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
                assert e8.is_root(r)
                Q_r = charges.electric(r)
                Y_r = charges.hyper_A(r)
                T3_r = charges.weak(r)
                assert Q_r == -1 + a + b
                hd_roots.append({
                    "abc": (a, b, c),
                    "root": r,
                    "T3": T3_r,
                    "Y": Y_r,
                    "Q": Q_r,
                    "HML": hml_form(r),
                    "M": e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v)),
                })

    # 8x8 pairing matrix pair8(r_i, r_j)
    gram_8x8 = [[int(e8.pair(ri["root"], rj["root"])) for rj in hd_roots] for ri in hd_roots]
    # Check formula 2 - Hamming distance
    for i, ri in enumerate(hd_roots):
        for j, rj in enumerate(hd_roots):
            dh = sum(x != y for x, y in zip(ri["abc"], rj["abc"]))
            assert gram_8x8[i][j] == 2 - dh

    def analyze_reflection_subgroup(sub_roots, name):
        # 1. Root subsystem in E8 closed under reflections of sub_roots (and +- negation)
        rs_seed = [d["root"] for d in sub_roots]
        root_orb = set(rs_seed) | {e8.neg(r) for r in rs_seed}
        q_r = deque(root_orb)
        refl_mats = [d["M"] for d in sub_roots]
        while q_r:
            cur = q_r.popleft()
            for M in refl_mats:
                nxt = mat_vec(M, cur)
                if nxt not in root_orb:
                    root_orb.add(nxt)
                    q_r.append(nxt)
                neg_nxt = e8.neg(nxt)
                if neg_nxt not in root_orb:
                    root_orb.add(neg_nxt)
                    q_r.append(neg_nxt)
        # Also verify root_orb is closed under all reflections s_r for r in root_orb and root sums
        pos_sub = sorted([r for r in root_orb if e8.height(r) > 0], key=lambda v: (e8.height(v), v))
        # Find simple roots of pos_sub: positive roots not expressible as sum of two other positive roots in pos_sub
        pos_set = set(pos_sub)
        simple_sub = []
        for r in pos_sub:
            is_sum = False
            for r1 in pos_sub:
                if r1 == r:
                    continue
                diff = e8.sub(r, r1)
                if diff in pos_set:
                    is_sum = True
                    break
            if not is_sum:
                simple_sub.append(r)
        # Cartan matrix of simple_sub
        cartan_sub = [[int(e8.pair(a, b)) for b in simple_sub] for a in simple_sub]
        # Compute adjacency degrees of simple_sub to identify Dynkin type
        degs = sorted(sum(1 for j in range(len(simple_sub)) if i != j and cartan_sub[i][j] == -1)
                      for i in range(len(simple_sub)))

        # 2. Exact group order via BFS in GL(8, Z)
        I8 = mat_eye(8)
        G_seen = {mat_key(I8): I8}
        q_g = deque([I8])
        while q_g:
            cur = q_g.popleft()
            for M in refl_mats:
                nxt = mat_mul(M, cur)
                k = mat_key(nxt)
                if k not in G_seen:
                    G_seen[k] = nxt
                    q_g.append(nxt)
        G_list = list(G_seen.values())
        group_order = len(G_list)

        # Element order distribution in G
        elem_orders = Counter()
        for M in G_list:
            cur = M
            ord_m = 1
            while cur != I8:
                cur = mat_mul(M, cur)
                ord_m += 1
            elem_orders[ord_m] += 1

        # Also check mod-2 image order in GL(8, F_2)
        mod2_mats = {
            tuple(sum(((M[r][c] % 2) << r) for r in range(8)) for c in range(8))
            for M in G_list
        }
        mod2_order = len(mod2_mats)

        # Check Q and HML invariance on all 128 matter+mirror roots
        matter_mirror_roots = [r for r in RO if r[5] % 2 != 0]
        assert len(matter_mirror_roots) == 128
        preserves_PF = all(
            all(mat_vec(M, r)[5] % 2 != 0 for r in matter_mirror_roots)
            for M in refl_mats
        )
        preserves_Q = all(
            all(charges.electric(mat_vec(M, r)) == charges.electric(r) for r in matter_mirror_roots)
            for M in refl_mats
        )
        preserves_HML = all(
            all(hml_form(mat_vec(M, r)) == hml_form(r) for r in matter_mirror_roots)
            for M in refl_mats
        )

        # Orbits on the 128 matter+mirror roots
        unseen = set(matter_mirror_roots)
        orbits = []
        while unseen:
            seed = min(unseen, key=lambda v: IDX[v])
            orb = set()
            for M in G_list:
                orb.add(mat_vec(M, seed))
            for v in orb:
                unseen.remove(v)
            matter_cnt = 0
            mirror_cnt = 0
            copies_c = Counter()
            species_c = Counter()
            Q_vals = set()
            HML_vals = set()
            cols_c = set()
            for v in orb:
                row = sm_rows[IDX[v]]
                trip = (v[5], v[6], v[7])
                if trip in lab_names:
                    matter_cnt += 1
                    copies_c[lab_names[trip]] += 1
                else:
                    mirror_cnt += 1
                    copies_c[neg_lab_names[trip]] += 1
                species_c[row["m"]] += 1
                Q_vals.add(fr(charges.electric(v)))
                HML_vals.add(fr(hml_form(v)))
                cols_c.add(charges.colour(v))
            orbits.append({
                "size": len(orb),
                "matter_count": matter_cnt,
                "mirror_count": mirror_cnt,
                "copies": dict(sorted(copies_c.items())),
                "species": dict(sorted(species_c.items())),
                "Q_values": sorted(Q_vals, key=lambda s: float(F(s))),
                "HML_values": sorted(HML_vals, key=lambda s: float(F(s))),
                "colour_count": len(cols_c),
            })

        orbits.sort(key=lambda o: (-o["size"], sorted(o["copies"].keys()), [str(x) for x in o["Q_values"]]))
        orbit_size_dist = Counter(o["size"] for o in orbits)

        return {
            "name": name,
            "generator_count": len(sub_roots),
            "generators_abc": [list(d["abc"]) for d in sub_roots],
            "root_subsystem_total_roots": len(root_orb),
            "root_subsystem_pos_roots": len(pos_sub),
            "simple_roots_rank": len(simple_sub),
            "simple_roots": [list(r) for r in simple_sub],
            "simple_cartan_matrix": cartan_sub,
            "simple_dynkin_degrees": degs,
            "group_order_W_E8": group_order,
            "mod2_image_order_O8_2": mod2_order,
            "element_orders": {str(k): v for k, v in sorted(elem_orders.items())},
            "preserves_128_matter_mirror": preserves_PF,
            "preserves_Q_on_128": preserves_Q,
            "preserves_HML_on_128": preserves_HML,
            "orbit_count_on_128": len(orbits),
            "orbit_size_dist_on_128": {str(k): v for k, v in sorted(orbit_size_dist.items())},
            "orbits_on_128": orbits,
        }

    neutral_roots = [d for d in hd_roots if d["Q"] == 0]
    charged_roots = [d for d in hd_roots if d["Q"] in (-1, 1)]
    assert len(neutral_roots) == 4 and len(charged_roots) == 4

    H8_info = analyze_reflection_subgroup(hd_roots, "H_8")
    H_neut_info = analyze_reflection_subgroup(neutral_roots, "H_neutral")
    H_chg_info = analyze_reflection_subgroup(charged_roots, "H_charged")

    return {
        "hd_roots": [
            {
                "abc": list(d["abc"]),
                "root": list(d["root"]),
                "T3": fr(d["T3"]),
                "Y": fr(d["Y"]),
                "Q": fr(d["Q"]),
                "HML": fr(d["HML"]),
            }
            for d in hd_roots
        ],
        "gram_8x8": gram_8x8,
        "H_8": H8_info,
        "H_neutral": H_neut_info,
        "H_charged": H_chg_info,
    }


# ===========================================================================
# PART 1B: Exact subgroups <J(o)> in G_E8 <= SO(16)
# ===========================================================================
def run_part1b(ctx, U_exact):
    cosets = ctx["cosets"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    coset_mats_q2 = {c: q2_mat_from_int(sp_to_mat(rho_B_q_coset[c])) for c in cosets}
    coset_key_map = {}
    for c in cosets:
        M = coset_mats_q2[c]
        coset_key_map[q2_key(M)] = (1, c)
        coset_key_map[q2_key(q2_mat_neg(M))] = (-1, c)

    def identify_in_2_1_8(M_q2):
        return coset_key_map.get(q2_key(M_q2), None)

    coset_nz = {
        c: [(r, col, M[r][col][0]) for r in range(16) for col in range(16) if M[r][col] != Q2_ZERO]
        for c, M in coset_mats_q2.items()
    }
    simple_c_list = [tuple(1 if k == i else 0 for k in range(8)) for i in range(8)]

    def conj_action_on_f2_8(M_q2):
        cols = []
        signs = []
        MT = q2_mat_T(M_q2)
        for c_i in simple_c_list:
            MC = [[None] * 16 for _ in range(16)]
            for r, col, sgn in coset_nz[c_i]:
                if sgn == 1:
                    for a in range(16):
                        MC[a][col] = M_q2[a][r]
                else:
                    for a in range(16):
                        x = M_q2[a][r]
                        MC[a][col] = (-x[0], -x[1])
            conj = q2_mat_mul(MC, MT)
            res = identify_in_2_1_8(conj)
            assert res is not None
            signs.append(res[0])
            cols.append(coset_to_int(res[1]))
        return tuple(cols), signs

    # Build all 256 J(o) matrices and s_{r(o)}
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

    # Also get r(o) in W(E8) for all 256 orientations
    S8_e8 = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]
    S_TH_e8 = e8.mat_of(lambda v: e8.mirror_root(e8.THETA, v))
    S9_e8 = S8_e8 + [S_TH_e8]
    POS_ROOTS = [r for r in e8.ROOTS if e8.height(r) > 0]
    refl_to_pos = {mat_key(e8.mat_of(lambda v, rr=r: e8.mirror_root(rr, v))): r for r in POS_ROOTS}

    def mat_pow_int(M, k):
        res = mat_eye(len(M))
        for _ in range(k):
            res = mat_mul(M, res)
        return res

    J_distinct = {}
    all_111_match_sr_mod2 = True
    cuts_info = {}
    for o, J_dy in J_dy_by_orient.items():
        ord_1 = topo_orders_for_orient(o)
        W9 = mat_eye(8)
        for j in ord_1:
            W9 = mat_mul(S9_e8[j - 1], W9)
        W9_15 = mat_pow_int(W9, 15)
        r_pos = refl_to_pos[mat_key(W9_15)]
        W9_15_mod2 = tuple(sum(((W9_15[r][c] % 2) << r) for r in range(8)) for c in range(8))

        J_q2 = dyadic_to_q2_mat(J_dy)
        k = q2_key(J_q2)
        if k not in J_distinct:
            w_cols, _ = conj_action_on_f2_8(J_q2)
            if w_cols != W9_15_mod2:
                all_111_match_sr_mod2 = False
            o2_eq_o3 = (o[2] == o[3])
            Q_r = charges.electric(r_pos)
            assert (Q_r == 0) == o2_eq_o3
            J_distinct[k] = {
                "J_q2": J_q2,
                "w_cols": w_cols,
                "r_pos": r_pos,
                "o2_eq_o3": o2_eq_o3,
                "Q_r": Q_r,
                "sample_orient": o,
            }
        cuts_info[o] = {"J_key": k, "r_pos": r_pos, "o2_eq_o3": (o[2] == o[3])}

    assert len(J_distinct) == 111
    assert all_111_match_sr_mod2

    J_all = list(J_distinct.values())
    J_neut = [d for d in J_all if d["o2_eq_o3"]]
    J_chg = [d for d in J_all if not d["o2_eq_o3"]]
    assert len(J_neut) == 54 and len(J_chg) == 57

    I16_sp = (tuple(range(16)), (1,) * 16)
    negI16_sp = (tuple(range(16)), (-1,) * 16)

    def subgroup_order_in_G_E8(J_subset, name):
        # Group by w_cols (at most 8 classes)
        by_w = defaultdict(list)
        for d in J_subset:
            by_w[d["w_cols"]].append(d)

        # Pick 1 representative g_0(c) per distinct w_cols
        reps_g0 = {c: lst[0]["J_q2"] for c, lst in by_w.items()}
        w_gens = list(reps_g0.keys())

        # Exact BFS in GL(8, F_2) for Q_img = <w_gens> and transversal rep_q in SO(16)
        I8 = f2_mat_eye()
        Q_trans = {I8: q2_mat_eye(16)}
        q_bfs = deque([I8])
        while q_bfs:
            cur_q = q_bfs.popleft()
            cur_mat = Q_trans[cur_q]
            for w in w_gens:
                nxt_q = f2_mat_mul(w, cur_q)
                if nxt_q not in Q_trans:
                    Q_trans[nxt_q] = q2_mat_mul(reps_g0[w], cur_mat)
                    q_bfs.append(nxt_q)

        # Cross-check Q_img order with Schreier-Sims
        ss_order, ss_orbs, _ = schreier_sims_gl8_f2(w_gens)
        assert ss_order == len(Q_trans)

        # Build Schreier generators of kernel K = G \cap 2^{1+8}_+
        # 1. Ratios g * g_0(w)^{-1} for all g in J_subset
        init_k_gens = []
        for w, lst in by_w.items():
            g0_inv = q2_mat_T(reps_g0[w])
            for d in lst[1:]:
                prod = q2_mat_mul(d["J_q2"], g0_inv)
                res = identify_in_2_1_8(prod)
                assert res is not None
                sgn, c_k = res
                p_sp, s_sp = rho_B_q_coset[c_k]
                init_k_gens.append((p_sp, tuple(sgn * x for x in s_sp)))

        # 2. Schreier generators g_0(w) * rep[q] * rep[w * q]^{-1}
        for q_elt, rep_q in Q_trans.items():
            for w in w_gens:
                wq = f2_mat_mul(w, q_elt)
                rep_wq_inv = q2_mat_T(Q_trans[wq])
                sch = q2_mat_mul(reps_g0[w], q2_mat_mul(rep_q, rep_wq_inv))
                res = identify_in_2_1_8(sch)
                assert res is not None
                sgn, c_k = res
                p_sp, s_sp = rho_B_q_coset[c_k]
                init_k_gens.append((p_sp, tuple(sgn * x for x in s_sp)))

        # Close K <= 2^{1+8}_+ under sp_mul and conjugation by reps_g0
        # Helper: conjugate sp element by M_q2 -> sp element
        def conj_sp_by_g0(M_q2, sp):
            M_sp = sp_to_mat(sp)
            # M_q2 * M_sp * M_q2^T
            perm, signs = sp
            A = [[M_q2[i][perm[j]] if signs[j] == 1 else q2_mat_neg([[M_q2[i][perm[j]]]])[0][0]
                  for j in range(16)] for i in range(16)]
            conj = q2_mat_mul(A, q2_mat_T(M_q2))
            res = identify_in_2_1_8(conj)
            assert res is not None
            sgn, c_k = res
            p_sp, s_sp = rho_B_q_coset[c_k]
            return (p_sp, tuple(sgn * x for x in s_sp))

        K_set = {I16_sp}
        todo = deque(set(init_k_gens))
        reps_list = list(reps_g0.values())
        while todo:
            g = todo.popleft()
            if g in K_set:
                continue
            # Expand subgroup K_set by g (and its powers up to order 4)
            new_elts = []
            cur_list = list(K_set)
            # Close under multiplying by g (since 2-group, BFS with g suffices)
            g_inv = sp_inv(g)
            q_sub = deque(cur_list)
            added = []
            for x in cur_list:
                for step in (g, g_inv):
                    y = sp_mul(step, x)
                    if y not in K_set:
                        K_set.add(y)
                        added.append(y)
                        q_sub.append(y)
            while q_sub:
                x = q_sub.popleft()
                for step in (g, g_inv):
                    y = sp_mul(step, x)
                    if y not in K_set:
                        K_set.add(y)
                        added.append(y)
                        q_sub.append(y)
            # Conjugate the single new generator g by every g0 in reps_list
            for M_g0 in reps_list:
                cg = conj_sp_by_g0(M_g0, g)
                if cg not in K_set:
                    todo.append(cg)

        # Verify closure under all init_k_gens and conjugation of final basis
        for kg in init_k_gens:
            assert kg in K_set

        # Inspect K_set structure
        has_neg_I = (negI16_sp in K_set)
        # Identify cosets in K_set
        K_cosets = set()
        for sp in K_set:
            res = identify_in_2_1_8(q2_mat_from_int(sp_to_mat(sp)))
            assert res is not None
            K_cosets.add(res[1])
        dim_K_mod_Z, _ = f2_rank(K_cosets)
        assert (len(K_cosets) == (1 << dim_K_mod_Z))

        total_order = len(Q_trans) * len(K_set)
        return {
            "name": name,
            "num_J_generators": len(J_subset),
            "distinct_w_gens_count": len(w_gens),
            "mod2_image_order_Q": len(Q_trans),
            "schreier_sims_orbits_Q": ss_orbs,
            "kernel_K_order_in_2_1_8": len(K_set),
            "kernel_contains_minus_I": has_neg_I,
            "kernel_coset_count_in_F2_8": len(K_cosets),
            "kernel_F2_dim": dim_K_mod_Z,
            "contains_c_PF": (ctx["c_PF"] in K_cosets),
            "total_group_order_in_G_E8": total_order,
            "index_in_G_E8": (512 * 348364800) // total_order,
        }

    res_all = subgroup_order_in_G_E8(J_all, "<J(o) : all 111>")
    res_neut = subgroup_order_in_G_E8(J_neut, "<J(o) : 54 neutral Q=0>")
    res_chg = subgroup_order_in_G_E8(J_chg, "<J(o) : 57 charged Q=+-1>")

    return {
        "all_111_match_sr_mod2": all_111_match_sr_mod2,
        "all_111": res_all,
        "neutral_54": res_neut,
        "charged_57": res_chg,
    }, cuts_info


# ===========================================================================
# PART 2: Full 30-step lifted day U_W9(o)^k across all 4 quadrants
# ===========================================================================
def run_part2(ctx, U_exact, cuts_info):
    P, PH, _, _ = build_tensor_basis_D5_x_A3(ctx, U_exact)
    U_dy = [_dyadic_from_q2(M) for M in U_exact]

    def to_tb(M_q2):
        return qc_mat_mul(PH, qc_mat_mul(qc_mat_from_q2(M_q2), P))

    # Pick 1 canonical representative cut from each of the 4 quadrants (o2==o3, b)
    # Use bip_orient for (True, 0), and lexicographically smallest for the other 3
    bip_orient = (0, 1, 0, 0, 1, 0, 1, 0)
    quad_reps = {}
    for o in sorted(cuts_info.keys()):
        r_pos = cuts_info[o]["r_pos"]
        o2_eq_o3 = cuts_info[o]["o2_eq_o3"]
        b = r_pos[4] - 2
        qk = (o2_eq_o3, b)
        if qk not in quad_reps:
            quad_reps[qk] = o
    quad_reps[(True, 0)] = bip_orient

    CP_2_S0 = (Q2_ONE, (F(-1), F(0)), Q2_ZERO)
    CP_2_BELL = (Q2_ONE, (F(-1), F(0)), (F(1, 4), F(0)))
    LN2 = math.log(2.0)

    def fast_2x8_entropy(vec16, row_fn):
        Psi = [[], []]
        for idx in range(16):
            Psi[row_fn(idx)].append(vec16[idx])
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
        tr = qc_to_q2(qc_add(R[0][0], R[1][1]))
        det = qc_to_q2(qc_sub(qc_mul(R[0][0], R[1][1]), qc_mul(R[0][1], R[1][0])))
        assert tr == Q2_ONE
        if det == Q2_ZERO:
            return 1, 0.0, [1.0, 0.0]
        if det == (F(1, 4), F(0)):
            return 2, 1.0, [0.5, 0.5]
        # Exact quadratic formula from tr=1, det
        det_f = q2_to_float(det)
        disc = max(0.0, 1.0 - 4.0 * det_f)
        sd = math.sqrt(disc)
        eigs = sorted([0.5 * (1.0 + sd), 0.5 * (1.0 - sd)], reverse=True)
        rank = 1 if abs(eigs[1]) < 1e-12 else 2
        s = 0.0
        for lam in eigs:
            if lam > 1e-13:
                s -= lam * math.log(lam)
        return rank, round(s / LN2, 12), [round(max(0.0, x), 12) for x in eigs]

    def fast_4x4_D5_entropy(col):
        col_p = permute_vec_2_4_2_to_4_4(col)
        Psi = [[col_p[4 * a + c] for c in range(4)] for a in range(4)]
        R = qc_mat_mul(Psi, qc_mat_conj_T(Psi))
        R2 = qc_mat_mul(R, R)
        tr = qc_to_q2(qc_mat_trace(R))
        tr2 = qc_to_q2(qc_mat_trace(R2))
        assert tr == Q2_ONE
        if tr2 == Q2_ONE:
            return 1, 0.0, [1.0, 0.0, 0.0, 0.0]
        if tr2 == (F(1, 2), F(0)):
            R3_tr = qc_to_q2(qc_mat_trace(qc_mat_mul(R2, R)))
            if R3_tr == (F(1, 4), F(0)):
                info = fast_state_entanglement(col_p, 4, 4)
                if info["rank"] == 2 and tuple(info["eigs"]) == (0.5, 0.5, 0.0, 0.0):
                    return 2, 1.0, [0.5, 0.5, 0.0, 0.0]
        if tr2 == (F(1, 4), F(0)):
            R3_tr = qc_to_q2(qc_mat_trace(qc_mat_mul(R2, R)))
            if R3_tr == (F(1, 16), F(0)):
                info = fast_state_entanglement(col_p, 4, 4)
                if info["rank"] == 4 and tuple(info["eigs"]) == (0.25, 0.25, 0.25, 0.25):
                    return 4, 2.0, [0.25, 0.25, 0.25, 0.25]
        info = fast_state_entanglement(col_p, 4, 4)
        return info["rank"], round(info["entropy"] / LN2, 12), info["eigs"]

    quad_trajectories = []
    for (o2_eq_o3, b) in [(True, 0), (True, 1), (False, 0), (False, 1)]:
        o = quad_reps[(o2_eq_o3, b)]
        ord_1 = topo_orders_for_orient(o)
        r_pos = cuts_info[o]["r_pos"]
        Q_r = charges.electric(r_pos)
        Y_r = charges.hyper_A(r_pos)
        UW9_dy = eval_U_word_dyadic(U_dy, ord_1)
        UW9_q2 = dyadic_to_q2_mat(UW9_dy)
        UW9_tb = to_tb(UW9_q2)

        cur_tb = qc_mat_eye(16)
        steps = []
        nonzero_pf_intermediate = []
        k15_state_details = []

        for k in range(31):
            if k > 0:
                cur_tb = qc_mat_mul(cur_tb, UW9_tb)

            # Check k=30 == +I
            if k == 30:
                assert cur_tb == qc_mat_eye(16)

            s_pf_list = []
            s_a3_list = []
            s_d5_list = []
            s_d50_list = []
            s_d51_list = []
            eigs_sets = {
                "PF_rest": set(),
                "PFD5_A3": set(),
                "D5_PFA3": set(),
                "D50_rest": set(),
                "D51_rest": set(),
            }
            pf_exp_vplus = set()
            pf_exp_vminus = set()

            for idx in range(16):
                col = [cur_tb[r][idx] for r in range(16)]
                r_pf, s_pf, e_pf = fast_2x8_entropy(col, lambda x: (x >> 3) & 1)
                r_a3, s_a3, e_a3 = fast_2x8_entropy(col, lambda x: x & 1)
                r_d5, s_d5, e_d5 = fast_4x4_D5_entropy(col)
                r_d50, s_d50, e_d50 = fast_2x8_entropy(col, lambda x: (x >> 2) & 1)
                r_d51, s_d51, e_d51 = fast_2x8_entropy(col, lambda x: (x >> 1) & 1)

                s_pf_list.append(s_pf)
                s_a3_list.append(s_a3)
                s_d5_list.append(s_d5)
                s_d50_list.append(s_d50)
                s_d51_list.append(s_d51)

                eigs_sets["PF_rest"].add(tuple(e_pf))
                eigs_sets["PFD5_A3"].add(tuple(e_a3))
                eigs_sets["D5_PFA3"].add(tuple(e_d5))
                eigs_sets["D50_rest"].add(tuple(e_d50))
                eigs_sets["D51_rest"].add(tuple(e_d51))

                # Exact <psi_k | P_F | psi_k> in Q(sqrt(2))
                w_plus = Q2_ZERO
                w_minus = Q2_ZERO
                for r in range(8):
                    w_plus = q2_add(w_plus, qc_to_q2(qc_mul(qc_conj(col[r]), col[r])))
                for r in range(8, 16):
                    w_minus = q2_add(w_minus, qc_to_q2(qc_mul(qc_conj(col[r]), col[r])))
                pf_exp = q2_sub(w_plus, w_minus)
                pf_s = q2_str(pf_exp)

                if idx < 8:
                    pf_exp_vplus.add(pf_s)
                else:
                    pf_exp_vminus.add(pf_s)

                if k not in (0, 15, 30) and pf_exp != Q2_ZERO:
                    nonzero_pf_intermediate.append({"k": k, "state_idx": idx, "PF_exp": pf_s})

                if k == 15:
                    k15_state_details.append({
                        "state_idx": idx,
                        "pf_a0_a1_b": [idx >> 3, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1],
                        "PF_exp": pf_s,
                        "S_bits": {
                            "PF_rest": s_pf,
                            "PFD5_A3": s_a3,
                            "D5_PFA3": s_d5,
                            "D50_rest": s_d50,
                            "D51_rest": s_d51,
                        },
                    })

            steps.append({
                "k": k,
                "mean_S_bits": {
                    "PF_rest": round(sum(s_pf_list) / 16.0, 12),
                    "PFD5_A3": round(sum(s_a3_list) / 16.0, 12),
                    "D5_PFA3": round(sum(s_d5_list) / 16.0, 12),
                    "D50_rest": round(sum(s_d50_list) / 16.0, 12),
                    "D51_rest": round(sum(s_d51_list) / 16.0, 12),
                },
                "all_16_identical_spectra": all(len(v) == 1 for v in eigs_sets.values()),
                "eigs_sample": {key: [list(x) for x in sorted(val)] for key, val in eigs_sets.items()},
                "PF_exp_Vplus_set": sorted(pf_exp_vplus),
                "PF_exp_Vminus_set": sorted(pf_exp_vminus),
            })

        quad_trajectories.append({
            "quadrant_o2eqo3_b": [o2_eq_o3, b],
            "Q_r": fr(Q_r),
            "Y_r": fr(Y_r),
            "orient": list(o),
            "r_pos": list(r_pos),
            "is_bip_control": (o == bip_orient),
            "U_W9_pow30_eq_I": True,
            "nonzero_PF_exp_at_k_not_0_15_30_count": len(nonzero_pf_intermediate),
            "nonzero_PF_exp_intermediate_samples": nonzero_pf_intermediate[:10],
            "k15_Vplus_PF_set": steps[15]["PF_exp_Vplus_set"],
            "k15_Vminus_PF_set": steps[15]["PF_exp_Vminus_set"],
            "k15_mean_S_bits": steps[15]["mean_S_bits"],
            "steps": steps,
        })

    return quad_trajectories


# ===========================================================================
# PART 3: Universal Tits double-cover lifts n_{r(a,b,c)} on all 240 roots
# ===========================================================================
def run_part3(sm_data):
    RO = e8.ROOTS
    IDX = e8.INDEX
    sm_rows = sm_data["rows"]
    LAB = standard_model.LAB
    lab_names = {LAB[i]: f"C{i+1}" for i in range(4)}
    neg_lab_names = {tuple(-x for x in LAB[i]): f"-C{i+1}" for i in range(4)}

    def tri(z):
        return (z * (z + 1)) // 2

    def B8(a, b):
        return -(a[0] * b[2] + a[1] * b[3] + a[2] * b[3] + a[3] * b[4] +
                 a[4] * b[5] + a[5] * b[6] + a[6] * b[7])

    def p8(i, x):
        return e8.pair(e8.node(i), x)

    def b8(i, x):
        return B8(e8.node(i), x)

    def n8(i, st):
        x, e = st
        p = p8(i, x)
        b = b8(i, x)
        return (e8.mirror_node(i, x), (e + tri(p) + p * b) % 2)

    def n8_inv(i, st):
        x, e = st
        p = p8(i, x)
        b = b8(i, x)
        return (e8.mirror_node(i, x), (e + tri(-p) + p * b) % 2)

    def nRoot8(r, c, st):
        x, e = st
        p = e8.pair(r, x)
        nx = tuple(xi - p * ri for xi, ri in zip(x, r))
        ne = (e + tri(p) + p * B8(r, x) + tri(p - 1) * B8(r, r) + p * c) % 2
        return (nx, ne)

    def PF_tits(st):
        cur = st
        cur = n8(4, n8(4, cur))
        cur = n8(1, n8(1, cur))
        return cur

    # Precompute all 480 signed root states (v, e)
    ALL_480 = [(v, e) for v in RO for e in (0, 1)]

    # Baseline check of n8 relations and PF_eq on all 480 states
    for st in ALL_480:
        v, e = st
        assert PF_tits(st) == (v, (e + v[5]) % 2)
        for i in range(8):
            assert n8_inv(i, n8(i, st)) == st
            assert n8(i, n8_inv(i, st)) == st
            s2 = n8(i, n8(i, st))
            assert s2 == (v, (e + p8(i, v)) % 2)
            assert n8(i, n8(i, s2)) == st
            for j in range(i + 1, 8):
                cij = e8.CARTAN[i][j]
                if cij == 0:
                    assert n8(i, n8(j, st)) == n8(j, n8(i, st))
                else:
                    assert cij == -1
                    assert n8(i, n8(j, n8(i, st))) == n8(j, n8(i, n8(j, st)))

    # BFS on RO to find shortest Weyl word from a simple root e_j to each root
    simple_set = {e8.node(j): j for j in range(8)}
    parent = {}
    q = deque()
    for node_v, j in simple_set.items():
        parent[node_v] = ([], j)
        q.append(node_v)
    while q:
        cur = q.popleft()
        w_cur, j_cur = parent[cur]
        for i in range(8):
            nxt = e8.mirror_node(i, cur)
            if nxt not in parent:
                parent[nxt] = ([i] + w_cur, j_cur)  # apply w[0] after w[1..]
                q.append(nxt)
    assert len(parent) == 240

    def apply_nr_word(w_list, j_base, st):
        # n_{w[0]} ... n_{w[-1]} n_{j_base} n_{w[-1]}^{-1} ... n_{w[0]}^{-1} (st)
        cur = st
        for i in w_list:
            cur = n8_inv(i, cur)
        cur = n8(j_base, cur)
        for i in reversed(w_list):
            cur = n8(i, cur)
        return cur

    def apply_nr_word_inv(w_list, j_base, st):
        cur = st
        for i in w_list:
            cur = n8_inv(i, cur)
        cur = n8_inv(j_base, cur)
        for i in reversed(w_list):
            cur = n8(i, cur)
        return cur

    def op_on_480(fn):
        return tuple(fn(st) for st in ALL_480)

    def compose_op(opA, opB):
        # opA(opB(st)) where ALL_480 index of (v, e) is 2 * IDX[v] + e
        return tuple(opA[2 * IDX[v] + e] for (v, e) in opB)

    I_480 = tuple(ALL_480)
    negI_480 = tuple((v, e ^ 1) for (v, e) in ALL_480)
    PF_480 = op_on_480(PF_tits)

    # Identify matter (64) and mirror (64) root indices
    matter_roots = [r for r in RO if (r[5], r[6], r[7]) in lab_names]
    mirror_roots = [r for r in RO if (r[5], r[6], r[7]) in neg_lab_names]
    assert len(matter_roots) == 64 and len(mirror_roots) == 64

    hd_lifts = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                r = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)
                w_list, j_base = parent[r]
                # Verify Weyl word sends e_{j_base} to r
                v_chk = e8.node(j_base)
                for i in reversed(w_list):
                    v_chk = e8.mirror_node(i, v_chk)
                assert v_chk == r

                op_word = op_on_480(lambda st, wl=w_list, jb=j_base: apply_nr_word(wl, jb, st))
                op_word_inv = op_on_480(lambda st, wl=w_list, jb=j_base: apply_nr_word_inv(wl, jb, st))
                assert compose_op(op_word, op_word_inv) == I_480
                assert compose_op(op_word_inv, op_word) == I_480

                # Match nRoot8(r, c_r) for c_r in {0, 1}
                op_c0 = op_on_480(lambda st, rr=r: nRoot8(rr, 0, st))
                op_c1 = op_on_480(lambda st, rr=r: nRoot8(rr, 1, st))
                if op_word == op_c0:
                    c_r = 0
                elif op_word == op_c1:
                    c_r = 1
                else:
                    raise AssertionError(f"Word did not match nRoot8 for {r}")

                # Verify n_r^2(v, e) == (v, (e + pair8(v, r)) % 2) and n_r^4 == +I on all 480
                op_sq = compose_op(op_word, op_word)
                op_p4 = compose_op(op_sq, op_sq)
                assert op_p4 == I_480
                for idx_480, (v, e) in enumerate(ALL_480):
                    assert op_sq[idx_480] == (v, (e + e8.pair(v, r)) % 2)

                # Commutes with P_F on all 480?
                commutes_PF = (compose_op(op_word, PF_480) == compose_op(PF_480, op_word))
                assert commutes_PF

                # Inspect on 64 matter and 64 mirror roots
                moved_matter_sq_minus1 = 0
                fixed_matter_sq_plus1 = 0
                fixed_matter_first_power_signs = Counter()
                moved_matter_first_power_signs = Counter()
                moved_mirror_sq_minus1 = 0
                fixed_mirror_sq_plus1 = 0

                for v in matter_roots:
                    idx0 = 2 * IDX[v]
                    v1, e1 = op_word[idx0]
                    _, e2 = op_sq[idx0]
                    pr = e8.pair(v, r)
                    row = sm_rows[IDX[v]]
                    copy_lbl = lab_names[(v[5], v[6], v[7])]
                    if pr == 0:
                        assert v1 == v and e2 == 0
                        fixed_matter_sq_plus1 += 1
                        fixed_matter_first_power_signs["+1" if e1 == 0 else "-1"] += 1
                    else:
                        assert pr in (-1, 1) and v1 != v and e2 == 1
                        moved_matter_sq_minus1 += 1
                        moved_matter_first_power_signs[(copy_lbl, pr, row["m"], "+1" if e1 == 0 else "-1")] += 1

                for v in mirror_roots:
                    idx0 = 2 * IDX[v]
                    v1, e1 = op_word[idx0]
                    _, e2 = op_sq[idx0]
                    pr = e8.pair(v, r)
                    if pr == 0:
                        assert v1 == v and e2 == 0
                        fixed_mirror_sq_plus1 += 1
                    else:
                        assert pr in (-1, 1) and v1 != v and e2 == 1
                        moved_mirror_sq_minus1 += 1

                assert moved_matter_sq_minus1 == 32 and fixed_matter_sq_plus1 == 32
                assert moved_mirror_sq_minus1 == 32 and fixed_mirror_sq_plus1 == 32

                hd_lifts.append({
                    "abc": (a, b, c),
                    "root": r,
                    "Q": int(charges.electric(r)),
                    "word_to_r": w_list,
                    "base_node_j": j_base,
                    "word_c_r": c_r,
                    "commutes_PF_all_480": commutes_PF,
                    "n_r_sq_minus1_on_32_moved_matter": True,
                    "n_r_sq_plus1_on_32_fixed_matter": True,
                    "fixed_matter_first_power_signs": dict(fixed_matter_first_power_signs),
                    "moved_matter_sign_summary_by_copy_pair": {
                        f"{k[0]} (p={k[1]:+d}, {k[2]}, sgn={k[3]})": v
                        for k, v in sorted(moved_matter_first_power_signs.items())
                    },
                    "op_word": op_word,
                    "op_word_inv": op_word_inv,
                    "op_c0": op_c0,
                    "op_c1": op_c1,
                })

    # 8x8 commutator / braid / product order table among the 8 word-constructed lifts
    pair_relations = []
    orth_all_commute_plus1 = True
    pair_p1_braid_check = True
    pair_m1_braid_check = True
    neutral_comm_summary = Counter()
    all_pair_summary = Counter()

    def classify_torus_op(op):
        if op == I_480:
            return "+I"
        if op == negI_480:
            return "-I"
        # Check if pure sign twist (v, e) -> (v, e ^ sign(v))
        if all(op[2 * i][0] == RO[i] for i in range(240)):
            diff_roots = sum(1 for i in range(240) if op[2 * i][1] == 1)
            return f"torus_twist({diff_roots}/240 roots)"
        return "non_torus"

    def op_order(op):
        cur = op
        k = 1
        while cur != I_480:
            cur = compose_op(op, cur)
            k += 1
            if k > 100:
                return None
        return k

    for i, li in enumerate(hd_lifts):
        for j, lj in enumerate(hd_lifts):
            ri, rj = li["root"], lj["root"]
            pr = int(e8.pair(ri, rj))
            ni, ni_inv = li["op_word"], li["op_word_inv"]
            nj, nj_inv = lj["op_word"], lj["op_word_inv"]

            # Commutator [ni, nj] = ni * nj * ni_inv * nj_inv
            comm = compose_op(ni, compose_op(nj, compose_op(ni_inv, nj_inv)))
            comm_lbl = classify_torus_op(comm)
            ord_prod = op_order(compose_op(ni, nj))

            # Check braid relations
            # For pair == -1: ni nj ni == nj ni nj ?
            b_plus = (compose_op(ni, compose_op(nj, ni)) == compose_op(nj, compose_op(ni, nj)))
            # For pair == +1: ni nj_inv ni == nj_inv ni nj_inv ? (since pair(ri, -rj) = -1)
            b_inv = (compose_op(ni, compose_op(nj_inv, ni)) == compose_op(nj_inv, compose_op(ni, nj_inv)))
            # Also check ni nj_inv ni == nj ni nj_inv ? (Wait: s_1 s_2 s_1 = s_2 s_1 s_2!)
            # Check what ratio exists if b_plus / b_inv fails up to -I or torus
            ratio_b_plus = compose_op(
                compose_op(ni, compose_op(nj, ni)),
                compose_op(nj_inv, compose_op(ni_inv, nj_inv)),
            )
            ratio_b_inv = compose_op(
                compose_op(ni, compose_op(nj_inv, ni)),
                compose_op(nj, compose_op(ni_inv, nj)),
            )

            if pr == 0 and comm != I_480:
                orth_all_commute_plus1 = False
            if pr == 1 and not b_inv:
                pair_p1_braid_check = False
            if pr == -1 and not b_plus:
                pair_m1_braid_check = False

            if i <= j:
                all_pair_summary[(pr, comm_lbl, ord_prod, b_plus, b_inv,
                                  classify_torus_op(ratio_b_plus), classify_torus_op(ratio_b_inv))] += 1
                if li["Q"] == 0 and lj["Q"] == 0:
                    neutral_comm_summary[(pr, comm_lbl, ord_prod, b_plus, b_inv,
                                          classify_torus_op(ratio_b_plus), classify_torus_op(ratio_b_inv))] += 1

            pair_relations.append({
                "i_abc": list(li["abc"]),
                "j_abc": list(lj["abc"]),
                "pair8": pr,
                "commutator_ni_nj": comm_lbl,
                "order_ni_nj": ord_prod,
                "braid_ni_nj_ni_eq_nj_ni_nj": b_plus,
                "braid_ni_njinv_ni_eq_njinv_ni_njinv": b_inv,
                "ratio_braid_plus": classify_torus_op(ratio_b_plus),
                "ratio_braid_inv": classify_torus_op(ratio_b_inv),
            })

    # Also test c_i, c_j in {0, 1} independence for orthogonal pairs, and check braid for all (c_i, c_j)
    orth_c_indep = True
    for i, li in enumerate(hd_lifts):
        for j, lj in enumerate(hd_lifts):
            if e8.pair(li["root"], lj["root"]) == 0:
                for ci in (0, 1):
                    for cj in (0, 1):
                        oi = li["op_c0"] if ci == 0 else li["op_c1"]
                        oj = lj["op_c0"] if cj == 0 else lj["op_c1"]
                        if compose_op(oi, oj) != compose_op(oj, oi):
                            orth_c_indep = False

    # Compute exact group order of <n_{r(a,b,c)}> acting faithfully on the 480 signed root states!
    # Also check <n_{r(a,b,c)} : Q = 0>
    def tits_subgroup_order(lifts_subset):
        gens = [d["op_word"] for d in lifts_subset] + [d["op_word_inv"] for d in lifts_subset]
        seen = {I_480}
        q_t = deque([I_480])
        while q_t:
            cur = q_t.popleft()
            for g in gens:
                nxt = compose_op(g, cur)
                if nxt not in seen:
                    seen.add(nxt)
                    q_t.append(nxt)
                    if len(seen) > 10000:
                        return None, False
        return len(seen), (negI_480 in seen)

    ord_tits_neut, negI_tits_neut = tits_subgroup_order([d for d in hd_lifts if d["Q"] == 0])
    ord_tits_chg, negI_tits_chg = tits_subgroup_order([d for d in hd_lifts if d["Q"] != 0])
    ord_tits_all, negI_tits_all = tits_subgroup_order(hd_lifts)

    clean_lifts = []
    for d in hd_lifts:
        clean_lifts.append({k: v for k, v in d.items() if not k.startswith("op_")})

    return {
        "hd_lifts": clean_lifts,
        "orthogonal_pairs_all_commute_plusI": orth_all_commute_plus1,
        "orthogonal_pairs_commute_for_all_c_choices": orth_c_indep,
        "pair_p1_braid_ni_njinv_ni_exact": pair_p1_braid_check,
        "pair_m1_braid_ni_nj_ni_exact": pair_m1_braid_check,
        "all_pair_summary_i_le_j": [
            {
                "pair8": k[0],
                "commutator": k[1],
                "order_ni_nj": k[2],
                "braid_plus": k[3],
                "braid_inv": k[4],
                "ratio_braid_plus": k[5],
                "ratio_braid_inv": k[6],
                "count": cnt,
            }
            for k, cnt in sorted(all_pair_summary.items())
        ],
        "neutral_Q0_pair_summary_i_le_j": [
            {
                "pair8": k[0],
                "commutator": k[1],
                "order_ni_nj": k[2],
                "braid_plus": k[3],
                "braid_inv": k[4],
                "ratio_braid_plus": k[5],
                "ratio_braid_inv": k[6],
                "count": cnt,
            }
            for k, cnt in sorted(neutral_comm_summary.items())
        ],
        "tits_subgroup_orders_on_480": {
            "T_8_all": {"order": ord_tits_all, "contains_minus_I": negI_tits_all},
            "T_neutral": {"order": ord_tits_neut, "contains_minus_I": negI_tits_neut},
            "T_charged": {"order": ord_tits_chg, "contains_minus_I": negI_tits_chg},
        },
        "pair_relations_8x8": pair_relations,
    }


def main():
    t0 = time.time()
    os.makedirs("<local-path>", exist_ok=True)
    sm_data = standard_model.build()
    ctx = build_basis_B_and_U1_to_8()
    U_exact = build_U1_to_U9(ctx)

    p1a = run_part1a(sm_data)
    t1 = time.time()
    print(f"[t={t1 - t0:.2f}s] Part 1a complete: |H_8|={p1a['H_8']['group_order_W_E8']}, "
          f"|H_neut|={p1a['H_neutral']['group_order_W_E8']}, |H_chg|={p1a['H_charged']['group_order_W_E8']}",
          flush=True)

    p1b, cuts_info = run_part1b(ctx, U_exact)
    t2 = time.time()
    print(f"[t={t2 - t0:.2f}s] Part 1b complete: |<J all 111>|={p1b['all_111']['total_group_order_in_G_E8']}, "
          f"|<J neut 54>|={p1b['neutral_54']['total_group_order_in_G_E8']}, "
          f"|<J chg 57>|={p1b['charged_57']['total_group_order_in_G_E8']}",
          flush=True)

    p2 = run_part2(ctx, U_exact, cuts_info)
    t3 = time.time()
    print(f"[t={t3 - t0:.2f}s] Part 2 complete: 4 quadrant trajectories k=0..30", flush=True)

    p3 = run_part3(sm_data)
    t4 = time.time()
    print(f"[t={t4 - t0:.2f}s] Part 3 complete: Tits double-cover lifts on 480 states", flush=True)

    results = {
        "runtime_seconds": round(t4 - t0, 3),
        "part1a_W_E8_weakpair_subgroups": p1a,
        "part1b_G_E8_J_subgroups": p1b,
        "part2_quadrant_30step_entanglement_and_PF": p2,
        "part3_tits_double_cover_weakpair": p3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print("\n=== PART 1A SUMMARY (W(E8)) ===")
    print("  gram_8x8:", p1a["gram_8x8"])
    for k in ("H_8", "H_neutral", "H_charged"):
        d = p1a[k]
        print(f"  {k}: order={d['group_order_W_E8']}, mod2={d['mod2_image_order_O8_2']}, "
              f"roots={d['root_subsystem_total_roots']} ({d['root_subsystem_pos_roots']}+), "
              f"rank={d['simple_roots_rank']}, degs={d['simple_dynkin_degrees']}, "
              f"preserves_Q={d['preserves_Q_on_128']}, preserves_HML={d['preserves_HML_on_128']}, "
              f"orbits_128={d['orbit_size_dist_on_128']}")
        print(f"    cartan={d['simple_cartan_matrix']}")
        for orb in d["orbits_on_128"]:
            print(f"    orb size={orb['size']} (m={orb['matter_count']}, mir={orb['mirror_count']}) "
                  f"Q={orb['Q_values']} HML={orb['HML_values']} copies={orb['copies']} sp={orb['species']}")

    print("\n=== PART 1B SUMMARY (G_E8 <= SO(16)) ===")
    print("  all_111_match_sr_mod2:", p1b["all_111_match_sr_mod2"])
    for k in ("all_111", "neutral_54", "charged_57"):
        print(" ", k, ":", p1b[k])

    print("\n=== PART 2 SUMMARY (30-STEP DAY TRAJECTORIES) ===")
    for qt in p2:
        print(f"  Quadrant {qt['quadrant_o2eqo3_b']} (Q={qt['Q_r']}, Y={qt['Y_r']}): "
              f"orient={qt['orient']}, r={qt['r_pos']}, "
              f"nonzero_PF_interm={qt['nonzero_PF_exp_at_k_not_0_15_30_count']}, "
              f"k15_PF+={qt['k15_Vplus_PF_set']}, k15_PF-={qt['k15_Vminus_PF_set']}, "
              f"k15_S={qt['k15_mean_S_bits']}")
        for s in qt["steps"]:
            ms = s["mean_S_bits"]
            print(f"    k={s['k']:2d} | PF|rest={ms['PF_rest']:.3f} PFD5|A3={ms['PFD5_A3']:.3f} "
                  f"D5|PFA3={ms['D5_PFA3']:.3f} D50|r={ms['D50_rest']:.3f} D51|r={ms['D51_rest']:.3f} | "
                  f"id={s['all_16_identical_spectra']} | <PF>+={s['PF_exp_Vplus_set']} <PF>-={s['PF_exp_Vminus_set']}")

    print("\n=== PART 3 SUMMARY (TITS DOUBLE COVER) ===")
    print("  orth_all_commute_plusI:", p3["orthogonal_pairs_all_commute_plusI"],
          "| all_c_indep:", p3["orthogonal_pairs_commute_for_all_c_choices"])
    print("  pair_p1_braid_inv:", p3["pair_p1_braid_ni_njinv_ni_exact"],
          "| pair_m1_braid_plus:", p3["pair_m1_braid_ni_nj_ni_exact"])
    print("  tits_subgroup_orders_on_480:", p3["tits_subgroup_orders_on_480"])
    print("  all_pair_summary_i_le_j:", p3["all_pair_summary_i_le_j"])
    print("  neutral_Q0_pair_summary_i_le_j:", p3["neutral_Q0_pair_summary_i_le_j"])
    for hl in p3["hd_lifts"]:
        print(f"  abc={hl['abc']} Q={hl['Q']} word={hl['word_to_r']} j={hl['base_node_j']} c_r={hl['word_c_r']} "
              f"commPF={hl['commutes_PF_all_480']} fixed_sgn={hl['fixed_matter_first_power_signs']}")


if __name__ == "__main__":
    main()
