"""Run 1550 (Wave 15A):
1. E_{10} A_9 (SL(10), deleting node 2) level decomposition pushed to l = 9.
2. E_{10} D_5 x A_4 (deleting node 6, l = n_6), E_7 x A_2 (deleting node 8, l = n_8),
   and E_8 x A_1 (deleting node 9, l = n_9).
3. O(8, C) root-sum bucket cancellation & D_4-quadruple test on D_{gauge}(k) (56 P_F=+1 roots)
   and full E_8 (120 positive roots), plus V_+ vs V_- spectrum and linear t -> 0 limit.

Clean crystal only: tower/ and sims/run1512, run1543, run1547.
Pure Python 3.9 stdlib only (no numpy, no sympy).
"""
import cmath
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    build_basis_B_and_U1_to_8,
    charpoly_int,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_to_mat,
)
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs  # noqa: E402
from sims.run1547.run import (  # noqa: E402
    A9_DEL,
    C10,
    G_NODES,
    INV_CA9_10,
    a9_anti,
    a9_G_to_v10,
    a9_to_gl10,
    a9_weyl_orbit_v10,
    distinct_permutations,
    enumerate_dominant_a9_bound,
    enumerate_dominant_sub_bound,
    freudenthal_a9_dominant,
    freudenthal_sub_dominant,
    generate_pos_roots_sub,
    half_sq8,
    invert_matrix_exact,
    k10_orbit_label,
    nrm10,
    pair10,
    peterson_rhs_generic,
    pf_parity,
    pf_parity_checked,
    slice_e8_and_web_by_level,
    sub_anti,
    sub_orbit,
    to_web,
)


# ---------------------------------------------------------------------------
# Part 1: E_{10} A_9 (SL(10)) level decomposition pushed to l = 9
# ---------------------------------------------------------------------------

def run_part1_a9(max_level_target=9):
    print(f"=== PART 1: E_10 A_9 (SL(10)) Level Decomposition (l = 0..{max_level_target}) ===")
    t0_all = time.time()
    c_dict = {l: {} for l in range(max_level_target + 1)}
    mult_vec = {l: {} for l in range(max_level_target + 1)}
    mult_dom = {l: {} for l in range(max_level_target + 1)}
    level_irreps = {}
    level_timings = {}

    t0 = time.time()
    a9_roots = []
    for a in range(9):
        for b in range(a, 9):
            v = [0] * 10
            for k in range(a, b + 1):
                v[G_NODES[k]] = 1
            v = tuple(v)
            assert nrm10(v) == 2
            a9_roots.append(v)
            c_dict[0][v] = F(1)
            mult_vec[0][v] = 1
            for d in range(2, 24):
                c_dict[0][tuple(d * c for c in v)] = F(1, d)
    assert len(a9_roots) == 45
    level_timings[0] = round(time.time() - t0, 4)
    print(f"l = 0: {len(a9_roots)} A_9 positive roots [{level_timings[0]:.3f}s]")

    for l in range(1, max_level_target + 1):
        tl = time.time()
        bound10 = 20 + l * l
        tenality = (-7 * l) % 10
        dom_cands = enumerate_dominant_a9_bound(bound10, tenality)

        cand_info = []
        for p_G in dom_cands:
            p_anti = a9_anti(p_G)
            v_anti = a9_G_to_v10(l, p_anti)
            assert v_anti is not None and all(x >= 0 for x in v_anti)
            nv = nrm10(v_anti)
            assert nv <= 2 and nv % 2 == 0
            cand_info.append((sum(v_anti), -nv, p_G, v_anti, nv))

        cand_info.sort()

        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u in mult_vec[l_sub]:
                    if nrm10(u) == 2:
                        nu = tuple(d * c for c in u)
                        c_dict[l][nu] = F(1, d)

        for h_anti, _, p_G, v_anti, nv in cand_info:
            if v_anti == (0, 1, 0, 0, 0, 0, 0, 0, 0, 0):
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0
                rhs = peterson_rhs_generic(l, v_anti, c_dict)
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad A9 mult {m_exact} at l={l}, p_G={p_G}"
                )
                m_val = int(m_exact)

            mult_dom[l][p_G] = m_val
            if c_val != 0 or m_val > 0:
                orb = a9_weyl_orbit_v10(l, p_G)
                for w in orb:
                    if c_val != 0:
                        c_dict[l][w] = c_val
                    if m_val > 0:
                        mult_vec[l][w] = m_val

        rem = Counter(mult_dom[l])
        ordered_p = sorted(
            [p_G for p_G in dom_cands if rem[p_G] > 0],
            key=lambda p: (sum(a9_G_to_v10(l, p)), p),
            reverse=True,
        )
        # Cache orbit statistics for each dominant weight q at level l
        orb_stats_cache = {}

        def get_orb_stats(q):
            if q in orb_stats_cache:
                return orb_stats_cache[q]
            vq_orb = a9_weyl_orbit_v10(l, q)
            nq = nrm10(vq_orb[0])
            q_k10 = k10_orbit_label(vq_orb[0])[0] if nq <= 0 else None
            q_pf_p = sum(1 for w in vq_orb if pf_parity(w) == 1)
            q_pf_m = len(vq_orb) - q_pf_p
            res = (nq, q_k10, q_pf_p, q_pf_m, len(vq_orb))
            orb_stats_cache[q] = res
            return res

        irreps = []
        for p_G in ordered_p:
            outer = rem[p_G]
            if outer == 0:
                continue
            assert outer > 0
            irr_mults, wdim = freudenthal_a9_dominant(p_G)
            for q_G, inner_m in irr_mults.items():
                rem[q_G] -= outer * inner_m
                assert rem[q_G] >= 0
            v_dom = a9_G_to_v10(l, p_G)
            nv = nrm10(v_dom)
            hw_k10, _, _, _ = k10_orbit_label(v_dom) if nv <= 0 else (None, nv, 0, None)

            pf_irrep = None
            dom_weights_info = []
            if nv <= 0 or l >= 7:
                pf_plus = 0
                pf_minus = 0
                for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(a9_G_to_v10(l, kv[0])), kv[0])):
                    nq, q_k10, q_pf_p, q_pf_m, orb_sz = get_orb_stats(q)
                    pf_plus += im * q_pf_p
                    pf_minus += im * q_pf_m
                    dom_weights_info.append({
                        "q_G": list(q),
                        "q_B": list(reversed(q)),
                        "inner_mult": im,
                        "orbit_size": orb_sz,
                        "nrm": nq,
                        "M2": -nq,
                        "K10_orbit": q_k10,
                        "P_F_orbit_split": {"+1": q_pf_p, "-1": q_pf_m},
                        "root_mult_total": mult_dom[l].get(q, 0),
                    })
                assert pf_plus + pf_minus == wdim
                pf_irrep = {"+1": pf_plus, "-1": pf_minus}
            else:
                for q, im in sorted(irr_mults.items(), key=lambda kv: (-nrm10(a9_G_to_v10(l, kv[0])), kv[0])):
                    vq_dom = a9_G_to_v10(l, q)
                    nq = nrm10(vq_dom)
                    dom_weights_info.append({
                        "q_G": list(q),
                        "q_B": list(reversed(q)),
                        "inner_mult": im,
                        "orbit_size": len(distinct_permutations(a9_to_gl10(q))),
                        "nrm": nq,
                        "root_mult_total": mult_dom[l].get(q, 0),
                    })

            irreps.append({
                "p_G": list(p_G),
                "p_B": list(reversed(p_G)),
                "dim": wdim,
                "outer_mult": outer,
                "root_mult_hw": mult_dom[l][p_G],
                "nrm_hw": nv,
                "M2_hw": -nv,
                "K10_orbit_hw": hw_k10,
                "P_F_irrep_split_per_copy": pf_irrep,
                "dominant_weights": dom_weights_info if l >= 8 else [],
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        total_dim_irreps = sum(ir["dim"] * ir["outer_mult"] for ir in irreps)
        total_dim_roots = sum(mult_vec[l].values())
        assert total_dim_irreps == total_dim_roots, f"Dim mismatch at l={l}: {total_dim_irreps} != {total_dim_roots}"
        summary = ", ".join(
            f"{ir['outer_mult']}*{ir['dim']}{ir['p_G']}(M2={ir['M2_hw']})"
            for ir in irreps
        )
        print(
            f"l = {l}: cands={len(dom_cands)}, distinct={len(mult_vec[l])}, "
            f"dim={total_dim_irreps}, irreps=[{summary}] [{level_timings[l]:.3f}s]"
        )

    # Detailed imaginary/timelike K10 summary at l = 7, 8, 9
    imag_summary = {}
    for l in range(7, max_level_target + 1):
        k10_cnt = Counter()
        web_cnt = Counter()
        pf_tot = Counter()
        for v, m in mult_vec[l].items():
            nv = nrm10(v)
            pf = pf_parity_checked(v)
            pf_tot[pf] += m
            if nv <= 0:
                lbl, _, _, _ = k10_orbit_label(v)
                x, L, f = to_web(v)
                hx = half_sq8(x)
                k10_cnt[(nv, lbl, m, pf)] += 1
                if nv < 0:
                    web_cnt[(nv, L, f, hx, m, pf)] += 1
        imag_summary[str(l)] = {
            "total_pf_split": {"+1": pf_tot[1], "-1": pf_tot[-1]},
            "k10_orbits": [
                {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                for (nv, lbl, m, pf), cnt in sorted(k10_cnt.items())
            ],
            "timelike_web_slices": [
                {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "mult_each": m, "P_F": pf, "vec_count": cnt}
                for (nv, L, f, hx, m, pf), cnt in sorted(web_cnt.items())
            ],
        }
        print(f"  l = {l} total P_F split: +1={pf_tot[1]}, -1={pf_tot[-1]}")
        print(f"  l = {l} K10 imaginary orbits: {imag_summary[str(l)]['k10_orbits']}")

    return {
        "timing_total_sec": round(time.time() - t0_all, 4),
        "levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in range(0, max_level_target + 1)
        },
        "imag_summary_7_to_9": imag_summary,
    }


# ---------------------------------------------------------------------------
# Part 2: Generic G1 x G2 maximal regular subalgebra decomposition
# ---------------------------------------------------------------------------

def run_split_subalgebra(
    name,
    del_idx,
    g1_name,
    g1_nodes,
    g1_attach_pos,
    g2_name,
    g2_nodes,
    g2_attach_pos,
    max_level,
    time_budget_extra=None,
):
    """Exact Peterson + Freudenthal decomposition for deleting node del_idx of E_{10} -> G1 x G2."""
    print(f"\n=== PART 2 ({name}): deleting node {del_idx + 1} (l = n_{del_idx + 1}), l = 0..{max_level} ===")
    t0_all = time.time()

    r1, r2 = len(g1_nodes), len(g2_nodes)
    assert r1 + r2 == 9
    assert sorted(g1_nodes + [del_idx] + g2_nodes) == list(range(10))

    C1 = [[C10[g1_nodes[i]][g1_nodes[j]] for j in range(r1)] for i in range(r1)]
    C2 = [[C10[g2_nodes[i]][g2_nodes[j]] for j in range(r2)] for i in range(r2)]
    for i in range(r1):
        assert C10[del_idx][g1_nodes[i]] == (-1 if i == g1_attach_pos else 0)
    for i in range(r2):
        assert C10[del_idx][g2_nodes[i]] == (-1 if i == g2_attach_pos else 0)
    for i in range(r1):
        for j in range(r2):
            assert C10[g1_nodes[i]][g2_nodes[j]] == 0

    inv1_F, det1_F = invert_matrix_exact(C1)
    inv2_F, det2_F = invert_matrix_exact(C2)
    assert det1_F.denominator == 1 and det2_F.denominator == 1
    s1 = int(det1_F)
    s2 = int(det2_F)
    inv1_s = [[int(s1 * inv1_F[i][j]) for j in range(r1)] for i in range(r1)]
    inv2_s = [[int(s2 * inv2_F[i][j]) for j in range(r2)] for i in range(r2)]
    assert all(inv1_s[i][j] > 0 for i in range(r1) for j in range(r1))
    assert all(inv2_s[i][j] > 0 for i in range(r2) for j in range(r2))

    # Schur complement: 2 - (C1^-1)_{a1,a1} - (C2^-1)_{a2,a2} == -1 / (s1 * s2)
    lcm12 = (s1 * s2) // math.gcd(s1, s2)
    m1 = lcm12 // s1
    m2 = lcm12 // s2
    schur_num = 2 * lcm12 - m1 * inv1_s[g1_attach_pos][g1_attach_pos] - m2 * inv2_s[g2_attach_pos][g2_attach_pos]
    assert schur_num < 0
    print(
        f"  det({g1_name})={s1}, det({g2_name})={s2}, "
        f"{lcm12}*nrm10 = {m1}*norm_{s1}(p) + {m2}*norm_{s2}(q) - {-schur_num}*l^2"
    )

    pos_roots_1 = generate_pos_roots_sub(C1)
    pos_roots_2 = generate_pos_roots_sub(C2)
    print(f"  pos roots: {len(pos_roots_1)} ({g1_name}) + {len(pos_roots_2)} ({g2_name}) = {len(pos_roots_1) + len(pos_roots_2)}")

    def norm1(u):
        return sum(u[i] * inv1_s[i][j] * u[j] for i in range(r1) for j in range(r1))

    def norm2(u):
        return sum(u[i] * inv2_s[i][j] * u[j] for i in range(r2) for j in range(r2))

    def to_v10(l, p, q):
        rhs1 = [p[j] + (l if j == g1_attach_pos else 0) for j in range(r1)]
        v1 = []
        for i in range(r1):
            num = sum(inv1_s[i][j] * rhs1[j] for j in range(r1))
            if num % s1 != 0:
                return None
            v1.append(num // s1)
        rhs2 = [q[j] + (l if j == g2_attach_pos else 0) for j in range(r2)]
        v2 = []
        for i in range(r2):
            num = sum(inv2_s[i][j] * rhs2[j] for j in range(r2))
            if num % s2 != 0:
                return None
            v2.append(num // s2)
        v_list = [0] * 10
        v_list[del_idx] = l
        for i, ni in enumerate(g1_nodes):
            v_list[ni] = v1[i]
        for i, ni in enumerate(g2_nodes):
            v_list[ni] = v2[i]
        v10 = tuple(v_list)
        for i in range(r1):
            assert sum(C10[g1_nodes[i]][j] * v10[j] for j in range(10)) == p[i]
        for i in range(r2):
            assert sum(C10[g2_nodes[i]][j] * v10[j] for j in range(10)) == q[i]
        return v10

    freud_cache_1 = {}
    freud_cache_2 = {}

    c_dict = {l: {} for l in range(max_level + 1)}
    mult_vec = {l: {} for l in range(max_level + 1)}
    mult_dom = {l: {} for l in range(max_level + 1)}
    level_irreps = {}
    level_timings = {}

    t0 = time.time()
    for alpha in pos_roots_1:
        v = [0] * 10
        for i, ni in enumerate(g1_nodes):
            v[ni] = alpha[i]
        v = tuple(v)
        assert nrm10(v) == 2
        c_dict[0][v] = F(1)
        mult_vec[0][v] = 1
        for d in range(2, 16):
            c_dict[0][tuple(d * c for c in v)] = F(1, d)
    for alpha in pos_roots_2:
        v = [0] * 10
        for i, ni in enumerate(g2_nodes):
            v[ni] = alpha[i]
        v = tuple(v)
        assert nrm10(v) == 2
        c_dict[0][v] = F(1)
        mult_vec[0][v] = 1
        for d in range(2, 16):
            c_dict[0][tuple(d * c for c in v)] = F(1, d)
    level_timings[0] = round(time.time() - t0, 4)

    computed_levels = [0]
    e_del = tuple(1 if k == del_idx else 0 for k in range(10))
    cong1_rhs_unit = [1 if j == g1_attach_pos else 0 for j in range(r1)]
    cong2_rhs_unit = [1 if j == g2_attach_pos else 0 for j in range(r2)]

    for l in range(1, max_level + 1):
        if time_budget_extra is not None and l == max_level and (time.time() - t0_all) > time_budget_extra:
            print(f"  Skipping l = {l} due to local time budget ({time.time() - t0_all:.2f}s)")
            break
        tl = time.time()
        bound_lcm = 2 * lcm12 + (-schur_num) * l * l
        c1_cands = enumerate_dominant_sub_bound(inv1_s, s1, bound_lcm // m1, [l * x for x in cong1_rhs_unit])
        c2_cands = enumerate_dominant_sub_bound(inv2_s, s2, bound_lcm // m2, [l * x for x in cong2_rhs_unit])

        cand_info = []
        for p in c1_cands:
            n1 = norm1(p)
            if m1 * n1 > bound_lcm:
                continue
            p_anti = sub_anti(C1, p)
            for q in c2_cands:
                n2 = norm2(q)
                if m1 * n1 + m2 * n2 > bound_lcm:
                    continue
                q_anti = sub_anti(C2, q)
                v_anti = to_v10(l, p_anti, q_anti)
                assert v_anti is not None and all(x >= 0 for x in v_anti)
                nv = nrm10(v_anti)
                assert nv <= 2 and nv % 2 == 0
                assert lcm12 * nv == m1 * n1 + m2 * n2 + schur_num * l * l
                cand_info.append((sum(v_anti), -nv, p, q, v_anti, nv))

        cand_info.sort()

        for d in range(2, l + 1):
            if l % d == 0:
                l_sub = l // d
                for u in mult_vec[l_sub]:
                    if nrm10(u) == 2:
                        c_dict[l][tuple(d * c for c in u)] = F(1, d)

        for h_anti, _, p, q, v_anti, nv in cand_info:
            if v_anti == e_del:
                c_val = F(1)
                m_val = 1
            else:
                denom = F(nv - 2 * h_anti)
                assert denom < 0
                rhs = peterson_rhs_generic(l, v_anti, c_dict)
                c_val = rhs / denom
                sub = F(0)
                for d in range(2, l + 1):
                    if l % d == 0 and all(v_anti[k] % d == 0 for k in range(10)):
                        u_sub = tuple(v_anti[k] // d for k in range(10))
                        m_sub = mult_vec[l // d].get(u_sub, 0)
                        if m_sub:
                            sub += F(m_sub, d)
                m_exact = c_val - sub
                assert m_exact.denominator == 1 and m_exact >= 0, (
                    f"Bad {name} mult {m_exact} at l={l}, p={p}, q={q}"
                )
                m_val = int(m_exact)

            mult_dom[l][(p, q)] = m_val
            if c_val != 0 or m_val > 0:
                orb_p = sub_orbit(C1, p)
                orb_q = sub_orbit(C2, q)
                for pw in orb_p:
                    for qw in orb_q:
                        vw = to_v10(l, pw, qw)
                        assert vw is not None
                        if c_val != 0:
                            c_dict[l][vw] = c_val
                        if m_val > 0:
                            mult_vec[l][vw] = m_val

        rem = Counter(mult_dom[l])
        ordered_pq = sorted(
            [pq for pq in mult_dom[l] if rem[pq] > 0],
            key=lambda pq: (sum(to_v10(l, pq[0], pq[1])), pq),
            reverse=True,
        )
        orb1_cache = {}
        orb2_cache = {}
        irreps = []
        for p, q in ordered_pq:
            outer = rem[(p, q)]
            if outer == 0:
                continue
            m_1, d_1 = freudenthal_sub_dominant(C1, pos_roots_1, inv1_s, s1, p, freud_cache_1)
            m_2, d_2 = freudenthal_sub_dominant(C2, pos_roots_2, inv2_s, s2, q, freud_cache_2)
            for p_sub, im_p in m_1.items():
                for q_sub, im_q in m_2.items():
                    rem[(p_sub, q_sub)] -= outer * im_p * im_q
                    assert rem[(p_sub, q_sub)] >= 0
            v_dom = to_v10(l, p, q)
            nv = nrm10(v_dom)
            pf_plus = 0
            pf_minus = 0
            dom_weights_info = []
            for p_sub, im_p in m_1.items():
                if p_sub not in orb1_cache:
                    orb1_cache[p_sub] = sub_orbit(C1, p_sub)
                orb_p_sub = orb1_cache[p_sub]
                for q_sub, im_q in m_2.items():
                    if q_sub not in orb2_cache:
                        orb2_cache[q_sub] = sub_orbit(C2, q_sub)
                    orb_q_sub = orb2_cache[q_sub]
                    orb_v = [to_v10(l, pw, qw) for pw in orb_p_sub for qw in orb_q_sub]
                    ns = nrm10(orb_v[0])
                    q_pf_p = sum(1 for w in orb_v if pf_parity(w) == 1)
                    q_pf_m = len(orb_v) - q_pf_p
                    pf_plus += im_p * im_q * q_pf_p
                    pf_minus += im_p * im_q * q_pf_m
                    dom_weights_info.append({
                        f"p_{g1_name}": list(p_sub),
                        f"q_{g2_name}": list(q_sub),
                        "inner_mult": im_p * im_q,
                        "orbit_size": len(orb_v),
                        "nrm": ns,
                        "M2": -ns,
                        "K10_orbit": k10_orbit_label(orb_v[0])[0] if ns <= 0 else None,
                        "P_F_orbit_split": {"+1": q_pf_p, "-1": q_pf_m},
                        "root_mult_total": mult_dom[l].get((p_sub, q_sub), 0),
                    })
            dom_weights_info.sort(key=lambda d: (-d["nrm"], d[f"p_{g1_name}"], d[f"q_{g2_name}"]))
            irreps.append({
                f"p_{g1_name}": list(p),
                f"q_{g2_name}": list(q),
                f"dim_{g1_name}": d_1,
                f"dim_{g2_name}": d_2,
                "dim_total": d_1 * d_2,
                "outer_mult": outer,
                "root_mult_hw": mult_dom[l][(p, q)],
                "nrm_hw": nv,
                "M2_hw": -nv,
                "K10_orbit_hw": k10_orbit_label(v_dom)[0] if nv <= 0 else None,
                "P_F_irrep_split_per_copy": {"+1": pf_plus, "-1": pf_minus},
                "dominant_weights": dom_weights_info,
            })
        assert all(val == 0 for val in rem.values())
        level_irreps[l] = irreps
        level_timings[l] = round(time.time() - tl, 4)
        computed_levels.append(l)
        total_dim = sum(ir["dim_total"] * ir["outer_mult"] for ir in irreps)
        assert total_dim == sum(mult_vec[l].values())
        summary = ", ".join(
            f"{ir['outer_mult']}*({ir[f'dim_{g1_name}']},{ir[f'dim_{g2_name}']})[{ir[f'p_{g1_name}']},{ir[f'q_{g2_name}']}](nrm={ir['nrm_hw']},PF={ir['P_F_irrep_split_per_copy']['+1']}/{ir['P_F_irrep_split_per_copy']['-1']})"
            for ir in irreps
        )
        print(
            f"  l = {l}: cands={len(cand_info)}, distinct={len(mult_vec[l])}, "
            f"dim={total_dim}, irreps=[{summary}] [{level_timings[l]:.3f}s]"
        )

    # Imaginary/timelike summary and total P_F split per level
    imag_by_l = {}
    pf_by_l = {}
    for l in computed_levels:
        k10_cnt = Counter()
        web_cnt = Counter()
        pf_cnt = Counter()
        for v, m in mult_vec[l].items():
            nv = nrm10(v)
            pf = pf_parity_checked(v)
            pf_cnt[pf] += m
            if nv <= 0:
                lbl, _, _, _ = k10_orbit_label(v)
                x, L, f = to_web(v)
                hx = half_sq8(x)
                k10_cnt[(nv, lbl, m, pf)] += 1
                web_cnt[(nv, L, f, hx, m, pf)] += 1
        pf_by_l[str(l)] = {"+1": pf_cnt[1], "-1": pf_cnt[-1]}
        if k10_cnt:
            imag_by_l[str(l)] = {
                "k10_orbits": [
                    {"nrm": nv, "M2": -nv, "K10_orbit": lbl, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, lbl, m, pf), cnt in sorted(k10_cnt.items())
                ],
                "web_slices": [
                    {"nrm": nv, "M2": -nv, "L": L, "f": f, "h_x": hx, "mult_each": m, "P_F": pf, "vec_count": cnt}
                    for (nv, L, f, hx, m, pf), cnt in sorted(web_cnt.items())
                ],
            }
            print(f"  l = {l} imag K10: {imag_by_l[str(l)]['k10_orbits']}")

    max_comp = max(computed_levels)
    e8_slice, web_slice = slice_e8_and_web_by_level(mult_vec, max_comp, name)

    # Extra check for D_5 x A_4: explicitly examine how all 64 positive P_F=-1 matter roots embed in l=1 and l=3
    matter_embed = None
    if name == "D_5 x A_4":
        sm = standard_model.page_data()
        sm_by_idx = {row["i"]: row for row in sm["rows"]}
        matter_roots = [r for r in e8.ROOTS if e8.height(r) > 0 and r[5] % 2 != 0]
        assert len(matter_roots) == 64
        by_n6 = defaultdict(list)
        for r in matter_roots:
            v10 = r + (0, 0)
            l6 = v10[5]
            p_d5 = tuple(sum(C10[g1_nodes[i]][j] * v10[j] for j in range(10)) for i in range(r1))
            q_a4 = tuple(sum(C10[g2_nodes[i]][j] * v10[j] for j in range(10)) for i in range(r2))
            row = sm_by_idx[e8.INDEX[r]]
            by_n6[l6].append({
                "r": list(r),
                "p_D5": list(p_d5),
                "q_A4": list(q_a4),
                "v_A4_coeff": list(v10[6:10]),  # (v_7, v_8, 0, 0)
                "group": row["g"],
                "ck": row["ck"],
                "cp": list(row["cp"]) if row["cp"] is not None else None,
                "mem": row["mem"],
                "st": row["st"],
            })
        matter_embed = {}
        for l6, items in sorted(by_n6.items()):
            v78_counts = Counter(tuple(it["v_A4_coeff"]) for it in items)
            q_a4_counts = Counter(tuple(it["q_A4"]) for it in items)
            copy_counts = Counter(f"{it['ck']}:{it['cp']}" if it["cp"] is not None else "non_copy" for it in items)
            mem_counts = Counter(it["mem"] for it in items)
            matter_embed[str(l6)] = {
                "count": len(items),
                "v_A4_coeff_counts": {str(list(k)): v for k, v in sorted(v78_counts.items())},
                "q_A4_weight_counts": {str(list(k)): v for k, v in sorted(q_a4_counts.items())},
                "copy_counts": dict(sorted(copy_counts.items())),
                "member_counts": {str(k): v for k, v in sorted(mem_counts.items(), key=lambda kv: str(kv[0]))},
            }
        print(f"  D_5 x A_4 64 matter roots by n_6: { {k: v['count'] for k, v in matter_embed.items()} }")
        for l6, info in matter_embed.items():
            print(f"    n_6={l6} ({info['count']}): A4_coeffs={info['v_A4_coeff_counts']}, copies={info['copy_counts']}")

    return {
        "name": name,
        "deleted_node_1based": del_idx + 1,
        "g1": {"name": g1_name, "nodes_1based": [x + 1 for x in g1_nodes], "attach_pos": g1_attach_pos, "det": s1},
        "g2": {"name": g2_name, "nodes_1based": [x + 1 for x in g2_nodes], "attach_pos": g2_attach_pos, "det": s2},
        "schur_formula": f"{lcm12}*nrm10 = {m1}*norm_{s1}(p) + {m2}*norm_{s2}(q) - {-schur_num}*l^2",
        "computed_levels": computed_levels,
        "timing_total_sec": round(time.time() - t0_all, 4),
        "pf_purity_by_level": pf_by_l,
        "levels": {
            str(l): {
                "timing_sec": level_timings[l],
                "distinct_root_vectors": len(mult_vec[l]),
                "total_root_space_dim": sum(mult_vec[l].values()),
                "irreps": level_irreps.get(l, []),
            }
            for l in computed_levels
        },
        "imag_k10_and_web": imag_by_l,
        "e8_slice": e8_slice,
        "web_slices": web_slice,
        "matter_64_embedding": matter_embed,
    }


# ---------------------------------------------------------------------------
# Part 3: O(8, C) root-sum bucket test & D_{gauge}(k)^2, D_{E8}(k)^2 spectra
# ---------------------------------------------------------------------------

def bucket_test(roots, mat_map, dim_n, tag):
    """Exact integer root-sum bucket cancellation test: sum_{r+s=w, r<s} (X_r^T X_s + X_s^T X_r)."""
    buckets = defaultdict(list)
    n_roots = len(roots)
    for i in range(n_roots):
        r = roots[i]
        for j in range(i + 1, n_roots):
            s = roots[j]
            w = tuple(r[k] + s[k] for k in range(8))
            buckets[w].append((r, s))

    size_dist = Counter(len(v) for v in buckets.values())
    nz_pair_buckets = 0
    nz_sum_buckets = 0
    max_abs_entry_half = 0  # max abs entry of sum_{r<s} (X_r^T X_s + X_s^T X_r)
    sample_nz = []
    # Also classify by (gauge, gauge), (matter, matter), (gauge, matter) if roots mix both
    nz_sum_kinds = Counter()

    for w in sorted(buckets.keys()):
        pairs = buckets[w]
        acc = [[0] * dim_n for _ in range(dim_n)]
        has_nz_pair = False
        pair_kinds = set()
        for r, s in pairs:
            pair_kinds.add(("G" if r[5] % 2 == 0 else "M", "G" if s[5] % 2 == 0 else "M"))
            Xr = mat_map[r]
            Xs = mat_map[s]
            XrT_Xs = mat_mul(mat_T(Xr), Xs)
            XsT_Xr = mat_mul(mat_T(Xs), Xr)
            sym = [[XrT_Xs[a][b] + XsT_Xr[a][b] for b in range(dim_n)] for a in range(dim_n)]
            if any(sym[a][b] != 0 for a in range(dim_n) for b in range(dim_n)):
                has_nz_pair = True
            for a in range(dim_n):
                for b in range(dim_n):
                    acc[a][b] += sym[a][b]
        if has_nz_pair:
            nz_pair_buckets += 1
        b_max = max(abs(acc[a][b]) for a in range(dim_n) for b in range(dim_n))
        if b_max > 0:
            nz_sum_buckets += 1
            if b_max > max_abs_entry_half:
                max_abs_entry_half = b_max
            kind_lbl = "+".join(sorted(f"{x}{y}" for x, y in pair_kinds))
            nz_sum_kinds[kind_lbl] += 1
            if len(sample_nz) < 5:
                sample_nz.append({
                    "w": list(w),
                    "bucket_size": len(pairs),
                    "max_abs_entry_r_lt_s": b_max,
                    "max_abs_entry_r_ne_s": 2 * b_max,
                    "pair_kinds": kind_lbl,
                })

    res = {
        "tag": tag,
        "num_roots": n_roots,
        "num_unordered_pairs": n_roots * (n_roots - 1) // 2,
        "total_sum_buckets": len(buckets),
        "bucket_size_dist": {str(k): v for k, v in sorted(size_dist.items())},
        "buckets_with_nonzero_pair": nz_pair_buckets,
        "nonzero_sum_buckets": nz_sum_buckets,
        "max_abs_entry_r_lt_s": max_abs_entry_half,
        "max_abs_entry_r_ne_s": 2 * max_abs_entry_half,
        "nonzero_sum_kinds": dict(sorted(nz_sum_kinds.items())),
        "sample_nonzero_buckets": sample_nz,
    }
    print(
        f"  [{tag}] roots={n_roots}, buckets={len(buckets)}, "
        f"nz_pair_buckets={nz_pair_buckets}, NONZERO_sum_buckets={nz_sum_buckets}, "
        f"max_entry(r!=s)={2 * max_abs_entry_half}"
    )
    return res


def float_rank(vecs, tol=1e-8):
    rows = [list(v) for v in vecs]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = max(range(r, m), key=lambda i: abs(rows[i][c]))
        if abs(rows[piv][c]) < tol:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        for i in range(r + 1, m):
            f = rows[i][c] / pv
            if abs(f) > 1e-15:
                for j in range(c, n):
                    rows[i][j] -= f * rows[r][j]
        r += 1
    return r


def commutant_dim_float(mats):
    d = len(mats[0])
    rows = []
    for M in mats:
        for i in range(d):
            for j in range(d):
                row = [0.0] * (d * d)
                for t in range(d):
                    row[i * d + t] += M[t][j]
                    row[t * d + j] -= M[i][t]
                if max(abs(x) for x in row) > 1e-12:
                    rows.append(row)
    rk = float_rank(rows, tol=1e-7)
    return d * d - rk


def run_part3_dgauge():
    print("\n=== PART 3: O(8, C) Root-Sum Test & D_gauge(k)^2 / D_E8(k)^2 Spectra ===")
    t0 = time.time()
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    rho_B_q_coset = ctx["rho_B_q_coset"]
    c_PF = ctx["c_PF"]

    PF_int = sp_to_mat(rho_B_q_coset[c_PF])
    plus_idx = [i for i in range(16) if PF_int[i][i] == 1]
    minus_idx = [i for i in range(16) if PF_int[i][i] == -1]
    assert len(plus_idx) == 8 and len(minus_idx) == 8

    E8_pos_roots = [r for r in e8.ROOTS if e8.height(r) > 0]
    E8_pos_gauge = [r for r in E8_pos_roots if r[5] % 2 == 0]
    E8_pos_matter = [r for r in E8_pos_roots if r[5] % 2 != 0]
    assert len(E8_pos_roots) == 120
    assert len(E8_pos_gauge) == 56 and len(E8_pos_matter) == 64

    hatT_int = {r: sp_to_mat(rho_B_q_root[r]) for r in E8_pos_roots}

    # Extract 8x8 blocks G_r^+ on V_+ and G_r^- on V_- for 56 gauge roots
    G_plus = {}
    G_minus = {}
    I8 = mat_eye(8)
    for r in E8_pos_gauge:
        T = hatT_int[r]
        # Verify block-diagonal on V_+ (+) V_-
        for i in plus_idx:
            for j in minus_idx:
                assert T[i][j] == 0 and T[j][i] == 0
        Gp = [[T[i][j] for j in plus_idx] for i in plus_idx]
        Gm = [[T[i][j] for j in minus_idx] for i in minus_idx]
        assert Gp == mat_neg(mat_T(Gp)) and Gm == mat_neg(mat_T(Gm))
        assert mat_mul(mat_T(Gp), Gp) == I8 and mat_mul(mat_T(Gm), Gm) == I8
        G_plus[r] = Gp
        G_minus[r] = Gm

    # Extract 8x8 blocks M_r on V_+ <- V_- for 64 matter roots (cross-check)
    M_matter = {}
    for r in E8_pos_matter:
        T = hatT_int[r]
        Mr = [[T[i][j] for j in minus_idx] for i in plus_idx]
        assert mat_mul(mat_T(Mr), Mr) == I8
        M_matter[r] = Mr

    # 3a. Exact integer root-sum bucket tests
    buckets = {
        "gauge_56_V_plus": bucket_test(E8_pos_gauge, G_plus, 8, "gauge_56_V_+"),
        "gauge_56_V_minus": bucket_test(E8_pos_gauge, G_minus, 8, "gauge_56_V_-"),
        "gauge_56_full_16x16": bucket_test(E8_pos_gauge, hatT_int, 16, "gauge_56_16x16"),
        "matter_64_Mr_cross_check": bucket_test(E8_pos_matter, M_matter, 8, "matter_64_Mr"),
        "matter_64_full_16x16": bucket_test(E8_pos_matter, hatT_int, 16, "matter_64_16x16"),
        "all_E8_120_full_16x16": bucket_test(E8_pos_roots, hatT_int, 16, "E8_120_16x16"),
    }

    # 3b. G_0^+ = sum G_r^+, G_0^- = sum G_r^-, hatT_0 = sum_{120} hatT(r)
    G0_plus = [[sum(G_plus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    G0_minus = [[sum(G_minus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    G0p_sq = mat_mul(mat_T(G0_plus), G0_plus)
    G0m_sq = mat_mul(mat_T(G0_minus), G0_minus)

    M0_matter = [[sum(M_matter[r][i][j] for r in E8_pos_matter) for j in range(8)] for i in range(8)]
    M0_sq = mat_mul(mat_T(M0_matter), M0_matter)
    assert M0_sq == [[64 if i == j else 0 for j in range(8)] for i in range(8)]

    T0_E8 = [[sum(hatT_int[r][i][j] for r in E8_pos_roots) for j in range(16)] for i in range(16)]
    T0_E8_sq = mat_mul(mat_T(T0_E8), T0_E8)
    T0_g = [[sum(hatT_int[r][i][j] for r in E8_pos_gauge) for j in range(16)] for i in range(16)]
    T0_g_sq = mat_mul(mat_T(T0_g), T0_g)

    def sym_summary_int(M_sq, tag):
        eigs = jacobi_sym_eigs(M_sq)
        clust = cluster_eigs(eigs, tol=1e-7)
        cp = charpoly_int(M_sq)
        tr = sum(M_sq[i][i] for i in range(len(M_sq)))
        is_scalar = all(M_sq[i][j] == (M_sq[0][0] if i == j else 0) for i in range(len(M_sq)) for j in range(len(M_sq)))
        print(f"  {tag}: scalar={is_scalar}, trace={tr}, mult={[m for _, m in clust]}, eigs={clust}")
        return {
            "is_scalar": is_scalar,
            "trace": tr,
            "eigs_clustered": clust,
            "mult_pattern": [m for _, m in clust],
            "charpoly_Z": cp,
        }

    zero_limit_sums = {
        "G0_plus_T_G0_plus": sym_summary_int(G0p_sq, "(G_0^+)^T G_0^+"),
        "G0_minus_T_G0_minus": sym_summary_int(G0m_sq, "(G_0^-)^T G_0^-"),
        "T0_gauge_T_T0_gauge": sym_summary_int(T0_g_sq, "hatT_{0,gauge}^T hatT_{0,gauge}"),
        "M0_matter_T_M0_matter": sym_summary_int(M0_sq, "M_{0,matter}^T M_{0,matter}"),
        "T0_E8_T_T0_E8": sym_summary_int(T0_E8_sq, "hatT_{0,E8}^T hatT_{0,E8}"),
    }

    # Check if G0_plus and G0_minus are isospectral!
    g0_isospectral = (zero_limit_sums["G0_plus_T_G0_plus"]["charpoly_Z"] == zero_limit_sums["G0_minus_T_G0_minus"]["charpoly_Z"])
    print(f"  (G_0^+)^T G_0^+ vs (G_0^-)^T G_0^- isospectral (exact charpoly): {g0_isospectral}")

    # 3c. Diagonalize D_{gauge}(k)^2 (V_+, V_-, 16x16) and D_{E8}(k)^2 at 3 generic k + linear limit
    k_vec_1 = (0.37, 0.71, 1.13, 0.29, 0.83, 0.59, 0.41, 0.97)
    k_vec_2_frac = (F(3, 7), F(5, 11), F(8, 13), F(2, 9), F(7, 17), F(4, 19), F(11, 23), F(6, 29))
    k_vec_2 = tuple(float(x) for x in k_vec_2_frac)
    k_vec_3 = (
        math.sqrt(2.0) / 3.0, math.sqrt(3.0) / 5.0, math.sqrt(5.0) / 7.0, math.sqrt(7.0) / 11.0,
        math.sqrt(11.0) / 13.0, math.sqrt(13.0) / 17.0, math.sqrt(17.0) / 19.0, math.sqrt(19.0) / 23.0,
    )
    k_vectors = [("k1_decimal", k_vec_1), ("k2_rational", k_vec_2), ("k3_incommensurate", k_vec_3)]

    def eval_D_sq_blocks(k, weight_mode="sin"):
        # Build S_g^+, S_g^-, and S_E8
        Sg_p = [[0.0] * 8 for _ in range(8)]
        Sg_m = [[0.0] * 8 for _ in range(8)]
        S_e8 = [[0.0] * 16 for _ in range(16)]
        for r in E8_pos_roots:
            kr = sum(k[m] * r[m] for m in range(8))
            w = math.sin(kr) if weight_mode == "sin" else (kr if weight_mode == "linear" else math.exp(0.25 * kr))
            T = hatT_int[r]
            for i in range(16):
                for j in range(16):
                    S_e8[i][j] += w * T[i][j]
            if r[5] % 2 == 0:
                Gp = G_plus[r]
                Gm = G_minus[r]
                for i in range(8):
                    for j in range(8):
                        Sg_p[i][j] += w * Gp[i][j]
                        Sg_m[i][j] += w * Gm[i][j]

        Dgp_sq = [[sum(Sg_p[t][i] * Sg_p[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        Dgm_sq = [[sum(Sg_m[t][i] * Sg_m[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
        De8_sq = [[sum(S_e8[t][i] * S_e8[t][j] for t in range(16)) for j in range(16)] for i in range(16)]

        eigs_gp = jacobi_sym_eigs(Dgp_sq)
        eigs_gm = jacobi_sym_eigs(Dgm_sq)
        eigs_g_all = sorted(eigs_gp + eigs_gm)
        eigs_e8 = jacobi_sym_eigs(De8_sq)

        cl_gp = cluster_eigs(eigs_gp, tol=1e-7)
        cl_gm = cluster_eigs(eigs_gm, tol=1e-7)
        cl_g = cluster_eigs(eigs_g_all, tol=1e-7)
        cl_e8 = cluster_eigs(eigs_e8, tol=1e-7)
        vp_vm_diff = max(abs(a - b) for a, b in zip(eigs_gp, eigs_gm))

        return {
            "V_plus_eigs": cl_gp,
            "V_plus_mult": [m for _, m in cl_gp],
            "V_minus_eigs": cl_gm,
            "V_minus_mult": [m for _, m in cl_gm],
            "V_plus_vs_V_minus_max_diff": round(vp_vm_diff, 10),
            "V_plus_and_V_minus_isospectral": vp_vm_diff < 1e-7,
            "D_gauge_sq_16_eigs": cl_g,
            "D_gauge_sq_16_mult": [m for _, m in cl_g],
            "D_E8_sq_16_eigs": cl_e8,
            "D_E8_sq_16_mult": [m for _, m in cl_e8],
            "_Dgp_sq": Dgp_sq,
            "_Dgm_sq": Dgm_sq,
            "_De8_sq": De8_sq,
        }

    spectra = {}
    sample_Dgp_sq = []
    sample_Dgm_sq = []
    sample_De8_sq = []
    for wmode in ["sin", "linear", "exp"]:
        spectra[wmode] = {}
        for ktag, kv in k_vectors:
            res = eval_D_sq_blocks(kv, weight_mode=wmode)
            if wmode == "sin":
                sample_Dgp_sq.append(res["_Dgp_sq"])
                sample_Dgm_sq.append(res["_Dgm_sq"])
                sample_De8_sq.append(res["_De8_sq"])
            res_clean = {k: v for k, v in res.items() if not k.startswith("_")}
            spectra[wmode][ktag] = res_clean
            print(
                f"  [{wmode} @ {ktag}] D_gauge^2 mult={res_clean['D_gauge_sq_16_mult']} "
                f"(V+:{res_clean['V_plus_mult']}, V-:{res_clean['V_minus_mult']}, "
                f"Vp_eq_Vm={res_clean['V_plus_and_V_minus_isospectral']}, diff={res_clean['V_plus_vs_V_minus_max_diff']}), "
                f"D_E8^2 mult={res_clean['D_E8_sq_16_mult']}"
            )

    # Also test Z_gauge(k) = C_g(k) + i S_g(k) for O(8, C) deviation at k_1
    Cg_p = [[sum(math.cos(sum(k_vec_1[m] * r[m] for m in range(8))) * G_plus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    Sg_p = [[sum(math.sin(sum(k_vec_1[m] * r[m] for m in range(8))) * G_plus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    Zg_p = [[complex(Cg_p[i][j], Sg_p[i][j]) for j in range(8)] for i in range(8)]
    ZTZ_g = [[sum(Zg_p[t][i] * Zg_p[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    alpha_g = sum(cmath.exp(2j * sum(k_vec_1[m] * r[m] for m in range(8))) for r in E8_pos_gauge)
    ztz_g_err = max(abs(ZTZ_g[i][j] - (alpha_g if i == j else 0j)) for i in range(8) for j in range(8))

    # Exact rational check of D_gauge_lin(k2)^2 charpoly difference between V_+ and V_-
    Sgp_rat = [[sum(sum(k_vec_2_frac[m] * r[m] for m in range(8)) * G_plus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    Sgm_rat = [[sum(sum(k_vec_2_frac[m] * r[m] for m in range(8)) * G_minus[r][i][j] for r in E8_pos_gauge) for j in range(8)] for i in range(8)]
    Dgp_rat_sq = [[sum(Sgp_rat[t][i] * Sgp_rat[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    Dgm_rat_sq = [[sum(Sgm_rat[t][i] * Sgm_rat[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    tr_rat_p = sum(Dgp_rat_sq[i][i] for i in range(8))
    tr_rat_m = sum(Dgm_rat_sq[i][i] for i in range(8))
    tr2_rat_p = sum(sum(Dgp_rat_sq[i][t] * Dgp_rat_sq[t][i] for t in range(8)) for i in range(8))
    tr2_rat_m = sum(sum(Dgm_rat_sq[i][t] * Dgm_rat_sq[t][i] for t in range(8)) for i in range(8))
    print(
        f"  [exact rational D_gauge_lin(k2)^2] Tr(V+)={tr_rat_p}, Tr(V-)={tr_rat_m}; "
        f"Tr(V+^2)={tr2_rat_p}, Tr(V-^2)={tr2_rat_m}"
    )

    # Commutant dimensions (generate 12 sample k's to span full algebra)
    import random
    rng = random.Random(1550)
    for idx_s in range(12):
        ks = tuple(rng.uniform(-2.0, 2.0) for _ in range(8))
        rs = eval_D_sq_blocks(ks, weight_mode="sin")
        sample_Dgp_sq.append(rs["_Dgp_sq"])
        sample_Dgm_sq.append(rs["_Dgm_sq"])
        sample_De8_sq.append(rs["_De8_sq"])

    comm_Dgp = commutant_dim_float(sample_Dgp_sq)
    comm_Dgm = commutant_dim_float(sample_Dgm_sq)
    comm_De8 = commutant_dim_float(sample_De8_sq)
    print(f"  Commutant_R dims: D_gauge_+(k)^2={comm_Dgp}, D_gauge_-(k)^2={comm_Dgm}, D_E8(k)^2={comm_De8}")

    return {
        "timing_sec": round(time.time() - t0, 4),
        "basis_B_indices": {"plus_idx": plus_idx, "minus_idx": minus_idx},
        "root_sum_buckets": buckets,
        "zero_limit_sums": zero_limit_sums,
        "G0_plus_vs_G0_minus_isospectral": g0_isospectral,
        "Zg_plus_O8C_deviation_max_at_k1": round(ztz_g_err, 6),
        "exact_rational_lin_k2_traces": {
            "Tr_Vp": str(tr_rat_p),
            "Tr_Vm": str(tr_rat_m),
            "Tr_Vp_sq": str(tr2_rat_p),
            "Tr_Vm_sq": str(tr2_rat_m),
            "Vp_eq_Vm_tr": tr_rat_p == tr_rat_m,
            "Vp_eq_Vm_tr2": tr2_rat_p == tr2_rat_m,
        },
        "k_vectors": {
            "k1_decimal": list(k_vec_1),
            "k2_rational": [str(x) for x in k_vec_2_frac],
            "k3_incommensurate": [round(x, 12) for x in k_vec_3],
        },
        "spectra": spectra,
        "commutant_R_dims": {
            "D_gauge_V_plus_sq": comm_Dgp,
            "D_gauge_V_minus_sq": comm_Dgm,
            "D_E8_sq": comm_De8,
        },
    }


def main():
    t_start = time.time()
    part1 = run_part1_a9(max_level_target=9)
    part2_d5a4 = run_split_subalgebra(
        name="D_5 x A_4",
        del_idx=5,
        g1_name="D_5",
        g1_nodes=[0, 2, 3, 1, 4],  # Bourbaki (1, 3, 4, 2, 5); alpha_6 attaches to alpha_5 (idx 4)
        g1_attach_pos=4,
        g2_name="A_4",
        g2_nodes=[6, 7, 8, 9],     # Bourbaki (7, 8, 9, 10); alpha_6 attaches to alpha_7 (idx 0)
        g2_attach_pos=0,
        max_level=5,
        time_budget_extra=12.0,
    )
    part2_e7a2 = run_split_subalgebra(
        name="E_7 x A_2",
        del_idx=7,
        g1_name="E_7",
        g1_nodes=[0, 1, 2, 3, 4, 5, 6],  # Bourbaki (1..7); alpha_8 attaches to alpha_7 (idx 6)
        g1_attach_pos=6,
        g2_name="A_2",
        g2_nodes=[8, 9],                 # Bourbaki (9, 10); alpha_8 attaches to alpha_9 (idx 0)
        g2_attach_pos=0,
        max_level=4,
        time_budget_extra=12.0,
    )
    part2_e8a1 = run_split_subalgebra(
        name="E_8 x A_1",
        del_idx=8,
        g1_name="E_8",
        g1_nodes=[0, 1, 2, 3, 4, 5, 6, 7],  # Bourbaki (1..8); alpha_9 attaches to alpha_8 (idx 7)
        g1_attach_pos=7,
        g2_name="A_1",
        g2_nodes=[9],                       # Bourbaki (10); alpha_9 attaches to alpha_10 (idx 0)
        g2_attach_pos=0,
        max_level=2,
        time_budget_extra=None,
    )
    part3 = run_part3_dgauge()

    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1550 in {total_time:.3f}s.")

    results = {
        "meta": {
            "run": 1550,
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "part1_a9_to_l9": part1,
        "part2_d5_a4": part2_d5a4,
        "part2_e7_a2": part2_e7a2,
        "part2_e8_a1": part2_e8a1,
        "part3_dgauge_o8c": part3,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
