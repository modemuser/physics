"""Run 1573: Wave 21A (Pre-Registered Trial #1, Phase 1):
Machine's own E_9 two half-steps (F_9, G_9) in two signed pictures:
  Part 1a: Bare Tits signed permutation N_{G9} N_{F9} on 240 E_8 roots x Z frame stack
           (ZERO extra operator put in).
  Part 1b: Coherent coupled 16D Weil half-steps W_{G9} W_{F9} on 240 roots x Z x 16D spinors
           (explicitly logged as PUT IN: W_k = (I x I + s_k x T_k) / sqrt(2), T_k = U_k^2).

Pure Python 3.9 stdlib only. Clean crystal only.
No empirical comparisons. No long dashes.
"""
import cmath
import json
import math
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack
from sims.run1506.run import C9, apply_word, pair_N, B_N
from sims.run1512.run import (
    Q2_ONE,
    Q2_ZERO,
    build_basis_B_and_U1_to_8,
    q2_mat_eye,
    q2_mat_mul,
    q2_mat_scale,
    q2_mat_T,
    q2_to_float,
    run_part1 as run1512_part1,
)

# Bipartite coloring of E_9 (0-based indices; node 8 is closing node -theta)
F9_NODES = (1, 2, 4, 6, 8)  # Bourbaki {2, 3, 5, 7, closing 9}
G9_NODES = (0, 3, 5, 7)     # Bourbaki {1, 4, 6, 8}

# T_day from HalfSteps.lean: half the marks on G_8
TDAY = (1, 0, 0, 3, 0, 2, 0, 1)


def Fe(r):
    """E_8 part of halfF (HalfSteps.lean)."""
    return (
        r[0] - 2 * r[7],
        -r[1] + r[3] - 3 * r[7],
        r[0] - r[2] + r[3] - 4 * r[7],
        r[3] - 6 * r[7],
        r[3] - r[4] + r[5] - 5 * r[7],
        r[5] - 4 * r[7],
        r[5] - r[6] - 2 * r[7],
        -r[7],
    )


def Ge(r):
    """E_8 part of halfG (HalfSteps.lean)."""
    return (
        -r[0] + r[2],
        r[1],
        r[2],
        r[1] + r[2] - r[3] + r[4],
        r[4],
        r[4] - r[5] + r[6],
        r[6],
        r[6] - r[7],
    )


def sigma_loop(r, n):
    """Diagonal sign relating C_9 Chevalley basis X_{r + n*delta} to loop-algebra basis X_r tensor t^n.
    double-cover-stack-web.md: sigma(r, n) = (-1)^(n * B_9(delta, r))."""
    r9 = tuple(r) + (0,)
    b = B_N(C9, stack.DELTA, r9)
    return 1 if ((n * b) & 1) == 0 else -1


# ---------------------------------------------------------------------------
# Part 1a: Bare Tits signed E_9 half-steps N_{G9} N_{F9}
# ---------------------------------------------------------------------------
def run_part1a():
    t_start = time.time()
    roots = e8.ROOTS
    idx_map = e8.INDEX
    N = len(roots)
    assert N == 240

    F9_word = [(i, 1) for i in F9_NODES]
    G9_word = [(i, 1) for i in G9_NODES]
    D9_word = F9_word + G9_word          # evaluation order: F9 first, then G9 (G9 o F9)
    D9_rev_word = G9_word + F9_word      # reverse order: G9 first, then F9 (F9 o G9)

    # 1. Verify pairwise commutation inside F9 and inside G9 on all 240 roots at n=0,1
    for i in F9_NODES:
        for j in F9_NODES:
            if i < j:
                for n in (0, 1):
                    for r in roots:
                        v = stack.of_pair(r, n)
                        assert apply_word(C9, [(i, 1), (j, 1)], v, 1) == apply_word(C9, [(j, 1), (i, 1)], v, 1)
    for i in G9_NODES:
        for j in G9_NODES:
            if i < j:
                for n in (0, 1):
                    for r in roots:
                        v = stack.of_pair(r, n)
                        assert apply_word(C9, [(i, 1), (j, 1)], v, 1) == apply_word(C9, [(j, 1), (i, 1)], v, 1)

    # 2. Verify N_{F9}^2, N_{G9}^2, n-dependence in C9 vs loop-algebra gauge, and (N_{G9} N_{F9})^30
    nf2_signs = {0: Counter(), 1: Counter()}
    ng2_signs = {0: Counter(), 1: Counter()}
    nf_n_diff = 0
    ng_n_diff = 0
    nd9_n_diff = 0
    nf_loop_n_diff = 0
    ng_loop_n_diff = 0

    # Precompute loop-gauge action of F9, G9, D9, D9_rev on 240 roots
    # Action: r -> (nr, dn, sgn_loop)
    F9_loop = []
    G9_loop = []
    D9_loop = []
    D9_rev_loop = []

    d30_chevalley = {0: Counter(), 1: Counter()}
    d30_loop = {0: Counter(), 1: Counter()}
    d30_rev_chevalley = {0: Counter(), 1: Counter()}
    d30_rev_loop = {0: Counter(), 1: Counter()}

    for r in roots:
        # Squares
        for n in (0, 1):
            v = stack.of_pair(r, n)
            vf2, sf2 = apply_word(C9, F9_word * 2, v, 1)
            assert vf2 == v
            nf2_signs[n][sf2] += 1

            vg2, sg2 = apply_word(C9, G9_word * 2, v, 1)
            assert vg2 == v
            ng2_signs[n][sg2] += 1

        # Half-step actions at n=0 and n=1
        v0 = stack.of_pair(r, 0)
        v1 = stack.of_pair(r, 1)

        wf0, sf0 = apply_word(C9, F9_word, v0, 1)
        wf1, sf1 = apply_word(C9, F9_word, v1, 1)
        rf, nf0 = stack.w_of(wf0), stack.frame_of(wf0)
        assert rf == Fe(r) and nf0 == r[7] and stack.frame_of(wf1) == nf0 + 1
        if sf0 != sf1:
            nf_n_diff += 1
        sf0_loop = sigma_loop(r, 0) * sf0 * sigma_loop(rf, nf0)
        sf1_loop = sigma_loop(r, 1) * sf1 * sigma_loop(rf, nf0 + 1)
        if sf0_loop != sf1_loop:
            nf_loop_n_diff += 1
        F9_loop.append((idx_map[rf], nf0, sf0_loop))

        wg0, sg0 = apply_word(C9, G9_word, v0, 1)
        wg1, sg1 = apply_word(C9, G9_word, v1, 1)
        rg, ng0 = stack.w_of(wg0), stack.frame_of(wg0)
        assert rg == Ge(r) and ng0 == 0 and stack.frame_of(wg1) == 1
        if sg0 != sg1:
            ng_n_diff += 1
        sg0_loop = sigma_loop(r, 0) * sg0 * sigma_loop(rg, 0)
        sg1_loop = sigma_loop(r, 1) * sg1 * sigma_loop(rg, 1)
        if sg0_loop != sg1_loop:
            ng_loop_n_diff += 1
        G9_loop.append((idx_map[rg], 0, sg0_loop))

        wd0, sd0 = apply_word(C9, D9_word, v0, 1)
        wd1, sd1 = apply_word(C9, D9_word, v1, 1)
        rd, nd0 = stack.w_of(wd0), stack.frame_of(wd0)
        assert rd == Ge(Fe(r)) and nd0 == r[7]
        if sd0 != sd1:
            nd9_n_diff += 1
        sd0_loop = sigma_loop(r, 0) * sd0 * sigma_loop(rd, nd0)
        D9_loop.append((idx_map[rd], nd0, sd0_loop))

        wdr0, sdr0 = apply_word(C9, D9_rev_word, v0, 1)
        rdr, ndr0 = stack.w_of(wdr0), stack.frame_of(wdr0)
        assert rdr == Fe(Ge(r)) and ndr0 == Ge(r)[7]
        sdr0_loop = sigma_loop(r, 0) * sdr0 * sigma_loop(rdr, ndr0)
        D9_rev_loop.append((idx_map[rdr], ndr0, sdr0_loop))

        # 30-tick return checks
        f_val = e8.pair(r, TDAY)
        for n in (0, 1):
            vn = stack.of_pair(r, n)
            w30, s30 = apply_word(C9, D9_word * 30, vn, 1)
            assert stack.w_of(w30) == r and stack.frame_of(w30) == n + f_val
            d30_chevalley[n][s30] += 1
            s30_loop = sigma_loop(r, n) * s30 * sigma_loop(r, n + f_val)
            d30_loop[n][s30_loop] += 1

            w30r, s30r = apply_word(C9, D9_rev_word * 30, vn, 1)
            assert stack.w_of(w30r) == r and stack.frame_of(w30r) == n - f_val
            d30_rev_chevalley[n][s30r] += 1
            s30r_loop = sigma_loop(r, n) * s30r * sigma_loop(r, n - f_val)
            d30_rev_loop[n][s30r_loop] += 1

    assert nf_loop_n_diff == 0 and ng_loop_n_diff == 0

    # Verify loop-gauge N_{D9}^30 directly by composing D9_loop
    for idx in range(N):
        cur, n_acc, s_acc = idx, 0, 1
        for _ in range(30):
            nxt, dn, sg = D9_loop[cur]
            cur = nxt
            n_acc += dn
            s_acc *= sg
        assert cur == idx and n_acc == e8.pair(roots[idx], TDAY) and s_acc == 1

    # 3. Evolve all 240 delta packets for t = 1..120 ticks
    cur_state = [(i, 0, 1) for i in range(N)]
    cur_rev_state = [(i, 0, 1) for i in range(N)]
    c_outer_by_t = []
    c_outer_rev_by_t = []
    max_c_outer = F(0)
    max_c_outer_rev = F(0)
    max_n_by_t = {}
    for t in range(1, 121):
        nxt_state = []
        nxt_rev_state = []
        max_abs = 0
        max_abs_rev = 0
        for r_idx, n_pos, sgn in cur_state:
            nr, dn, sg = D9_loop[r_idx]
            nn = n_pos + dn
            nxt_state.append((nr, nn, sgn * sg))
            if abs(nn) > max_abs:
                max_abs = abs(nn)
        for r_idx, n_pos, sgn in cur_rev_state:
            nr, dn, sg = D9_rev_loop[r_idx]
            nn = n_pos + dn
            nxt_rev_state.append((nr, nn, sgn * sg))
            if abs(nn) > max_abs_rev:
                max_abs_rev = abs(nn)
        cur_state = nxt_state
        cur_rev_state = nxt_rev_state
        ratio = F(max_abs, t)
        ratio_rev = F(max_abs_rev, t)
        if ratio > max_c_outer:
            max_c_outer = ratio
        if ratio_rev > max_c_outer_rev:
            max_c_outer_rev = ratio_rev
        c_outer_by_t.append(float(ratio))
        c_outer_rev_by_t.append(float(ratio_rev))
        if t in (1, 2, 3, 5, 10, 15, 30, 60, 90, 120):
            max_n_by_t[str(t)] = {"max_abs_n": max_abs, "c_outer_t": str(ratio), "c_outer_rev_t": str(ratio_rev)}

    f_counts = Counter(e8.pair(r, TDAY) for r in roots)
    max_abs_f = max(abs(f) for f in f_counts)
    c_front_exact = F(max_abs_f, 30)

    # 4. Exact 240-root D_9 orbit decomposition and Bloch dispersion M_{D9}(k)
    seen_orbit = [False] * N
    orbits = []
    for i in range(N):
        if seen_orbit[i]:
            continue
        cyc = []
        cur = i
        f_sum = 0
        s_prod = 1
        while not seen_orbit[cur]:
            seen_orbit[cur] = True
            cyc.append(cur)
            nxt, dn, sg = D9_loop[cur]
            f_sum += dn
            s_prod *= sg
            cur = nxt
        assert cur == i
        orbits.append({
            "length": len(cyc),
            "frame_shift": f_sum,
            "loop_holonomy": s_prod,
            "vg_exact": str(F(f_sum, len(cyc))),
            "vg_float": float(F(f_sum, len(cyc))),
        })

    orbit_summary = Counter((o["length"], o["frame_shift"], o["loop_holonomy"]) for o in orbits)
    assert all(o["loop_holonomy"] == 1 or (30 // o["length"]) % 2 == 0 for o in orbits)

    # Verify M_{D9}(k) numerically against exact cycle eigenvalues and M_{480, Chevalley}(k)
    bloch_checks = {}
    for k_val in (0.0, 0.3, math.pi / 2.0, math.pi):
        # Build 240x240 M(k)
        M240 = [[0j] * N for _ in range(N)]
        for r_idx in range(N):
            nr, dn, sg = D9_loop[r_idx]
            M240[nr][r_idx] = sg * cmath.exp(-1j * k_val * dn)
        # Check unitarity M^H M = I
        max_unit_err = 0.0
        for r_idx in range(N):
            nr, dn, sg = D9_loop[r_idx]
            val = M240[nr][r_idx]
            err = abs(abs(val) - 1.0)
            if err > max_unit_err:
                max_unit_err = err
        # Check trace of M^p for p = 1, 2, 5, 30 against exact cycle formula
        exact_eig_list = []
        for o in orbits:
            L = o["length"]
            Fa = o["frame_shift"]
            Sa = o["loop_holonomy"]
            phi_s = math.pi if Sa == -1 else 0.0
            for m in range(L):
                omega = (2.0 * math.pi * m + phi_s + k_val * Fa) / L
                exact_eig_list.append(cmath.exp(-1j * omega))

        def mat_mul_c(A, B):
            n = len(A)
            res = [[0j] * n for _ in range(n)]
            for i_r in range(n):
                ai = A[i_r]
                for kk in range(n):
                    aik = ai[kk]
                    if aik == 0j:
                        continue
                    bk = B[kk]
                    for j_c in range(n):
                        res[i_r][j_c] += aik * bk[j_c]
            return res

        # Sparse power on M240 directly via action
        trace_errs = {}
        for p in (1, 2, 5, 30):
            # Compute diagonal of M240^p by advancing each basis state p steps
            tr_num = 0j
            diag_err_30 = 0.0
            for r_idx in range(N):
                cur_r = r_idx
                amp = 1.0 + 0j
                for _ in range(p):
                    nr, dn, sg = D9_loop[cur_r]
                    amp *= sg * cmath.exp(-1j * k_val * dn)
                    cur_r = nr
                if cur_r == r_idx:
                    tr_num += amp
                if p == 30:
                    target = cmath.exp(-1j * k_val * e8.pair(roots[r_idx], TDAY))
                    diag_err_30 = max(diag_err_30, abs(amp - target))
            tr_ana = sum(lam ** p for lam in exact_eig_list)
            trace_errs[str(p)] = abs(tr_num - tr_ana)
        bloch_checks[f"{k_val:.4f}"] = {
            "unitarity_err": max_unit_err,
            "trace_errs_p_1_2_5_30": trace_errs,
            "M30_diag_err": diag_err_30,
        }

    # Verify folded 480x480 C_9 Chevalley Bloch matrix at k=0.3: Tr(M480^2) == Tr(M240(0.3)^2) + Tr(M240(0.3+pi)^2)
    k_test = 0.3
    tr_480_p2 = 0j
    for parity in (0, 1):
        for r_idx in range(N):
            cur_r, cur_p, amp = r_idx, parity, 1.0 + 0j
            for _ in range(2):
                w, sg = apply_word(C9, D9_word, stack.of_pair(roots[cur_r], cur_p), 1)
                nr = idx_map[stack.w_of(w)]
                nf = stack.frame_of(w)
                # unit cell of size 2: n = 2*m + parity -> nf = 2*m' + new_p, dm = (nf - new_p)//2
                new_p = nf & 1
                dm = (nf - new_p) >> 1
                # With unit-cell Fourier factor exp(-i * (2*k_test) * dm)
                amp *= sg * cmath.exp(-1j * (2.0 * k_test) * dm)
                cur_r, cur_p = nr, new_p
            if cur_r == r_idx and cur_p == parity:
                tr_480_p2 += amp
    tr_240_sum = 0j
    for kk in (k_test, k_test + math.pi):
        for o in orbits:
            L, Fa, Sa = o["length"], o["frame_shift"], o["loop_holonomy"]
            phi_s = math.pi if Sa == -1 else 0.0
            for m in range(L):
                omega = (2.0 * math.pi * m + phi_s + kk * Fa) / L
                tr_240_sum += cmath.exp(-2j * omega)
    chevalley_480_equiv_err = abs(tr_480_p2 - tr_240_sum)

    # 5. Superposition & interference test in Part 1a
    # Case A: two distinct-orbit roots launched at (r_a, -3) and (r_b, +3)
    r_a = idx_map[e8.THETA]
    r_b = idx_map[e8.node(0)]
    # Check if r_b is in the same D9 orbit as r_a
    orb_a = set()
    c_tmp = r_a
    while c_tmp not in orb_a:
        orb_a.add(c_tmp)
        c_tmp = D9_loop[c_tmp][0]
    assert r_b not in orb_a

    def evolve_1a_packet(init_dict, ticks):
        st = dict(init_dict)
        for _ in range(ticks):
            nxt = {}
            for (ri, np_), amp in st.items():
                nr, dn, sg = D9_loop[ri]
                key = (nr, np_ + dn)
                nxt[key] = nxt.get(key, 0.0) + sg * amp
            st = nxt
        return st

    p1 = {(r_a, -3): 1.0}
    p2 = {(r_b, 3): 1.0}
    p12 = {(r_a, -3): 1.0 / math.sqrt(2.0), (r_b, 3): 1.0 / math.sqrt(2.0)}
    max_overlap_distinct = 0.0
    max_lin_err_1a = 0.0
    max_norm_err_1a = 0.0
    s1, s2, s12 = dict(p1), dict(p2), dict(p12)
    for _ in range(1, 61):
        s1 = evolve_1a_packet(s1, 1)
        s2 = evolve_1a_packet(s2, 1)
        s12 = evolve_1a_packet(s12, 1)
        # Check linearity
        lin = {}
        for k_, v_ in s1.items():
            lin[k_] = lin.get(k_, 0.0) + v_ / math.sqrt(2.0)
        for k_, v_ in s2.items():
            lin[k_] = lin.get(k_, 0.0) + v_ / math.sqrt(2.0)
        l_err = max(abs(s12.get(k_, 0.0) - lin.get(k_, 0.0)) for k_ in set(s12) | set(lin))
        max_lin_err_1a = max(max_lin_err_1a, l_err)
        n_err = abs(sum(abs(v_) ** 2 for v_ in s12.values()) - 1.0)
        max_norm_err_1a = max(max_norm_err_1a, n_err)
        # Interference visibility across shared sites
        for k_ in set(s1) & set(s2):
            i1 = abs(s1[k_]) ** 2
            i2 = abs(s2[k_]) ** 2
            i12 = abs(s1[k_] + s2[k_]) ** 2
            vis = abs(i12 - i1 - i2) / (i1 + i2)
            max_overlap_distinct = max(max_overlap_distinct, vis)

    # Case B: same-orbit collision at t = 15 (start r_a at n=0 and its t=15 image? No, start r_a at n=0 and r_a2 at n=-d)
    # Put packet 2 at (r_a_step15_partner? No, if we launch r_a at n=0 and D9^15(r_a) at n=n_15? Wait: at t=15, (r_a, 0) reaches (r_15, n_15).
    # Instead, launch two packets on the same orbit separated by 15 ticks? Then they never meet!
    # Only if one packet starts ahead and the other catches up, i.e. same target (r, n) at some t! Since D9 is a bijection, two distinct initial sites NEVER land on the same (r, n)!)
    # Wait: verify that! Because D9 is a bijection on 240 x Z, distinct initial delta states stay strictly orthogonal forever!
    # The ONLY way two packets overlap in Part 1a is if they ALREADY share support at t=0 (e.g. a 2-site superposition on the same root!).
    # Test two packets that share support at t=0 on (r_a, 0) with spin/phase? Since 1D scalar, same site interferes trivially V=1.

    return {
        "runtime_s": round(time.time() - t_start, 3),
        "NF9_sq_signs_n0": dict(nf2_signs[0]),
        "NF9_sq_signs_n1": dict(nf2_signs[1]),
        "NG9_sq_signs_n0": dict(ng2_signs[0]),
        "NG9_sq_signs_n1": dict(ng2_signs[1]),
        "chevalley_n_diffs_out_of_240": {"NF9": nf_n_diff, "NG9": ng_n_diff, "ND9": nd9_n_diff},
        "loop_gauge_n_diffs_out_of_240": {"NF9": nf_loop_n_diff, "NG9": ng_loop_n_diff},
        "ND9_pow30_chevalley_n0": dict(d30_chevalley[0]),
        "ND9_pow30_chevalley_n1": dict(d30_chevalley[1]),
        "ND9_pow30_loop_n0": dict(d30_loop[0]),
        "ND9_pow30_loop_n1": dict(d30_loop[1]),
        "ND9_rev_pow30_chevalley_n0": dict(d30_rev_chevalley[0]),
        "ND9_rev_pow30_loop_n0": dict(d30_rev_loop[0]),
        "f_day_distribution": {str(k): v for k, v in sorted(f_counts.items())},
        "max_abs_f_day": max_abs_f,
        "c_outer_sup_t1_120": str(max_c_outer),
        "c_outer_rev_sup_t1_120": str(max_c_outer_rev),
        "c_front_exact": str(c_front_exact),
        "c_front_float": float(c_front_exact),
        "max_n_selected_ticks": max_n_by_t,
        "orbit_cycles_summary": {f"L={k[0]},F={k[1]},S={k[2]}": v for k, v in sorted(orbit_summary.items())},
        "exact_vg_values_present": sorted({o["vg_float"] for o in orbits}),
        "exact_vg_fractions_present": sorted({o["vg_exact"] for o in orbits}, key=lambda s: float(F(s))),
        "bloch_240_checks": bloch_checks,
        "chevalley_480_vs_240_folded_trace_err": chevalley_480_equiv_err,
        "superposition_linearity_err": max_lin_err_1a,
        "l2_norm_err": max_norm_err_1a,
        "distinct_delta_packets_visibility": max_overlap_distinct,
        "bijection_prevents_collision_note": "Because N_{D9} is a signed bijection on 240 x Z, any two packets with disjoint initial support remain strictly disjoint for all t.",
    }


# ---------------------------------------------------------------------------
# Part 1b: Coherent coupled 16D Weil half-steps W_{G9} W_{F9} (PUT IN)
# ---------------------------------------------------------------------------
def build_part1b_operators():
    ctx = build_basis_B_and_U1_to_8()
    p1 = run1512_part1(ctx)
    U_q2 = p1["_U_exact"]
    I16_q2 = q2_mat_eye(16)
    negI16_q2 = q2_mat_scale(-1, I16_q2)

    # T_k = U_k^2 in exact Q(sqrt(2))
    T_q2 = [q2_mat_mul(Uk, Uk) for Uk in U_q2]
    T_sp = []
    for k in range(9):
        Tk = T_q2[k]
        # Verify exact integer skew-symmetric signed permutation with T_k^2 = -I
        assert q2_mat_mul(Tk, Tk) == negI16_q2
        assert q2_mat_T(Tk) == q2_mat_scale(-1, Tk)
        perm = [0] * 16
        sgn = [0] * 16
        for j in range(16):
            nz = []
            for i in range(16):
                val = Tk[i][j]
                assert val[1] == 0
                if val[0] != 0:
                    assert val[0] in (1, -1)
                    nz.append((i, int(val[0])))
            assert len(nz) == 1
            perm[j] = nz[0][0]
            sgn[j] = nz[0][1]
        T_sp.append((tuple(perm), tuple(sgn)))

    # Verify exact commutation inside F9 and inside G9 for both T_k and geometric s_k
    roots = e8.ROOTS
    idx_map = e8.INDEX
    s_act = []
    for k in range(8):
        s_act.append([idx_map[e8.mirror_node(k, r)] for r in roots])
    s_act.append([idx_map[e8.mirror_root(e8.THETA, r)] for r in roots])
    dn8 = [r[7] for r in roots]

    for grp in (F9_NODES, G9_NODES):
        for i in grp:
            for j in grp:
                assert q2_mat_mul(T_q2[i], T_q2[j]) == q2_mat_mul(T_q2[j], T_q2[i])
                for r_idx in range(240):
                    # Check s_i(s_j(r, n)) == s_j(s_i(r, n)) including frame shift
                    r1 = s_act[j][r_idx]
                    dn1 = dn8[r_idx] if j == 8 else 0
                    r2 = s_act[i][r1]
                    dn2 = dn1 + (dn8[r1] if i == 8 else 0)

                    ra = s_act[i][r_idx]
                    dna = dn8[r_idx] if i == 8 else 0
                    rb = s_act[j][ra]
                    dnb = dna + (dn8[ra] if j == 8 else 0)
                    assert r2 == rb and dn2 == dnb

    # Precompute flat 3840 index maps for k = 0..8
    inv_s2 = 1.0 / math.sqrt(2.0)
    dst_idx = []
    dst_sgn = []
    for k in range(9):
        di = [0] * 3840
        ds = [0.0] * 3840
        perm, sgn = T_sp[k]
        sk = s_act[k]
        for r in range(240):
            nr16 = sk[r] * 16
            r16 = r * 16
            for s in range(16):
                di[r16 + s] = nr16 + perm[s]
                ds[r16 + s] = sgn[s] * inv_s2
        dst_idx.append(di)
        dst_sgn.append(ds)

    # Precompute active root blocks for k=8 grouped by dn in {-2, -1, 0, 1, 2}
    dn_groups = {-2: [], -1: [], 0: [], 1: [], 2: []}
    for r in range(240):
        dn_groups[dn8[r]].append(r)

    return {
        "T_q2": T_q2,
        "T_sp": T_sp,
        "s_act": s_act,
        "dn8": dn8,
        "dn_groups": dn_groups,
        "dst_idx": dst_idx,
        "dst_sgn": dst_sgn,
        "inv_s2": inv_s2,
    }


def apply_Wk_real(ops, k, frames):
    """Apply real orthogonal W_k = (I x I + s_k x T_k)/sqrt(2) to sparse frame dict {n: list[3840]}."""
    di = ops["dst_idx"][k]
    ds = ops["dst_sgn"][k]
    inv_s2 = ops["inv_s2"]
    if k != 8:
        new_frames = {}
        for n, vec in frames.items():
            out = [x * inv_s2 for x in vec]
            for i in range(3840):
                vi = vec[i]
                if vi != 0.0:
                    out[di[i]] += ds[i] * vi
            new_frames[n] = out
        return new_frames
    else:
        dn8 = ops["dn8"]
        new_frames = {}
        for n, vec in frames.items():
            out0 = new_frames.get(n)
            if out0 is None:
                out0 = [0.0] * 3840
                new_frames[n] = out0
            for i in range(3840):
                vi = vec[i]
                if vi != 0.0:
                    out0[i] += inv_s2 * vi
            for r in range(240):
                base = r * 16
                # Check if any of the 16 spinor components at root r are nonzero
                has_nz = False
                for i in range(base, base + 16):
                    if vec[i] != 0.0:
                        has_nz = True
                        break
                if not has_nz:
                    continue
                nn = n + dn8[r]
                out1 = new_frames.get(nn)
                if out1 is None:
                    out1 = [0.0] * 3840
                    new_frames[nn] = out1
                for i in range(base, base + 16):
                    vi = vec[i]
                    if vi != 0.0:
                        out1[di[i]] += ds[i] * vi
        return new_frames


def apply_halfstep_real(ops, nodes, frames):
    cur = frames
    for k in nodes:
        cur = apply_Wk_real(ops, k, cur)
    return cur


def apply_Wk_kspace(ops, k, k_val, vec, deriv=False):
    """Apply k-space W_k(k) (or d W_k(k)/dk if deriv=True and k==8) to complex list[3840]."""
    di = ops["dst_idx"][k]
    ds = ops["dst_sgn"][k]
    inv_s2 = ops["inv_s2"]
    if k != 8:
        assert not deriv
        out = [x * inv_s2 for x in vec]
        for i in range(3840):
            vi = vec[i]
            if vi != 0j:
                out[di[i]] += ds[i] * vi
        return out
    else:
        dn8 = ops["dn8"]
        phase_fac = {
            dn: (-1j * dn if deriv else 1.0) * cmath.exp(-1j * k_val * dn)
            for dn in (-2, -1, 0, 1, 2)
        }
        if deriv:
            out = [0j] * 3840
        else:
            out = [x * inv_s2 for x in vec]
        for r in range(240):
            pf = phase_fac[dn8[r]]
            if pf == 0j:
                continue
            base = r * 16
            for i in range(base, base + 16):
                vi = vec[i]
                if vi != 0j:
                    out[di[i]] += (ds[i] * pf) * vi
        return out


def apply_Mk(ops, k_val, vec, order="five_first", adjoint=False):
    seq = (F9_NODES + G9_NODES) if order == "five_first" else (G9_NODES + F9_NODES)
    if not adjoint:
        cur = vec
        for k in seq:
            cur = apply_Wk_kspace(ops, k, k_val, cur, deriv=False)
        return cur
    else:
        # Adjoint: reverse order and replace W_k(k) by W_k(k)^H (transpose T_k -> -T_k, phase conj)
        inv_s2 = ops["inv_s2"]
        di_all = ops["dst_idx"]
        ds_all = ops["dst_sgn"]
        dn8 = ops["dn8"]
        cur = vec
        for k in reversed(seq):
            di = di_all[k]
            ds = ds_all[k]
            if k != 8:
                out = [x * inv_s2 for x in cur]
                for i in range(3840):
                    # W_k^T: (I - s_k x T_k)/sqrt(2)?? Wait: (s_k x T_k)^T = s_k x (-T_k)
                    # Wait: M_{d, i} = ds[i], so (M^T)_{i, d} = ds[i] -> out[i] += ds[i] * cur[di[i]]!
                    out[i] += ds[i] * cur[di[i]]
                cur = out
            else:
                phase_conj = {dn: cmath.exp(1j * k_val * dn) for dn in (-2, -1, 0, 1, 2)}
                out = [x * inv_s2 for x in cur]
                for r in range(240):
                    pf = phase_conj[dn8[r]]
                    base = r * 16
                    for i in range(base, base + 16):
                        out[i] += (ds[i] * pf) * cur[di[i]]
                cur = out
        return cur


def apply_dMk_dk(ops, k_val, vec, order="five_first"):
    """Apply d M(k) / dk using product rule (only W_8 depends on k)."""
    seq = (F9_NODES + G9_NODES) if order == "five_first" else (G9_NODES + F9_NODES)
    cur = vec
    for k in seq:
        cur = apply_Wk_kspace(ops, k, k_val, cur, deriv=(k == 8))
    return cur


def frame_stats(frames, tol=1e-14):
    prob_n = {}
    for n, vec in frames.items():
        p = sum(x * x for x in vec)
        if p > 0.0:
            prob_n[n] = p
    tot = sum(prob_n.values())
    nz_tol = [n for n, p in prob_n.items() if p > tol * tol]
    min_n = min(nz_tol) if nz_tol else 0
    max_n = max(nz_tol) if nz_tol else 0
    mean_n = sum(n * p for n, p in prob_n.items()) / tot
    var_n = sum((n - mean_n) ** 2 * p for n, p in prob_n.items()) / tot
    sigma_n = math.sqrt(max(0.0, var_n))
    peak_n = max(prob_n, key=lambda n: prob_n[n])

    # Symmetric 99% and 99.9% probability radii around 0 (and around mean)
    sorted_abs = sorted(prob_n.items(), key=lambda kv: abs(kv[0]))
    cum = 0.0
    r99 = 0
    r999 = 0
    got99 = False
    for n, p in sorted_abs:
        cum += p / tot
        if not got99 and cum >= 0.99:
            r99 = abs(n)
            got99 = True
        if cum >= 0.999:
            r999 = abs(n)
            break

    return {
        "tot_norm": tot,
        "min_n": min_n,
        "max_n": max_n,
        "mean_n": mean_n,
        "sigma_n": sigma_n,
        "peak_n": peak_n,
        "r99": r99,
        "r999": r999,
        "prob_n": prob_n,
    }


def log_log_slope(ts, sigmas):
    xs = [math.log(t) for t, s in zip(ts, sigmas) if s > 1e-12]
    ys = [math.log(s) for t, s in zip(ts, sigmas) if s > 1e-12]
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den if den > 0 else 0.0


def jacobi_sym_eigs(A, max_iter=500):
    """Exact real symmetric Jacobi eigenvalue solver for small m x m matrix."""
    m = len(A)
    M = [row[:] for row in A]
    for _ in range(max_iter):
        p, q = 0, 1
        max_val = 0.0
        for i in range(m):
            for j in range(i + 1, m):
                if abs(M[i][j]) > max_val:
                    max_val = abs(M[i][j])
                    p, q = i, j
        if max_val < 1e-13:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, app - aqq)
        c, s = math.cos(theta), math.sin(theta)
        for i in range(m):
            if i != p and i != q:
                mip, miq = M[i][p], M[i][q]
                M[i][p] = M[p][i] = c * mip + s * miq
                M[i][q] = M[q][i] = -s * mip + c * miq
        M[p][p] = c * c * app + 2.0 * c * s * apq + s * s * aqq
        M[q][q] = s * s * app - 2.0 * c * s * apq + c * c * aqq
        M[p][q] = M[q][p] = 0.0
    return sorted([M[i][i] for i in range(m)])


def lanczos_velocity_bounds(ops, k_val, T_avg=25, m_lanczos=14, order="five_first", seed=42):
    """Estimate extremal eigenvalues of time-averaged velocity operator bar{D}_T(k) via Hermitian Lanczos."""
    rng = random.Random(seed)
    v0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3840)]
    nrm0 = math.sqrt(sum(abs(x) ** 2 for x in v0))
    v0 = [x / nrm0 for x in v0]

    def apply_barD(vec):
        # bar{D}_T |v> = (1/T) sum_{t=0}^{T-1} M^{-t} D M^t |v>
        # Compute M^t |v> for t=0..T-1
        powers = [vec]
        cur = vec
        for _ in range(T_avg - 1):
            cur = apply_Mk(ops, k_val, cur, order=order, adjoint=False)
            powers.append(cur)
        # Apply D = i M^H M' to each, then propagate backwards M^{-t} using Horner accumulation
        acc = [0j] * 3840
        for t in range(T_avg - 1, -1, -1):
            # Apply D(k) to powers[t]: i * M^H (M' powers[t])
            mp = apply_dMk_dk(ops, k_val, powers[t], order=order)
            d_pt = apply_Mk(ops, k_val, mp, order=order, adjoint=True)
            for idx in range(3840):
                acc[idx] += 1j * d_pt[idx]
            if t > 0:
                acc = apply_Mk(ops, k_val, acc, order=order, adjoint=True)
        inv_T = 1.0 / T_avg
        return [x * inv_T for x in acc]

    alphas = []
    betas = []
    q_prev = [0j] * 3840
    q_cur = v0
    beta_prev = 0.0
    for j in range(m_lanczos):
        w = apply_barD(q_cur)
        if j > 0:
            w = [wi - beta_prev * pi for wi, pi in zip(w, q_prev)]
        alpha_j = sum(qc.conjugate() * wi for qc, wi in zip(q_cur, w)).real
        alphas.append(alpha_j)
        w = [wi - alpha_j * qc for wi, qc in zip(w, q_cur)]
        beta_j = math.sqrt(sum(abs(x) ** 2 for x in w))
        if j + 1 < m_lanczos:
            betas.append(beta_j)
            if beta_j < 1e-12:
                break
            q_prev = q_cur
            q_cur = [x / beta_j for x in w]
            beta_prev = beta_j

    dim = len(alphas)
    Tmat = [[0.0] * dim for _ in range(dim)]
    for i in range(dim):
        Tmat[i][i] = alphas[i]
        if i + 1 < dim:
            Tmat[i][i + 1] = Tmat[i + 1][i] = betas[i]
    eigs = jacobi_sym_eigs(Tmat)
    return eigs[0], eigs[-1], eigs


def run_part1b():
    t_start = time.time()
    ops = build_part1b_operators()
    roots = e8.ROOTS
    idx_map = e8.INDEX

    # 1. Numerical verification of order-independence inside F9 and G9, and l^2 norm conservation
    rng = random.Random(1573)
    rand_vec = [rng.gauss(0, 1) for _ in range(3840)]
    rnrm = math.sqrt(sum(x * x for x in rand_vec))
    rand_frames = {0: [x / rnrm for x in rand_vec]}

    f_fwd = apply_halfstep_real(ops, F9_NODES, rand_frames)
    f_rev = apply_halfstep_real(ops, tuple(reversed(F9_NODES)), rand_frames)
    g_fwd = apply_halfstep_real(ops, G9_NODES, rand_frames)
    g_rev = apply_halfstep_real(ops, tuple(reversed(G9_NODES)), rand_frames)

    f_order_err = max(
        abs(f_fwd[n][i] - f_rev[n][i])
        for n in set(f_fwd) | set(f_rev)
        for i in range(3840)
    )
    g_order_err = max(
        abs(g_fwd[n][i] - g_rev[n][i])
        for n in set(g_fwd) | set(g_rev)
        for i in range(3840)
    )
    wf_norm_err = abs(sum(sum(x * x for x in v) for v in f_fwd.values()) - 1.0)
    wg_norm_err = abs(sum(sum(x * x for x in v) for v in g_fwd.values()) - 1.0)

    # Check k-space unitarity M(k)^H M(k) = I at k = 0.7
    v_test = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3840)]
    vn = math.sqrt(sum(abs(x) ** 2 for x in v_test))
    v_test = [x / vn for x in v_test]
    mv = apply_Mk(ops, 0.7, v_test)
    mh_mv = apply_Mk(ops, 0.7, mv, adjoint=True)
    kspace_unitarity_err = max(abs(a - b) for a, b in zip(mh_mv, v_test))

    # 2. Evolve localized states for t = 1..60 ticks
    theta_idx = idx_map[e8.THETA]
    r0_idx = 0
    # Find a root with f_day = +6
    max_f_idx = next(i for i, r in enumerate(roots) if e8.pair(r, TDAY) == 6)

    def run_evolution(r_init_idx, s_init=0, ticks=60, order="five_first"):
        seq = (F9_NODES + G9_NODES) if order == "five_first" else (G9_NODES + F9_NODES)
        frames = {0: [0.0] * 3840}
        frames[0][r_init_idx * 16 + s_init] = 1.0
        ts = []
        sigmas = []
        means = []
        c_outers = []
        v_peaks = []
        v_99s = []
        v_999s = []
        max_norm_err = 0.0
        overlap_30 = None
        overlap_60 = None
        snap = {}
        for t in range(1, ticks + 1):
            frames = apply_halfstep_real(ops, seq, frames)
            st = frame_stats(frames, tol=1e-14)
            max_norm_err = max(max_norm_err, abs(st["tot_norm"] - 1.0))
            c_out = max(abs(st["min_n"]), abs(st["max_n"])) / float(t)
            ts.append(t)
            sigmas.append(st["sigma_n"])
            means.append(st["mean_n"])
            c_outers.append(c_out)
            v_peaks.append(st["peak_n"] / float(t))
            v_99s.append(st["r99"] / float(t))
            v_999s.append(st["r999"] / float(t))
            if t == 30 and 0 in frames:
                overlap_30 = abs(frames[0][r_init_idx * 16 + s_init])
            if t == 60 and 0 in frames:
                overlap_60 = abs(frames[0][r_init_idx * 16 + s_init])
            if t in (1, 2, 5, 10, 15, 20, 30, 40, 50, 60):
                snap[str(t)] = {
                    "min_n": st["min_n"],
                    "max_n": st["max_n"],
                    "c_outer_t": round(c_out, 6),
                    "mean_n": round(st["mean_n"], 6),
                    "sigma_n": round(st["sigma_n"], 6),
                    "peak_n": st["peak_n"],
                    "r99": st["r99"],
                    "r999": st["r999"],
                    "v_99_t": round(st["r99"] / float(t), 6),
                    "v_999_t": round(st["r999"] / float(t), 6),
                }
        return {
            "max_norm_err": max_norm_err,
            "sup_c_outer": max(c_outers),
            "c_outer_t1": c_outers[0],
            "c_outer_t60": c_outers[-1],
            "v_peak_t60": v_peaks[-1],
            "v_99_t60": v_99s[-1],
            "v_999_t60": v_999s[-1],
            "sigma_t30": sigmas[29],
            "sigma_t60": sigmas[-1],
            "alpha_10_60": log_log_slope(ts[9:], sigmas[9:]),
            "alpha_20_60": log_log_slope(ts[19:], sigmas[19:]),
            "alpha_30_60": log_log_slope(ts[29:], sigmas[29:]),
            "overlap_init_t30": overlap_30 if overlap_30 is not None else 0.0,
            "overlap_init_t60": overlap_60 if overlap_60 is not None else 0.0,
            "snapshots": snap,
        }

    evo_theta = run_evolution(theta_idx, 0, ticks=60, order="five_first")
    evo_r0 = run_evolution(r0_idx, 0, ticks=60, order="five_first")
    evo_maxf = run_evolution(max_f_idx, 0, ticks=60, order="five_first")
    evo_theta_rev = run_evolution(theta_idx, 0, ticks=60, order="four_first")

    # 3. Bloch group velocity spectrum via Lanczos on bar{D}_T(k)
    k_grid = [0.0, math.pi / 4.0, math.pi / 2.0, math.pi]
    bloch_vg = {}
    vg_max_obs = 0.0
    for kv in k_grid:
        t_avg = 28 if abs(kv - math.pi / 4.0) < 1e-9 else 16
        m_lan = 10
        vmin, vmax, _ = lanczos_velocity_bounds(ops, kv, T_avg=t_avg, m_lanczos=m_lan, order="five_first")
        vg_max_obs = max(vg_max_obs, abs(vmin), abs(vmax))
        entry = {
            "T_avg": t_avg,
            "m_lanczos": m_lan,
            "five_first_vg_min": round(vmin, 6),
            "five_first_vg_max": round(vmax, 6),
        }
        if abs(kv - math.pi / 4.0) < 1e-9:
            vmin_r, vmax_r, _ = lanczos_velocity_bounds(ops, kv, T_avg=16, m_lanczos=10, order="four_first")
            entry["four_first_vg_min"] = round(vmin_r, 6)
            entry["four_first_vg_max"] = round(vmax_r, 6)
        bloch_vg[f"{kv:.4f}"] = entry

    # 4. Waves that add: linear superposition & two-packet interference visibility
    # Test three pairs:
    #   (A) Separated d=3: (theta, -3, e0) and (theta, +3, e0)
    #   (B) Adjacent frames: (theta, 0, e0) and (theta, 1, e0)
    #   (C) Orthogonal spinors same site: (theta, 0, e0) and (theta, 0, e1)
    inv_s2 = ops["inv_s2"]
    seq_51 = F9_NODES + G9_NODES

    def run_interference_pair(f1_init, f2_init, ticks=40, check_lin=False):
        p1 = {n: v[:] for n, v in f1_init.items()}
        p2 = {n: v[:] for n, v in f2_init.items()}
        p12 = {}
        if check_lin:
            for n in set(p1) | set(p2):
                v1 = p1.get(n)
                v2 = p2.get(n)
                p12[n] = [((v1[i] if v1 else 0.0) + (v2[i] if v2 else 0.0)) * inv_s2 for i in range(3840)]

        max_lin_err = 0.0
        max_norm_err = 0.0
        vis_by_t = {}
        peak_v_max = 0.0
        for t in range(1, ticks + 1):
            p1 = apply_halfstep_real(ops, seq_51, p1)
            p2 = apply_halfstep_real(ops, seq_51, p2)
            if check_lin:
                p12 = apply_halfstep_real(ops, seq_51, p12)
                all_n = set(p1) | set(p2) | set(p12)
                for n in all_n:
                    v1 = p1.get(n)
                    v2 = p2.get(n)
                    v12 = p12.get(n)
                    for i in range(3840):
                        val_sum = ((v1[i] if v1 else 0.0) + (v2[i] if v2 else 0.0)) * inv_s2
                        val_12 = v12[i] if v12 else 0.0
                        err = abs(val_12 - val_sum)
                        if err > max_lin_err:
                            max_lin_err = err
                norm_12 = sum(sum(x * x for x in v) for v in p12.values())
                max_norm_err = max(max_norm_err, abs(norm_12 - 1.0))

            v_max_t = 0.0
            sum_abs_delta = 0.0
            sum_i1_i2 = 0.0
            overlap_frames = 0
            for n in set(p1) & set(p2):
                v1 = p1[n]
                v2 = p2[n]
                i1 = sum(x * x for x in v1)
                i2 = sum(x * x for x in v2)
                if min(i1, i2) > 1e-10:
                    overlap_frames += 1
                    i_plus = sum((a + b) * (a + b) for a, b in zip(v1, v2))
                    delta = abs(i_plus - i1 - i2)
                    vis = delta / (i1 + i2)
                    if vis > v_max_t:
                        v_max_t = vis
                    sum_abs_delta += delta
                    sum_i1_i2 += (i1 + i2)
            if v_max_t > peak_v_max:
                peak_v_max = v_max_t
            if t in (5, 10, 15, 20, 25, 30, 35, 40):
                vis_by_t[str(t)] = {
                    "overlap_frames": overlap_frames,
                    "V_max": round(v_max_t, 6),
                    "V_integrated": round(sum_abs_delta / sum_i1_i2, 6) if sum_i1_i2 > 0 else 0.0,
                }
        out = {
            "peak_V_max_across_all_ticks": round(peak_v_max, 6),
            "visibility_by_tick": vis_by_t,
        }
        if check_lin:
            out["max_linear_superposition_err"] = max_lin_err
            out["max_l2_norm_err"] = max_norm_err
        return out

    def basis_vec(r_i, s_i):
        v = [0.0] * 3840
        v[r_i * 16 + s_i] = 1.0
        return v

    interf_d3 = run_interference_pair({-3: basis_vec(theta_idx, 0)}, {3: basis_vec(theta_idx, 0)}, ticks=40, check_lin=True)
    interf_adj = run_interference_pair({0: basis_vec(theta_idx, 0)}, {1: basis_vec(theta_idx, 0)}, ticks=30, check_lin=False)
    interf_spin = run_interference_pair({0: basis_vec(theta_idx, 0)}, {0: basis_vec(theta_idx, 1)}, ticks=30, check_lin=False)

    return {
        "runtime_s": round(time.time() - t_start, 3),
        "put_in": "W_k = (I x I + s_k x T_k) / sqrt(2) with T_k = U_k^2 from run1512 Basis B, plus l^2 amplitude norm",
        "F9_order_independence_err": f_order_err,
        "G9_order_independence_err": g_order_err,
        "WF9_norm_err": wf_norm_err,
        "WG9_norm_err": wg_norm_err,
        "kspace_unitarity_err": kspace_unitarity_err,
        "analytical_vg_bound": math.sqrt(2.0),
        "evolutions_60_ticks": {
            "theta_five_first": evo_theta,
            "r0_five_first": evo_r0,
            "maxf_five_first": evo_maxf,
            "theta_four_first": evo_theta_rev,
        },
        "bloch_vg_lanczos": bloch_vg,
        "vg_max_observed_lanczos": vg_max_obs,
        "interference_tests": {
            "separated_d3_theta": interf_d3,
            "adjacent_n0_vs_n1_theta": interf_adj,
            "orthogonal_spinors_e0_vs_e1_n0_theta": interf_spin,
        },
    }


def main():
    t0 = time.time()
    p1a = run_part1a()
    p1b = run_part1b()
    res = {
        "run": 1573,
        "wave": "21A",
        "trial": 1,
        "open_debt": "Step from One (1, 0, whole ticks) to E_8 is NOT solid; biggest open debt.",
        "total_runtime_s": round(time.time() - t0, 3),
        "part_1a_bare_tits": p1a,
        "part_1b_coherent_weil": p1b,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
