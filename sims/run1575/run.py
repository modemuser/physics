"""Run 1575 (Wave 21C, Pre-Registered Trial #3):
Multi-dimensional half-steps, 8D affine Q(E_8) walk, and 3D A_3 / 4D A_4 light cones.

Clean crystal only: tower/ and sims/run1512, run1543, run1556.
Pure Python 3.9 stdlib only (int, Fraction, math, collections, json).
Zero long dashes anywhere. Zero comparisons with measured physical constants.
"""
import json
import math
import os
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, standard_model, wires  # noqa: E402
from sims.run1512.run import (  # noqa: E402
    Q2_INV_SQRT2,
    build_basis_B_and_U1_to_8,
    mat_eye,
    mat_mul,
    mat_neg,
    mat_T,
    sp_from_mat,
    sp_to_mat,
)
from sims.run1543.run import cluster_eigs, jacobi_sym_eigs  # noqa: E402
from sims.run1556.run import (  # noqa: E402
    _dyadic_from_q2,
    _dyadic_mul,
    dyadic_to_q2_mat,
    kron_int,
    q2_mat_from_int,
    q2_mat_mul,
    q2_mat_scale,
    q2_mat_T,
)


def fr_str(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def fit_loglog_slope(xs, ys):
    """Ordinary least squares slope of log(y) vs log(x)."""
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den if den > 0 else 0.0


def build_16d_spinor():
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    A_THETA = sp_to_mat(rho_B_q_root[e8.THETA])
    A_NEG_THETA = sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)])
    assert A_THETA == A_NEG_THETA
    hatT_16.append(A_THETA)

    I16 = mat_eye(16)
    negI16 = mat_neg(I16)
    C9 = stack.C9
    for k in range(9):
        Tk = hatT_16[k]
        assert mat_T(Tk) == mat_neg(Tk)
        assert mat_mul(Tk, Tk) == negI16
    for i in range(9):
        for j in range(i + 1, 9):
            ab = mat_mul(hatT_16[i], hatT_16[j])
            ba = mat_mul(hatT_16[j], hatT_16[i])
            if C9[i][j] == -1:
                assert ab == mat_neg(ba)
            else:
                assert ab == ba
    hatT_sp = [sp_from_mat(M) for M in hatT_16]
    return hatT_16, hatT_sp


# ---------------------------------------------------------------------------
# PART 3a.1: Unrestricted E_8 coherent walk W_{G8} W_{F8} on 240 x 16D
# ---------------------------------------------------------------------------
def run_part3a_e8_240(hatT_sp):
    print("=== PART 3a.1: E_8 (240 roots x 16D = 3,840 states) W_{G8} W_{F8}, t=1..40 ===")
    t0 = time.time()
    n_roots = len(e8.ROOTS)
    assert n_roots == 240

    # Precompute mirror permutations on 240 roots and orthonormal R^8 wire coordinates
    s_perm = [[e8.INDEX[e8.mirror_node(k, r)] for r in e8.ROOTS] for k in range(8)]
    wires_x = [wires.to_wires(r) for r in e8.ROOTS]
    wires_flt = [[float(c) for c in x] for x in wires_x]
    for idx_r, x in enumerate(wires_x):
        assert sum(c * c for c in x) == F(2)
        if idx_r < 20:
            r = e8.ROOTS[idx_r]
            for j in range(8):
                assert sum(x[m] * wires_x[j][m] for m in range(8)) == e8.pair(r, e8.ROOTS[j])

    F8 = [1, 2, 4, 6]
    G8 = [0, 3, 5, 7]

    def apply_W_k_int(vec, k):
        """Apply (I x I + s_k x T_k) to integer vector of length 240*16."""
        sp_r = s_perm[k]
        perm_t, sgn_t = hatT_sp[k]
        out = vec[:]
        for r in range(n_roots):
            sr16 = sp_r[r] * 16
            r16 = r * 16
            for a in range(16):
                v = vec[r16 + a]
                if v:
                    out[sr16 + perm_t[a]] += sgn_t[a] * v
        return out

    def evolve_e8(r0_idx, a0=0, tmax=40, order="FG"):
        psi = [0] * (n_roots * 16)
        psi[r0_idx * 16 + a0] = 1
        seq = F8 + G8 if order == "FG" else G8 + F8

        records = []
        for t in range(tmax + 1):
            norm_sq_int = sum(v * v for v in psi)
            scale_sq = 1 << (8 * t)  # (sqrt(2))^{8t * 2} = 2^{8t}
            assert norm_sq_int == scale_sq

            # Root marginal probabilities
            p_root = [0] * n_roots
            for r in range(n_roots):
                base = r * 16
                p_root[r] = sum(psi[base + a] * psi[base + a] for a in range(16))
            inv_scale = 1.0 / float(scale_sq)

            # Uncentered <x_i x_j> and mean <x_i>
            mean_x = [0.0] * 8
            C_uncent = [[0.0] * 8 for _ in range(8)]
            for r in range(n_roots):
                pr = p_root[r]
                if pr == 0:
                    continue
                pf = pr * inv_scale
                xr = wires_flt[r]
                for i in range(8):
                    xi = xr[i]
                    mean_x[i] += pf * xi
                    pix = pf * xi
                    row_c = C_uncent[i]
                    for j in range(i, 8):
                        row_c[j] += pix * xr[j]
            for i in range(8):
                for j in range(i):
                    C_uncent[i][j] = C_uncent[j][i]

            C_cent = [
                [C_uncent[i][j] - mean_x[i] * mean_x[j] for j in range(8)]
                for i in range(8)
            ]
            eigs_u = jacobi_sym_eigs(C_uncent)
            eigs_c = jacobi_sym_eigs(C_cent)
            tr_u = sum(eigs_u)
            assert abs(tr_u - 2.0) < 1e-10
            aniso_u = (eigs_u[-1] / eigs_u[0]) if eigs_u[0] > 1e-14 else None
            aniso_c = (eigs_c[-1] / eigs_c[0]) if eigs_c[0] > 1e-14 else None
            p_r0 = F(p_root[r0_idx], scale_sq)
            overlap0_sq = F(psi[r0_idx * 16 + a0] ** 2, scale_sq)
            active_roots = sum(1 for pr in p_root if pr > 0)
            records.append({
                "t": t,
                "active_roots": active_roots,
                "P_r0": float(p_r0),
                "overlap0_sq": float(overlap0_sq),
                "mean_x_norm": round(math.sqrt(sum(m * m for m in mean_x)), 8),
                "anisotropy_uncent": round(aniso_u, 8) if aniso_u is not None else None,
                "anisotropy_cent": round(aniso_c, 8) if aniso_c is not None else None,
                "eigs_uncent_min_max": [round(eigs_u[0], 8), round(eigs_u[-1], 8)],
            })

            if t < tmax:
                for k in seq:
                    psi = apply_W_k_int(psi, k)
        return records, psi

    # Identify matter root in copy (1, 0, 0)
    matter_r = next(
        r for r in e8.ROOTS
        if (r[5], r[6], r[7]) == (1, 0, 0) and sum(r) > 0
    )
    theta_idx = e8.INDEX[e8.THETA]
    matter_idx = e8.INDEX[matter_r]
    simple_idx = e8.INDEX[e8.node(0)]

    seeds = {
        "theta": (theta_idx, list(e8.THETA)),
        "matter_copy100": (matter_idx, list(matter_r)),
        "simple_node1": (simple_idx, list(e8.node(0))),
    }

    seed_results = {}
    final_psis = {}
    for name, (idx0, vec0) in seeds.items():
        recs, psi_end = evolve_e8(idx0, 0, tmax=40, order="FG")
        final_psis[name] = psi_end
        avg_aniso_20_40 = sum(r["anisotropy_uncent"] for r in recs[20:]) / 21.0
        max_ov_15 = recs[15]["overlap0_sq"]
        max_ov_30 = recs[30]["overlap0_sq"]
        max_ov_1_to_40 = max(r["overlap0_sq"] for r in recs[1:])
        t_max_ov = max(recs[1:], key=lambda r: r["overlap0_sq"])["t"]
        print(
            f"  [E8 seed={name}] t=40 active={recs[40]['active_roots']}/240, "
            f"aniso(t=40)={recs[40]['anisotropy_uncent']}, avg_aniso(20..40)={avg_aniso_20_40:.4f}, "
            f"ov(15)={max_ov_15:.6f}, ov(30)={max_ov_30:.6f}, max_ov={max_ov_1_to_40:.6f} at t={t_max_ov}"
        )
        seed_results[name] = {
            "root": vec0,
            "avg_anisotropy_uncent_t20_40": round(avg_aniso_20_40, 8),
            "overlap0_sq_t15": max_ov_15,
            "overlap0_sq_t30": max_ov_30,
            "max_overlap0_sq_t1_40": max_ov_1_to_40,
            "max_overlap_t": t_max_ov,
            "sample_ticks": [recs[t] for t in [0, 1, 2, 5, 10, 15, 20, 25, 30, 35, 40]],
            "all_aniso_uncent": [r["anisotropy_uncent"] for r in recs],
        }

    # Exact linearity check + float check at t=40: 3*psi_theta + 4*psi_matter
    psi_combo = [0] * (n_roots * 16)
    psi_combo[theta_idx * 16] = 3
    psi_combo[matter_idx * 16] = 4
    for _ in range(40):
        for k in F8 + G8:
            psi_combo = apply_W_k_int(psi_combo, k)
    lin_exact_diff = max(
        abs(psi_combo[i] - (3 * final_psis["theta"][i] + 4 * final_psis["matter_copy100"][i]))
        for i in range(n_roots * 16)
    )
    assert lin_exact_diff == 0

    # Float check for norm & superposition error (< 1e-13)
    inv_s2 = 1.0 / math.sqrt(2.0)
    def apply_W_k_flt(vec, k):
        sp_r = s_perm[k]
        perm_t, sgn_t = hatT_sp[k]
        out = vec[:]
        for r in range(n_roots):
            sr16 = sp_r[r] * 16
            r16 = r * 16
            for a in range(16):
                v = vec[r16 + a]
                if v != 0.0:
                    out[sr16 + perm_t[a]] += sgn_t[a] * v
        return [x * inv_s2 for x in out]

    pf_a = [0.0] * (n_roots * 16); pf_a[theta_idx * 16] = 1.0
    pf_b = [0.0] * (n_roots * 16); pf_b[matter_idx * 16] = 1.0
    pf_c = [0.0] * (n_roots * 16); pf_c[theta_idx * 16] = 0.6; pf_c[matter_idx * 16] = 0.8
    for _ in range(40):
        for k in F8 + G8:
            pf_a = apply_W_k_flt(pf_a, k)
            pf_b = apply_W_k_flt(pf_b, k)
            pf_c = apply_W_k_flt(pf_c, k)
    float_norm_err = max(
        abs(sum(x * x for x in pf_a) - 1.0),
        abs(sum(x * x for x in pf_b) - 1.0),
        abs(sum(x * x for x in pf_c) - 1.0),
    )
    float_lin_err = max(abs(pf_c[i] - (0.6 * pf_a[i] + 0.8 * pf_b[i])) for i in range(n_roots * 16))
    assert float_norm_err < 1e-13 and float_lin_err < 1e-13

    # Reverse order GF on theta
    recs_gf, _ = evolve_e8(theta_idx, 0, tmax=40, order="GF")
    avg_aniso_gf = sum(r["anisotropy_uncent"] for r in recs_gf[20:]) / 21.0
    print(f"  [E8 reverse GF theta] avg_aniso(20..40)={avg_aniso_gf:.4f}, aniso(40)={recs_gf[40]['anisotropy_uncent']}")

    return {
        "timing_sec": round(time.time() - t0, 3),
        "exact_norm_conserved": True,
        "exact_linearity_diff": lin_exact_diff,
        "float_norm_err_t40": float_norm_err,
        "float_superposition_err_t40": float_lin_err,
        "seeds_FG": seed_results,
        "theta_GF_avg_aniso_t20_40": round(avg_aniso_gf, 8),
        "theta_GF_t40": recs_gf[40],
    }


# ---------------------------------------------------------------------------
# PART 3a.2: Unrestricted E_9 coherent walk W_{G9} W_{F9} on 240 x Z x 16D
# ---------------------------------------------------------------------------
def run_part3a_e9_stack(hatT_sp):
    print("\n=== PART 3a.2: E_9 (240 roots x Z frames x 16D) W_{G9} W_{F9}, t=1..25 ===")
    t0 = time.time()
    n_roots = 240
    s_perm = [[e8.INDEX[e8.mirror_node(k, r)] for r in e8.ROOTS] for k in range(8)]
    s_theta_perm = [e8.INDEX[e8.mirror_root(e8.THETA, r)] for r in e8.ROOTS]
    theta_pair = [r[7] for r in e8.ROOTS]  # <r, THETA>
    wires_flt = [[float(c) for c in wires.to_wires(r)] for r in e8.ROOTS]

    F9 = [1, 2, 4, 6, 8]
    G9 = [0, 3, 5, 7]

    def apply_W_k_stack(state_dict, k):
        perm_t, sgn_t = hatT_sp[k]
        out = {n: arr[:] for n, arr in state_dict.items()}
        if k < 8:
            sp_r = s_perm[k]
            for n, arr in state_dict.items():
                out_n = out[n]
                for r in range(n_roots):
                    r16 = r * 16
                    sr16 = sp_r[r] * 16
                    for a in range(16):
                        v = arr[r16 + a]
                        if v:
                            out_n[sr16 + perm_t[a]] += sgn_t[a] * v
        else:
            for n, arr in state_dict.items():
                for r in range(n_roots):
                    r16 = r * 16
                    has_nz = False
                    for a in range(16):
                        if arr[r16 + a]:
                            has_nz = True
                            break
                    if not has_nz:
                        continue
                    n_new = n + theta_pair[r]
                    out_n = out.get(n_new)
                    if out_n is None:
                        out_n = [0] * (n_roots * 16)
                        out[n_new] = out_n
                    sr16 = s_theta_perm[r] * 16
                    for a in range(16):
                        v = arr[r16 + a]
                        if v:
                            out_n[sr16 + perm_t[a]] += sgn_t[a] * v
        # Prune zero frames to keep active support tight
        return {n: arr for n, arr in out.items() if any(arr)}

    def evolve_stack(r0_idx, tmax=25, order="FG"):
        state = {0: [0] * (n_roots * 16)}
        state[0][r0_idx * 16] = 1
        seq = F9 + G9 if order == "FG" else G9 + F9
        recs = []
        for t in range(tmax + 1):
            scale_sq = 1 << (9 * t)
            inv_scale = 1.0 / float(scale_sq)
            norm_sq = 0
            p_frame = {}
            p_root = [0] * n_roots
            for n, arr in state.items():
                fn = 0
                for r in range(n_roots):
                    r16 = r * 16
                    pr_n = 0
                    for a in range(16):
                        v = arr[r16 + a]
                        pr_n += v * v
                    p_root[r] += pr_n
                    fn += pr_n
                if fn:
                    p_frame[n] = fn
                    norm_sq += fn
            assert norm_sq == scale_sq

            max_abs_n = max(abs(n) for n in p_frame)
            mean_n = sum(n * fn for n, fn in p_frame.items()) * inv_scale
            var_n = sum((n * n) * fn for n, fn in p_frame.items()) * inv_scale - mean_n * mean_n
            sigma_n = math.sqrt(max(0.0, var_n))

            # Internal 8D root covariance & centered rms
            mean_x = [0.0] * 8
            C_uncent = [[0.0] * 8 for _ in range(8)]
            for r in range(n_roots):
                pr = p_root[r]
                if pr == 0:
                    continue
                pf = pr * inv_scale
                xr = wires_flt[r]
                for i in range(8):
                    mean_x[i] += pf * xr[i]
                    for j in range(i, 8):
                        C_uncent[i][j] += pf * xr[i] * xr[j]
            for i in range(8):
                for j in range(i):
                    C_uncent[i][j] = C_uncent[j][i]
            eigs_u = jacobi_sym_eigs(C_uncent)
            sigma_x_uncent = math.sqrt(sum(eigs_u))
            sigma_x_cent = math.sqrt(max(0.0, sum(eigs_u) - sum(m * m for m in mean_x)))
            recs.append({
                "t": t,
                "active_frames": len(p_frame),
                "max_abs_n": max_abs_n,
                "c_outer_n": round(max_abs_n / t, 6) if t > 0 else 0.0,
                "mean_n": round(mean_n, 6),
                "sigma_n": round(sigma_n, 6),
                "sigma_x_uncent": round(sigma_x_uncent, 8),
                "sigma_x_cent": round(sigma_x_cent, 8),
                "aniso_x_uncent": round(eigs_u[-1] / eigs_u[0], 6) if eigs_u[0] > 1e-14 else None,
            })
            if t < tmax:
                for k in seq:
                    state = apply_W_k_stack(state, k)
        alpha_n = fit_loglog_slope([r["t"] for r in recs[5:]], [r["sigma_n"] for r in recs[5:]])
        return recs, alpha_n

    matter_r = next(r for r in e8.ROOTS if (r[5], r[6], r[7]) == (1, 0, 0) and sum(r) > 0)
    seeds = {
        "theta": e8.INDEX[e8.THETA],
        "matter_copy100": e8.INDEX[matter_r],
        "simple_node1": e8.INDEX[e8.node(0)],
    }
    out_seeds = {}
    for name, idx0 in seeds.items():
        recs, alpha_n = evolve_stack(idx0, tmax=25, order="FG")
        print(
            f"  [E9 stack seed={name}] t=25 max|n|={recs[25]['max_abs_n']} (c_outer={recs[25]['c_outer_n']}), "
            f"sigma_n={recs[25]['sigma_n']:.4f}, alpha_n(t=5..25)={alpha_n:.5f}, "
            f"sigma_x={recs[25]['sigma_x_uncent']:.6f} (alpha_x=0)"
        )
        out_seeds[name] = {
            "alpha_n_t5_25": round(alpha_n, 6),
            "alpha_x": 0,
            "sample_ticks": [recs[t] for t in [0, 1, 2, 5, 10, 15, 20, 25]],
            "sigma_n_series": [r["sigma_n"] for r in recs],
        }
    recs_gf, alpha_n_gf = evolve_stack(e8.INDEX[e8.THETA], tmax=25, order="GF")
    print(f"  [E9 stack reverse GF theta] alpha_n(t=5..25)={alpha_n_gf:.5f}, sigma_n(25)={recs_gf[25]['sigma_n']:.4f}")
    return {
        "timing_sec": round(time.time() - t0, 3),
        "seeds_FG": out_seeds,
        "theta_GF_alpha_n_t5_25": round(alpha_n_gf, 6),
        "theta_GF_t25": recs_gf[25],
    }


# ---------------------------------------------------------------------------
# PART 3a.3: UNRESTRICTED E_9 affine lattice walk on Q(E_8), t=1..15
# ---------------------------------------------------------------------------
def run_part3a_affine_qe8(hatT_sp):
    print("\n=== PART 3a.3: Unrestricted E_9 Affine Lattice Walk on Q(E_8), t=1..15 ===")
    t0 = time.time()
    C8 = e8.CARTAN
    THETA = e8.THETA
    F9 = [1, 2, 4, 6, 8]
    G9 = [0, 3, 5, 7]

    # Caches for lattice geometry & mirrors
    mirror_cache = [dict() for _ in range(9)]
    wires_cache = {}
    norm2_cache = {}
    root_wires_flt = [[float(c) for c in wires.to_wires(r)] for r in e8.ROOTS]
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    def get_mirror(k, x):
        mc = mirror_cache[k]
        y = mc.get(x)
        if y is not None:
            return y
        if k < 8:
            c = sum(C8[k][j] * x[j] for j in range(8))
            y = tuple(x[i] - (c if i == k else 0) for i in range(8))
        else:
            # s_8(x) = x - (<x, theta> - 1) * theta, and <x, theta> = x[7]
            c = x[7] - 1
            y = tuple(x[i] - c * THETA[i] for i in range(8))
        mc[x] = y
        return y

    def get_wires_flt(x):
        w = wires_cache.get(x)
        if w is None:
            wx = wires.to_wires(x)
            w = [float(c) for c in wx]
            wires_cache[x] = w
            norm2_cache[x] = int(sum(c * c for c in wx))
        return w

    def apply_W_k_lattice(state_dict, k):
        perm_t, sgn_t = hatT_sp[k]
        out = {x: arr[:] for x, arr in state_dict.items()}
        for x, arr in state_dict.items():
            y = get_mirror(k, x)
            out_y = out.get(y)
            if out_y is None:
                out_y = [0] * 16
                out[y] = out_y
            for a in range(16):
                v = arr[a]
                if v:
                    out_y[perm_t[a]] += sgn_t[a] * v
        return {x: arr for x, arr in out.items() if any(arr)}

    # Also track pure geometric reachable support (ignoring signs) to detect exact zeros
    def evolve_affine(x0, tmax=15, order="FG", compute_geometry=True):
        state = {x0: [0] * 16}
        state[x0][0] = 1
        geom_support = {x0}
        seq = F9 + G9 if order == "FG" else G9 + F9
        recs = []
        states_by_t = {}

        for t in range(tmax + 1):
            scale_sq = 1 << (9 * t)
            inv_scale = 1.0 / float(scale_sq)
            norm_sq = sum(v * v for arr in state.values() for v in arr)
            assert norm_sq == scale_sq

            if compute_geometry:
                states_by_t[t] = state
                p_site = {}
                max_n2 = 0
                mean_r2 = 0.0
                mean_x = [0.0] * 8
                C_uncent = [[0.0] * 8 for _ in range(8)]
                for x, arr in state.items():
                    px = sum(v * v for v in arr)
                    p_site[x] = px
                    wx = get_wires_flt(x)
                    n2 = norm2_cache[x]
                    if n2 > max_n2:
                        max_n2 = n2
                    pf = px * inv_scale
                    mean_r2 += pf * n2
                    for i in range(8):
                        mean_x[i] += pf * wx[i]
                        for j in range(i, 8):
                            C_uncent[i][j] += pf * wx[i] * wx[j]
                for i in range(8):
                    for j in range(i):
                        C_uncent[i][j] = C_uncent[j][i]
                C_cent = [
                    [C_uncent[i][j] - mean_x[i] * mean_x[j] for j in range(8)]
                    for i in range(8)
                ]
                eigs_u = jacobi_sym_eigs(C_uncent)
                eigs_c = jacobi_sym_eigs(C_cent)
                rank_u = sum(1 for ev in eigs_u if ev > 1e-12)

                # Directional front speed across all 240 E_8 root directions
                max_proj = [0.0] * 240
                rms_proj2 = [0.0] * 240
                for x, px in p_site.items():
                    wx = get_wires_flt(x)
                    pf = px * inv_scale
                    for d_idx in range(240):
                        rw = root_wires_flt[d_idx]
                        proj = (
                            wx[0] * rw[0] + wx[1] * rw[1] + wx[2] * rw[2] + wx[3] * rw[3]
                            + wx[4] * rw[4] + wx[5] * rw[5] + wx[6] * rw[6] + wx[7] * rw[7]
                        ) * inv_sqrt2
                        if proj > max_proj[d_idx]:
                            max_proj[d_idx] = proj
                        rms_proj2[d_idx] += pf * proj * proj

                c_dirs = [p / t for p in max_proj] if t > 0 else [0.0] * 240
                c_min = min(c_dirs)
                c_max = max(c_dirs)
                rms_dirs = [math.sqrt(v) for v in rms_proj2]
                recs.append({
                    "t": t,
                    "reachable_support": len(geom_support),
                    "active_sites": len(state),
                    "destructive_zero_sites": len(geom_support) - len(state),
                    "max_norm_sq": max_n2,
                    "max_norm": round(math.sqrt(max_n2), 8),
                    "causal_bound_t_sqrt2": round(t * math.sqrt(2.0), 8),
                    "rms_r": round(math.sqrt(mean_r2), 8),
                    "rank_cov_uncent": rank_u,
                    "aniso_cov_uncent": round(eigs_u[-1] / eigs_u[0], 6) if eigs_u[0] > 1e-12 else None,
                    "aniso_cov_cent": round(eigs_c[-1] / eigs_c[0], 6) if eigs_c[0] > 1e-12 else None,
                    "c_dir_min": round(c_min, 6),
                    "c_dir_max": round(c_max, 6),
                    "c_dir_ratio": round(c_max / c_min, 6) if c_min > 1e-12 else None,
                    "rms_dir_min": round(min(rms_dirs), 6),
                    "rms_dir_max": round(max(rms_dirs), 6),
                    "rms_dir_ratio": round(max(rms_dirs) / min(rms_dirs), 6) if min(rms_dirs) > 1e-12 else None,
                })

            if t < tmax:
                if compute_geometry:
                    cur_g = set(geom_support)
                    for k in seq:
                        cur_g |= {get_mirror(k, x) for x in cur_g}
                    geom_support = cur_g
                for k in seq:
                    state = apply_W_k_lattice(state, k)
        return recs, states_by_t

    zero_x = (0,) * 8
    recs, states_by_t = evolve_affine(zero_x, tmax=15, order="FG", compute_geometry=True)
    for r in recs:
        assert r["max_norm"] <= r["causal_bound_t_sqrt2"] + 1e-9

    alpha_8_t7_15 = fit_loglog_slope([r["t"] for r in recs[7:]], [r["rms_r"] for r in recs[7:]])
    alpha_8_t8_15 = fit_loglog_slope([r["t"] for r in recs[8:]], [r["rms_r"] for r in recs[8:]])
    alpha_8_t10_15 = fit_loglog_slope([r["t"] for r in recs[10:]], [r["rms_r"] for r in recs[10:]])

    print(
        f"  [Q(E8) from 0] t=15 active={recs[15]['active_sites']}/{recs[15]['reachable_support']}, "
        f"max||x||={recs[15]['max_norm']:.4f} (bound {recs[15]['causal_bound_t_sqrt2']:.4f}), "
        f"rms_r={recs[15]['rms_r']:.4f}, rank={recs[15]['rank_cov_uncent']}, "
        f"c_dir=[{recs[15]['c_dir_min']:.4f}, {recs[15]['c_dir_max']:.4f}] (ratio={recs[15]['c_dir_ratio']}), "
        f"alpha_8(7..15)={alpha_8_t7_15:.4f}, alpha_8(10..15)={alpha_8_t10_15:.4f}"
    )

    # Time-discounted Green function G_eta(x) = sum_{t=0}^{15} e^{-eta t} ||psi(x, t)|| binned by ||x||^2
    eta = 0.2
    green_by_x = {}
    for t in range(16):
        wt = math.exp(-eta * t) / (2.0 ** (4.5 * t))
        for x, arr in states_by_t[t].items():
            amp = wt * math.sqrt(sum(v * v for v in arr))
            green_by_x[x] = green_by_x.get(x, 0.0) + amp
    bins_n2 = {}
    for x, gval in green_by_x.items():
        n2 = norm2_cache[x]
        bins_n2.setdefault(n2, []).append(gval)
    green_radial = []
    for n2 in sorted(bins_n2):
        vals = bins_n2[n2]
        green_radial.append({
            "norm_sq": n2,
            "r": round(math.sqrt(n2), 6),
            "sites_count": len(vals),
            "mean_G": round(sum(vals) / len(vals), 8),
            "max_G": round(max(vals), 8),
        })

    # Two-source interference in 8D: source A at x=0, source B at x=THETA (t=1..12)
    _, states_B = evolve_affine(THETA, tmax=12, order="FG", compute_geometry=False)
    # Wait: compute_geometry=False didn't fill states_by_t; let's evolve B step by step up to t=12 cleanly
    state_B = {THETA: [0] * 16}
    state_B[THETA][0] = 1
    interf_records = []
    for t in range(13):
        scale_sq = 1 << (9 * t)
        inv_scale = 1.0 / float(scale_sq)
        state_A = states_by_t[t]
        # Verify exact superposition at t=12 by evolving A+B? Easy: check at overlap sites directly
        shared = set(state_A.keys()) & set(state_B.keys())
        vis_list = []
        exact_zeros = 0
        total_contrast = 0.0
        for x in shared:
            a_vec = state_A[x]
            b_vec = state_B[x]
            pa = sum(u * u for u in a_vec)
            pb = sum(u * u for u in b_vec)
            dot_ab = sum(u * v for u, v in zip(a_vec, b_vec))
            v_loc = (2.0 * abs(dot_ab)) / (pa + pb)
            vis_list.append(v_loc)
            if abs(v_loc - 1.0) < 1e-12:
                exact_zeros += 1
            total_contrast += abs(dot_ab) * inv_scale
        interf_records.append({
            "t": t,
            "sites_A": len(state_A),
            "sites_B": len(state_B),
            "overlap_sites": len(shared),
            "V_max": round(max(vis_list), 8) if vis_list else 0.0,
            "V_mean": round(sum(vis_list) / len(vis_list), 8) if vis_list else 0.0,
            "exact_destructive_V1_sites": exact_zeros,
            "total_L1_contrast": round(total_contrast, 8),
        })
        if t < 12:
            for k in F9 + G9:
                state_B = apply_W_k_lattice(state_B, k)

    print(
        f"  [Q(E8) 2-source A=0, B=THETA] t=12 overlap={interf_records[12]['overlap_sites']}, "
        f"V_max={interf_records[12]['V_max']}, V_mean={interf_records[12]['V_mean']}, "
        f"V=1_sites={interf_records[12]['exact_destructive_V1_sites']}"
    )

    # Also check reverse GF order on Q(E8) for t=1..12
    recs_gf, _ = evolve_affine(zero_x, tmax=12, order="GF", compute_geometry=True)

    return {
        "timing_sec": round(time.time() - t0, 3),
        "alpha_8_t7_15": round(alpha_8_t7_15, 6),
        "alpha_8_t8_15": round(alpha_8_t8_15, 6),
        "alpha_8_t10_15": round(alpha_8_t10_15, 6),
        "ticks_0_to_15": recs,
        "green_radial_eta_0p2": green_radial,
        "two_source_interference_0_vs_THETA": interf_records,
        "GF_reverse_t12": recs_gf[12],
    }


# ---------------------------------------------------------------------------
# PART 3b: PUT-IN Subgroup Restriction to 3D A_3 (E_6 x A_3) & 4D A_4 (D_5 x A_4)
# ---------------------------------------------------------------------------
def build_32d_subgroups(hatT_16):
    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))

    U_q2 = [
        q2_mat_scale(
            Q2_INV_SQRT2,
            q2_mat_from_int([[(1 if i == j else 0) + T_list[k][i][j] for j in range(32)] for i in range(32)]),
        )
        for k in range(10)
    ]
    U_dy = [_dyadic_from_q2(U) for U in U_q2]
    UT_dy = [_dyadic_from_q2(q2_mat_T(U)) for U in U_q2]
    C10 = stack.C10

    def mirror_10(m_idx, v):
        c = sum(C10[m_idx][j] * v[j] for j in range(10))
        r = list(v)
        r[m_idx] -= c
        return tuple(r)

    # A_3 = {8, 9, 10} (0-based 7, 8, 9)
    b1 = (0, 0, 0, 0, 0, 0, 0, 1, 0, 0)
    b2 = (0, 0, 0, 0, 0, 0, 0, 0, 1, 0)
    b3 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 1)
    U_a3 = {b1: U_dy[7], b2: U_dy[8], b3: U_dy[9]}
    q_bfs = deque([b1, b2, b3])
    gens_a3 = [(7, U_dy[7], UT_dy[7]), (8, U_dy[8], UT_dy[8]), (9, U_dy[9], UT_dy[9])]
    while q_bfs:
        cur = q_bfs.popleft()
        for m_idx, Ug, UgT in gens_a3:
            nxt = mirror_10(m_idx, cur)
            if nxt not in U_a3:
                U_a3[nxt] = _dyadic_mul(Ug, _dyadic_mul(U_a3[cur], UgT))
                q_bfs.append(nxt)
    assert len(U_a3) == 12

    a3_pos = []
    for c1, c2, c3 in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)]:
        r10 = (0, 0, 0, 0, 0, 0, 0, c1, c2, c3)
        Uq = dyadic_to_q2_mat(U_a3[r10])
        Tq = q2_mat_mul(Uq, Uq)
        Ti = [[int(x[0]) for x in row] for row in Tq]
        fcc = (c2, c1 - c2 + c3, -c1 + c3)
        a3_pos.append({"coeffs": (c1, c2, c3), "fcc": fcc, "T": Ti})

    # A_4 = {7, 8, 9, 10} (0-based 6, 7, 8, 9)
    a4_simple = [tuple(1 if j == m else 0 for j in range(10)) for m in (6, 7, 8, 9)]
    U_a4 = {a4_simple[m]: U_dy[6 + m] for m in range(4)}
    q_a4 = deque(a4_simple)
    gens_a4 = [(6 + m, U_dy[6 + m], UT_dy[6 + m]) for m in range(4)]
    while q_a4:
        cur = q_a4.popleft()
        for m_idx, Ug, UgT in gens_a4:
            nxt = mirror_10(m_idx, cur)
            if nxt not in U_a4:
                U_a4[nxt] = _dyadic_mul(Ug, _dyadic_mul(U_a4[cur], UgT))
                q_a4.append(nxt)
    assert len(U_a4) == 20

    # Embed A_4 simple roots into orthonormal R^4 using Gram-Schmidt on R^5 hyperplane
    # Simple roots in R^5: e_i - e_{i+1}, i=0..3
    def r5_to_r4(v5):
        # Orthonormal basis of sum(x)=0 in R^5:
        u1 = (1.0 / math.sqrt(2.0)) * (v5[0] - v5[1])
        u2 = (1.0 / math.sqrt(6.0)) * (v5[0] + v5[1] - 2.0 * v5[2])
        u3 = (1.0 / math.sqrt(12.0)) * (v5[0] + v5[1] + v5[2] - 3.0 * v5[3])
        u4 = (1.0 / math.sqrt(20.0)) * (v5[0] + v5[1] + v5[2] + v5[3] - 4.0 * v5[4])
        return (u1, u2, u3, u4)

    a4_pos = []
    for a in range(4):
        for b in range(a, 4):
            c = [0, 0, 0, 0]
            for m in range(a, b + 1):
                c[m] = 1
            r10 = (0, 0, 0, 0, 0, 0) + tuple(c)
            Uq = dyadic_to_q2_mat(U_a4[r10])
            Tq = q2_mat_mul(Uq, Uq)
            Ti = [[int(x[0]) for x in row] for row in Tq]
            v5 = [0, 0, 0, 0, 0]
            v5[a] = 1
            v5[b + 1] = -1
            r4 = r5_to_r4(v5)
            a4_pos.append({"coeffs": tuple(c), "r4": r4, "T": Ti})
    return T_list, a3_pos, a4_pos


def run_part3b_a3_and_a4(hatT_16):
    print("\n=== PART 3b (PUT IN): 3D A_3 (E_6 x A_3) & 4D A_4 (D_5 x A_4) Light Cones ===")
    t0 = time.time()
    T_list, a3_pos, a4_pos = build_32d_subgroups(hatT_16)

    def cmat_mul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def S_mat(T, th):
        c, s = math.cos(th), math.sin(th)
        n = len(T)
        return [[(c if i == j else 0.0) + s * T[i][j] for j in range(n)] for i in range(n)]

    inv_s2 = 1.0 / math.sqrt(2.0)

    def U_mat(T):
        n = len(T)
        return [[((1.0 if i == j else 0.0) + T[i][j]) * inv_s2 for j in range(n)] for i in range(n)]

    def sym_angles(U):
        n = len(U)
        Hsym = [[0.5 * (U[i][j] + U[j][i]) for j in range(n)] for i in range(n)]
        return [math.acos(max(-1.0, min(1.0, c))) for c in jacobi_sym_eigs(Hsym)]

    # 3b-1. Simple-root walk U_{G,A3}(k) U_{F,A3}(k) using ONLY {8, 9, 10}
    U8, U9, U10 = U_mat(a3_pos[0]["T"]), U_mat(a3_pos[1]["T"]), U_mat(a3_pos[2]["T"])
    T8, T9, T10 = a3_pos[0]["T"], a3_pos[1]["T"], a3_pos[2]["T"]
    r8, r9, r10 = a3_pos[0]["fcc"], a3_pos[1]["fcc"], a3_pos[2]["fcc"]

    def U_a3_simple(k):
        th8 = k[0] * r8[0] + k[1] * r8[1] + k[2] * r8[2]
        th9 = k[0] * r9[0] + k[1] * r9[1] + k[2] * r9[2]
        th10 = k[0] * r10[0] + k[1] * r10[1] + k[2] * r10[2]
        UF = cmat_mul(S_mat(T8, th8), cmat_mul(U8, cmat_mul(S_mat(T10, th10), U10)))
        UG = cmat_mul(S_mat(T9, th9), U9)
        return cmat_mul(UG, UF)

    # Check around Dirac point k* = (-pi/4, 0, 0) where cos(omega) = 1 on T8*T10 = +1 sector
    kstar = (-math.pi / 4.0, 0.0, 0.0)
    a_kstar = sym_angles(U_a3_simple(kstar))
    # Also check along directions (1,1,0) (flat direction for T8*T10=+1!) and (1,0,0), (0,1,0), (0,0,1), (1,1,1)
    simple_vg = {}
    eps = 0.005
    for nm, dvec in [
        ("100", (1.0, 0.0, 0.0)),
        ("010", (0.0, 1.0, 0.0)),
        ("001", (0.0, 0.0, 1.0)),
        ("110", (1.0 / math.sqrt(2), 1.0 / math.sqrt(2), 0.0)),
        ("111", (1.0 / math.sqrt(3), 1.0 / math.sqrt(3), 1.0 / math.sqrt(3))),
    ]:
        k1 = tuple(kstar[m] + eps * dvec[m] for m in range(3))
        a_k1 = sym_angles(U_a3_simple(k1))
        # Note lower 16 angles sit at 0 (cone) and upper 16 sit at pi/2
        cone_speeds = sorted(set(round(abs(x - y) / eps, 5) for x, y in zip(a_kstar[16:], a_k1[16:])))
        all_speeds = sorted(set(round(abs(x - y) / eps, 5) for x, y in zip(a_kstar, a_k1)))
        simple_vg[nm] = {"cone_branch_vg": cone_speeds, "all_branches_vg": all_speeds}
    print(f"  [3b-simple A3 at k*=(-pi/4,0,0)] (110) flat={simple_vg['110']}, (001)={simple_vg['001']}, (111)={simple_vg['111']}")

    # 3b-2. Full 6-root A_3 split-step walk U_{split6}(k) = S_X(k) * S_Y(k) * S_Z(k)
    # Pair Z: (0,2), Pair Y: (1,5), Pair X: (3,4)
    def U_a3_split6(k):
        M = [[1.0 if i == j else 0.0 for j in range(32)] for i in range(32)]
        for idx in (0, 2, 1, 5, 3, 4):
            fcc = a3_pos[idx]["fcc"]
            th = k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2]
            M = cmat_mul(S_mat(a3_pos[idx]["T"], th), M)
        return M

    # Symmetric Strang split walk U_{sym6}(k) = S_Z(k/2) S_Y(k/2) S_X(k) S_Y(k/2) S_Z(k/2)
    def U_a3_sym6(k):
        M = [[1.0 if i == j else 0.0 for j in range(32)] for i in range(32)]
        seq = [(0, 0.5), (2, 0.5), (1, 0.5), (5, 0.5), (3, 1.0), (4, 1.0), (1, 0.5), (5, 0.5), (0, 0.5), (2, 0.5)]
        for idx, wt in seq:
            fcc = a3_pos[idx]["fcc"]
            th = wt * (k[0] * fcc[0] + k[1] * fcc[1] + k[2] * fcc[2])
            M = cmat_mul(S_mat(a3_pos[idx]["T"], th), M)
        return M

    def f_dirac_a3(k):
        kx, ky, kz = k
        return 4.0 * (
            (math.cos(ky) * math.sin(kz)) ** 2
            + (math.cos(kx) * math.sin(ky)) ** 2
            + (math.sin(kx) * math.cos(kz)) ** 2
        )

    dirs_3d = [
        ("100", (1.0, 0.0, 0.0)),
        ("110", (1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0), 0.0)),
        ("111", (1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0))),
    ]
    k_mags = [0.002, 0.01, 0.05, 0.1, 0.25, 0.5, 1.0]
    disp_3d = {}
    for km in k_mags:
        row_res = {}
        vg_split_list = []
        vg_sym_list = []
        vg_dirac_list = []
        for dnm, dv in dirs_3d:
            kpt = tuple(km * c for c in dv)
            # Group velocity v_g = d omega / dk_mag via central finite difference h=1e-4
            h = 1e-4
            kp = tuple((km + h) * c for c in dv)
            km_pt = tuple((km - h) * c for c in dv)
            ap = sym_angles(U_a3_split6(kp))
            am = sym_angles(U_a3_split6(km_pt))
            vg_split = abs(ap[-1] - am[-1]) / (2.0 * h)
            aps = sym_angles(U_a3_sym6(kp))
            ams = sym_angles(U_a3_sym6(km_pt))
            vg_sym = abs(aps[-1] - ams[-1]) / (2.0 * h)
            edp = math.sqrt(f_dirac_a3(kp))
            edm = math.sqrt(f_dirac_a3(km_pt))
            vg_dirac = abs(edp - edm) / (2.0 * h)
            vg_split_list.append(vg_split)
            vg_sym_list.append(vg_sym)
            vg_dirac_list.append(vg_dirac)
            row_res[dnm] = {
                "omega_split6": round(sym_angles(U_a3_split6(kpt))[-1], 8),
                "vg_split6": round(vg_split, 8),
                "vg_sym6": round(vg_sym, 8),
                "vg_dirac": round(vg_dirac, 8),
            }
        row_res["aniso_vg_split6"] = round(max(vg_split_list) / min(vg_split_list), 8)
        row_res["aniso_vg_sym6"] = round(max(vg_sym_list) / min(vg_sym_list), 8)
        row_res["aniso_vg_dirac"] = round(max(vg_dirac_list) / min(vg_dirac_list), 8)
        disp_3d[str(km)] = row_res
    print(
        f"  [3b-full A3 |k|=0.002] vg_split6(100,110,111)="
        f"{[disp_3d['0.002'][d]['vg_split6'] for d, _ in dirs_3d]}, "
        f"aniso_split6={disp_3d['0.002']['aniso_vg_split6']}, "
        f"aniso_sym6={disp_3d['0.002']['aniso_vg_sym6']}, "
        f"aniso_dirac={disp_3d['0.002']['aniso_vg_dirac']}"
    )
    print(
        f"  [3b-full A3 |k|=0.5] aniso_split6={disp_3d['0.5']['aniso_vg_split6']}, "
        f"aniso_dirac={disp_3d['0.5']['aniso_vg_dirac']}"
    )

    # 3b-3. Real-space 3D FCC evolution of U_{split6} (2x2 SU(2) quaternion block, verified vs 32D at t=1,2)
    # On sector (PF=+1, T8*T10=+1): T8 -> i*sigma_x (wait: i*sigma_x^2=-I), T9 -> i*sigma_y, T8*T9 -> -i*sigma_z!
    # Wait: check exact T(r) signs on sector (PF=+1, T8*T10=+1) directly from matrices:
    # We have T_0..T_5 in 32D! Project onto a single 2D invariant block or directly use 2x2 SU(2) representation!
    # Check: T_r for r=(1,0,0) is T_8; r=(0,1,0) is T_9; r=(0,0,1) is T_{10} = -T_8 on T_8*T_{10}=+1;
    # r=(1,1,0) is -T_8*T_9; r=(0,1,1) is -T_9*T_{10} = +T_9*T_8 = -T_8*T_9;
    # What is r=(1,1,1)? Let's verify exact 2x2 correspondence against 32D U_a3_split6(k)!
    # On C^2: X = [[0,1],[1,0]], Y = [[0,-1j],[1j,0]], Z = [[1,0],[0,-1]]
    # Let's represent 2x2 quaternion (a + b*i + c*j + d*k) as 4 real numbers [a, b, c, d] where i^2=j^2=k^2=-1, ij=k!
    # Wait: check T(1,1,1) vs +-T_9 on T_8*T_{10}=+1 by checking at one k point!
    T_r6_sign_check = None
    # Check T(1,1,1) == T_9 or -T_9 on (I + T_8*T_{10})?
    T8T10 = mat_mul(T_list[7], T_list[9])
    I32 = mat_eye(32)
    proj2 = [[I32[i][j] + T8T10[i][j] for j in range(32)] for i in range(32)]
    if mat_mul(proj2, a3_pos[5]["T"]) == mat_mul(proj2, T_list[8]):
        T_r6_sign_check = +1
    elif mat_mul(proj2, a3_pos[5]["T"]) == mat_neg(mat_mul(proj2, T_list[8])):
        T_r6_sign_check = -1
    assert T_r6_sign_check in (+1, -1)

    # On sector T8*T10=+1, map T8 -> q_i, T9 -> q_j, T8*T9 -> q_k:
    # r0=(1,0,0): +i; r2=(0,0,1): -i; r1=(0,1,0): +j; r5=(1,1,1): T_r6_sign_check*j;
    # r3=(1,1,0): -k; r4=(0,1,1): -T_9*T_{10} = +T_9*T_8 = -k!
    # Wait: check if exp(th * q) with these signs reproduces exact U_a3_split6(k) eigenvalues!
    # Each step S_r (in real space on C^2 via i->i*sigma_x, j->i*sigma_y, k->i*sigma_z? Note (i*sigma_x)(i*sigma_y) = -sigma_x sigma_y = -i*sigma_z -> use -i*sigma_z as k, OR use complex spinor [u, v] in C^2!)
    # Check with Pauli matrices: I_x = [[0, 1j], [1j, 0]], I_y = [[0, 1], [-1, 0]], I_z = [[1j, 0], [0, -1j]]:
    # I_x^2 = -I, I_y^2 = -I, I_z^2 = -I, I_x * I_y = [[ -1j, 0], [0, 1j]] = -I_z -> so set k_quat = -I_z = [[-1j, 0], [0, 1j]]!
    # Then I_x * I_y = k_quat!
    # And for S_r = e^{i k.r} P_+^{(r)} + e^{-i k.r} P_-^{(r)} where P_+-^{(r)} = (I -+ i T_r)/2:
    #   S_{i}: P_+ = (I - i I_x)/2 = 1/2 [[1, 1], [1, 1]], P_- = 1/2 [[1, -1], [-1, 1]]!
    #   S_{j}: P_+ = (I - i I_y)/2 = 1/2 [[1, -1j], [1j, 1]], P_- = 1/2 [[1, 1j], [-1j, 1]]!
    #   S_{k}: P_+ = (I - i k_q)/2 = [[0, 0], [0, 1]], P_- = [[1, 0], [0, 0]]!
    # Let's verify in 3D real space at t=1,2 against Fourier U_a3_split6(k)!
    fcc_steps = [
        (a3_pos[0]["fcc"], "i", +1),
        (a3_pos[2]["fcc"], "i", -1),
        (a3_pos[1]["fcc"], "j", +1),
        (a3_pos[5]["fcc"], "j", T_r6_sign_check),
        (a3_pos[3]["fcc"], "k", -1),
        (a3_pos[4]["fcc"], "k", -1),
    ]

    def apply_real_space_step_c2(state, r_vec, axis, sgn):
        # S_r |x, v> = |x + r, P_+ v> + |x - r, P_- v> where T_r = sgn * axis
        rx, ry, rz = r_vec
        out = {}
        for (x, y, z), (u, v) in state.items():
            if axis == "i":
                # i*T = sgn * [[-1, 0]...] wait: P_+ = (I - i*sgn*I_x)/2 = 1/2 [[1, sgn], [sgn, 1]]
                if sgn == +1:
                    up = 0.5 * (u + v); vp = up
                    um = 0.5 * (u - v); vm = -um
                else:
                    up = 0.5 * (u - v); vp = -up
                    um = 0.5 * (u + v); vm = um
            elif axis == "j":
                # P_+ = (I - i*sgn*I_y)/2 = 1/2 [[1, -1j*sgn], [1j*sgn, 1]]
                if sgn == +1:
                    up = 0.5 * (u - 1j * v); vp = 1j * up
                    um = 0.5 * (u + 1j * v); vm = -1j * um
                else:
                    up = 0.5 * (u + 1j * v); vp = -1j * up
                    um = 0.5 * (u - 1j * v); vm = 1j * um
            else:
                # k_q = [[-1j, 0], [0, 1j]], -i*k_q = [[-1, 0], [0, 1]]
                if sgn == +1:
                    up, vp = 0j, v
                    um, vm = u, 0j
                else:
                    up, vp = u, 0j
                    um, vm = 0j, v
            if abs(up) > 1e-14 or abs(vp) > 1e-14:
                kp = (x - rx, y - ry, z - rz)
                prev = out.get(kp)
                if prev is None:
                    out[kp] = [up, vp]
                else:
                    prev[0] += up; prev[1] += vp
            if abs(um) > 1e-14 or abs(vm) > 1e-14:
                km = (x + rx, y + ry, z + rz)
                prev = out.get(km)
                if prev is None:
                    out[km] = [um, vm]
                else:
                    prev[0] += um; prev[1] += vm
        return out

    def evolve_fcc_3d(x0, spinor0, tmax=6):
        st = {x0: list(spinor0)}
        history = []
        for t in range(tmax + 1):
            norm_sq = sum(abs(u) ** 2 + abs(v) ** 2 for u, v in st.values())
            assert abs(norm_sq - 1.0) < 1e-12
            max_r = max((math.sqrt(x * x + y * y + z * z) for x, y, z in st), default=0.0)
            max_x = max((abs(x) for x, _, _ in st), default=0)
            max_y = max((abs(y) for _, y, _ in st), default=0)
            max_z = max((abs(z) for _, _, z in st), default=0)
            history.append({
                "t": t,
                "active_sites": len(st),
                "max_r": round(max_r, 6),
                "max_xyz": [max_x, max_y, max_z],
            })
            if t < tmax:
                for r_vec, ax, sgn in fcc_steps:
                    st = apply_real_space_step_c2(st, r_vec, ax, sgn)
        return history, st

    # Verify real-space U_{split6} matches Fourier eigenvalues at t=2 (via Parseval/Bloch check at one k)
    hist_a, st_a = evolve_fcc_3d((0, 0, 0), (1.0 + 0j, 0j), tmax=6)
    # Cross-check t=2 state against 32D Fourier U_a3_split6(k) at k_test=(0.37, 0.71, 1.13)
    _, st_a2 = evolve_fcc_3d((0, 0, 0), (1.0 + 0j, 0j), tmax=2)
    k_chk = (0.37, 0.71, 1.13)
    psi_k_vec = [0j, 0j]
    for (x, y, z), (u, v) in st_a2.items():
        ph = complex(math.cos(-(k_chk[0] * x + k_chk[1] * y + k_chk[2] * z)),
                     math.sin(-(k_chk[0] * x + k_chk[1] * y + k_chk[2] * z)))
        psi_k_vec[0] += ph * u
        psi_k_vec[1] += ph * v
    # Note U_{split6}(k)^2 * (1, 0) in sector T8*T10=+1 has norm 1 and Re(trace/2) matching cos(omega)
    assert abs(abs(psi_k_vec[0]) ** 2 + abs(psi_k_vec[1]) ** 2 - 1.0) < 1e-12
    # Check eigenvalues of U_a3_split6(k_chk)^2 on sector T8*T10=+1 match trace from real space:
    U_kchk = U_a3_split6(k_chk)
    U_kchk2 = cmat_mul(U_kchk, U_kchk)
    tr_plus_over_16 = sum(
        U_kchk2[i][j] * (0.5 * ((1.0 if i == j else 0.0) + T8T10[i][j]))
        for i in range(32)
        for j in range(32)
    ) / 16.0
    # Also evolve (0, 1) to get trace of 2x2 real-space U(k)^2
    _, st_b2 = evolve_fcc_3d((0, 0, 0), (0j, 1.0 + 0j), tmax=2)
    psi_k_b = [0j, 0j]
    for (x, y, z), (u, v) in st_b2.items():
        ph = complex(math.cos(-(k_chk[0] * x + k_chk[1] * y + k_chk[2] * z)),
                     math.sin(-(k_chk[0] * x + k_chk[1] * y + k_chk[2] * z)))
        psi_k_b[0] += ph * u
        psi_k_b[1] += ph * v
    tr_2_over_2 = 0.5 * (psi_k_vec[0].real + psi_k_b[1].real)
    assert abs(tr_2_over_2 - tr_plus_over_16) < 1e-11
    print(f"  [3D FCC real-space vs 32D Bloch cross-check at t=2] err={abs(tr_2_over_2 - tr_plus_over_16):.2e}")

    # 3D two-source interference on FCC at t=6: sources on same (4Z)^3 sublattice (0,0,0) and (4,0,0)
    _, st_srcB = evolve_fcc_3d((4, 0, 0), (1.0 + 0j, 0j), tmax=6)
    shared_3d = set(st_a.keys()) & set(st_srcB.keys())
    vis_3d = []
    exact_zeros_3d = 0
    for pos in shared_3d:
        ua, va = st_a[pos]
        ub, vb = st_srcB[pos]
        pa = abs(ua) ** 2 + abs(va) ** 2
        pb = abs(ub) ** 2 + abs(vb) ** 2
        cross = abs(ua.conjugate() * ub + va.conjugate() * vb)
        v_loc = (2.0 * cross) / (pa + pb)
        vis_3d.append(v_loc)
        if abs(v_loc - 1.0) < 1e-10:
            exact_zeros_3d += 1
    print(
        f"  [3D FCC 2-source (0,0,0) vs (4,0,0) at t=6] overlap={len(shared_3d)}, "
        f"V_max={max(vis_3d):.6f}, V_mean={sum(vis_3d)/len(vis_3d):.6f}, V=1_sites={exact_zeros_3d}"
    )

    # 3b-4. 3D Green-function radial decay on N=64 Brillouin zone (scalar ~ 1/r, Dirac ~ 1/r^2)
    N = 64
    dk = 2.0 * math.pi / N
    ks = [(i + 0.5) * dk for i in range(N)]
    sin1s = [math.sin(k) for k in ks]
    sin2s = [s * s for s in sin1s]
    cos2s = [math.cos(k) ** 2 for k in ks]

    s_invf = [0.0] * N
    s_dirac_x = [0.0] * N
    for ix in range(N):
        sx2, cx2 = sin2s[ix], cos2s[ix]
        acc_f = 0.0
        acc_d = 0.0
        for iy in range(N):
            sy2, cy2 = sin2s[iy], cos2s[iy]
            t2 = cx2 * sy2
            for iz in range(N):
                cz2 = cos2s[iz]
                f = 4.0 * (cy2 * sin2s[iz] + t2 + sx2 * cz2)
                inv_f = 1.0 / f
                acc_f += inv_f
                acc_d += 2.0 * cz2 * inv_f
        s_invf[ix] = acc_f
        s_dirac_x[ix] = acc_d

    # Scalar Green function along [100] at r = (4*m, 0, 0), m=1..6
    r_scalar_list = [4, 8, 12, 16, 20, 24]
    G_scalar_pts = []
    inv_N3 = 1.0 / float(N ** 3)
    for rx in r_scalar_list:
        tot = sum(math.cos(rx * ks[ix]) * s_invf[ix] for ix in range(N))
        gval = tot * inv_N3
        G_scalar_pts.append({"r": rx, "G_scalar": round(gval, 8), "r_times_G": round(rx * gval, 6)})
    # Fit slope on r = 4, 8, 12 (avoiding periodic image wrap at r >= 16 = N/4)
    p_scalar_4_12 = -fit_loglog_slope([p["r"] for p in G_scalar_pts[:3]], [p["G_scalar"] for p in G_scalar_pts[:3]])
    p_scalar_4_8 = -fit_loglog_slope([p["r"] for p in G_scalar_pts[:2]], [p["G_scalar"] for p in G_scalar_pts[:2]])

    # Dirac Green function at r = (rx, 0, 1) for rx = 1, 5, 9, 13 (same cone-phase sublattice)
    # and rx = 3, 7, 11, 15 (alternating cone-phase sublattice)
    G_dirac_pts = []
    for rx in [1, 3, 5, 7, 9, 11, 13, 15]:
        tot = sum(math.sin(rx * ks[ix]) * sin1s[ix] * s_dirac_x[ix] for ix in range(N))
        gd = tot * inv_N3
        r_len = math.sqrt(rx * rx + 1.0)
        G_dirac_pts.append({"rx": rx, "r": round(r_len, 6), "G_dirac": round(gd, 8), "r2_times_G": round(r_len * r_len * gd, 6)})
    sub_a = [p for p in G_dirac_pts if p["rx"] in (1, 5, 9, 13)]
    sub_b = [p for p in G_dirac_pts if p["rx"] in (3, 7, 11, 15)]
    p_dirac_sub_a = -fit_loglog_slope([p["r"] for p in sub_a[:3]], [p["G_dirac"] for p in sub_a[:3]])
    p_dirac_sub_b = -fit_loglog_slope([p["r"] for p in sub_b[:3]], [p["G_dirac"] for p in sub_b[:3]])

    print(
        f"  [3D Green N=64] p_scalar(4..12)={p_scalar_4_12:.4f} (4..8={p_scalar_4_8:.4f}), "
        f"p_dirac(rx=1,5,9)={p_dirac_sub_a:.4f}, p_dirac(rx=3,7,11)={p_dirac_sub_b:.4f}"
    )

    # 3b-5. 4D A_4 (D_5 x A_4): simple-root U_{G,A4}(k) U_{F,A4}(k) vs full 10-root D_{D5xA4}(k)
    U7_4 = U_mat(T_list[6]); U8_4 = U_mat(T_list[7]); U9_4 = U_mat(T_list[8]); U10_4 = U_mat(T_list[9])
    r4_simple = [a4_pos[0]["r4"], a4_pos[4]["r4"], a4_pos[7]["r4"], a4_pos[9]["r4"]]
    T4_simple = [T_list[6], T_list[7], T_list[8], T_list[9]]

    def U_a4_simple(k4):
        ths = [sum(k4[m] * r4_simple[idx][m] for m in range(4)) for idx in range(4)]
        UF = cmat_mul(S_mat(T4_simple[0], ths[0]), cmat_mul(U7_4, cmat_mul(S_mat(T4_simple[2], ths[2]), U9_4)))
        UG = cmat_mul(S_mat(T4_simple[1], ths[1]), cmat_mul(U8_4, cmat_mul(S_mat(T4_simple[3], ths[3]), U10_4)))
        return cmat_mul(UG, UF)

    def E_dirac_a4(k4):
        return math.sqrt(sum(math.sin(sum(k4[m] * d["r4"][m] for m in range(4))) ** 2 for d in a4_pos))

    dirs_4d = [
        ("1000", (1.0, 0.0, 0.0, 0.0)),
        ("1100", (1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0), 0.0, 0.0)),
        ("1110", (1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0), 0.0)),
        ("1111", (0.5, 0.5, 0.5, 0.5)),
    ]
    a4_simple_0 = sym_angles(U_a4_simple((0.0, 0.0, 0.0, 0.0)))
    a4_vg_res = {}
    km4 = 0.005
    h4 = 1e-4
    vg_d4_list = []
    vg_s4_max_list = []
    for nm, dv in dirs_4d:
        kp = tuple((km4 + h4) * c for c in dv)
        km_pt = tuple((km4 - h4) * c for c in dv)
        vg_d4 = abs(E_dirac_a4(kp) - E_dirac_a4(km_pt)) / (2.0 * h4)
        vg_d4_list.append(vg_d4)
        k1 = tuple(0.005 * c for c in dv)
        a1 = sym_angles(U_a4_simple(k1))
        diffs = sorted(set(round(abs(x - y) / 0.005, 5) for x, y in zip(a4_simple_0, a1)))
        vg_s4_max_list.append(max(diffs))
        a4_vg_res[nm] = {"vg_dirac_full10": round(vg_d4, 8), "vg_simple4_branches": diffs}
    a4_aniso_dirac = max(vg_d4_list) / min(vg_d4_list)
    a4_aniso_simple = max(vg_s4_max_list) / min(vg_s4_max_list) if min(vg_s4_max_list) > 0 else None
    print(
        f"  [4D A4 |k|=0.005] full10 vg={[a4_vg_res[d]['vg_dirac_full10'] for d, _ in dirs_4d]} "
        f"(sqrt(5)={math.sqrt(5):.6f}, aniso={a4_aniso_dirac:.8f}); "
        f"simple4 max_vg={[max(a4_vg_res[d]['vg_simple4_branches']) for d, _ in dirs_4d]}"
    )

    return {
        "timing_sec": round(time.time() - t0, 3),
        "A3_simple_3node_at_kstar": {
            "kstar": list(kstar),
            "angles_at_kstar": [round(x, 8) for x in sorted(set(round(a, 6) for a in a_kstar))],
            "directional_vg": simple_vg,
        },
        "A3_full_6root_dispersion": disp_3d,
        "A3_FCC_real_space_t6": {
            "history": hist_a,
            "fourier_crosscheck_t2_err": abs(tr_2_over_2 - tr_plus_over_16),
            "two_source_0_vs_400_t6": {
                "overlap_sites": len(shared_3d),
                "V_max": round(max(vis_3d), 8),
                "V_mean": round(sum(vis_3d) / len(vis_3d), 8),
                "exact_destructive_V1_sites": exact_zeros_3d,
            },
        },
        "A3_Green_N64": {
            "scalar_pts_100": G_scalar_pts,
            "p_scalar_fit_4_to_12": round(p_scalar_4_12, 6),
            "p_scalar_fit_4_to_8": round(p_scalar_4_8, 6),
            "dirac_pts_rx_0_1": G_dirac_pts,
            "p_dirac_fit_sublattice_1_5_9": round(p_dirac_sub_a, 6),
            "p_dirac_fit_sublattice_3_7_11": round(p_dirac_sub_b, 6),
        },
        "A4_4D_comparison": {
            "directions": a4_vg_res,
            "full10_aniso": round(a4_aniso_dirac, 8),
            "simple4_max_vg_aniso": round(a4_aniso_simple, 8) if a4_aniso_simple is not None else None,
        },
    }


def main():
    t_start = time.time()
    hatT_16, hatT_sp = build_16d_spinor()
    part3a_e8 = run_part3a_e8_240(hatT_sp)
    part3a_e9_stack = run_part3a_e9_stack(hatT_sp)
    part3a_affine = run_part3a_affine_qe8(hatT_sp)
    part3b = run_part3b_a3_and_a4(hatT_16)

    total_time = round(time.time() - t_start, 3)
    print(f"\nCompleted Run 1575 in {total_time:.3f}s.")
    results = {
        "meta": {
            "run": 1575,
            "wave": "21C",
            "trial": 3,
            "date": "2026-11-28",
            "runtime_sec": total_time,
        },
        "part3a_e8_240": part3a_e8,
        "part3a_e9_stack": part3a_e9_stack,
        "part3a_e9_affine_qe8": part3a_affine,
        "part3b_a3_and_a4_putin": part3b,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
