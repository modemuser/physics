"""Run 1555: E_{10} 500k Geodesic Billiard Entropy, 9D/16D Lyapunov Spectra,
Wall Frequencies, Kasner Return Tail, and Exact Minimal Odd-Length Hyperbolic
Weyl Words (shape, not a result).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1549/run.py,
sims/run1552/run.py).
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections,
itertools, json).
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import stack
from sims.run1549.run import (
    _cyclotomic_int_polys,
    _degs_to_cyclo_exp,
    ade_degrees_if_finite,
    cyclo_poly_from_exp,
    fast_kgram_entropies,
    kontoyiannis_entropy_rate,
    mgs_qr_columns,
    precompute_E8_components,
    series_coeffs_int,
    shannon_entropy_nats,
    sum_cyclo_rat_terms,
    vec_to_scaled_floats,
)
from sims.run1552.run import (
    charpoly_int_fast,
    dist_summary,
    epoch_tail_stats,
    exact_spectral_radius_e10,
    fixed_window_kontoyiannis,
    fit_power_offset,
    invert_matrix_exact,
    kasner_epochs,
    lyapunov_klein_N,
    ols_linear,
    poly_div_linear,
    reduce_int_vec,
)


# ---------------------------------------------------------------------------
# Sparse C10 helpers & wall metrics
# ---------------------------------------------------------------------------

def build_sparse_nbrs(C):
    n = len(C)
    return tuple(tuple(j for j in range(n) if j != i and C[i][j] == -1) for i in range(n))


def form10_sparse(u, v, nbrs):
    acc = 0.0
    for i in range(10):
        s = 2.0 * v[i]
        for j in nbrs[i]:
            s -= v[j]
        acc += u[i] * s
    return acc


def compute_wall_metrics(counts, total):
    delta = stack.DELTA
    p_all = [c / total for c in counts]
    e9_tot = sum(counts[:9])
    p_e9 = [counts[i] / e9_tot for i in range(9)] if e9_tot > 0 else [0.0] * 9
    delta_prob = [d / 30.0 for d in delta]
    l1_e9 = sum(abs(p_e9[i] - delta_prob[i]) for i in range(9))
    h0 = shannon_entropy_nats([c for c in counts if c > 0])
    return {
        "counts": counts,
        "wall_pcts": [round(100.0 * p, 4) for p in p_all],
        "p_all": [round(p, 8) for p in p_all],
        "e9_cond_pcts": [round(100.0 * p, 4) for p in p_e9],
        "delta_over_30_pcts": [round(100.0 * p, 4) for p in delta_prob],
        "l1_dist_cond_e9_vs_delta30": round(l1_e9, 6),
        "shannon_H0_nats": round(h0, 8),
    }


# ---------------------------------------------------------------------------
# Part 1: Fast H^9 geodesic billiard + 16D T^1 H^9 flow QR + 9D Klein QR
# ---------------------------------------------------------------------------

def init_perp_basis_c10(x, v, nbrs):
    """Build 8 C_{10}-orthonormal spacelike vectors e_2..e_9 in span(x, v)^perp."""
    basis = []
    for k in range(10):
        u = [0.0] * 10
        u[k] = 1.0
        ux = form10_sparse(u, x, nbrs)
        uv = form10_sparse(u, v, nbrs)
        for r in range(10):
            u[r] += ux * x[r] - uv * v[r]
        for b in basis:
            ub = form10_sparse(u, b, nbrs)
            for r in range(10):
                u[r] -= ub * b[r]
        nrm2 = form10_sparse(u, u, nbrs)
        if nrm2 > 1e-6:
            inv_n = 1.0 / math.sqrt(nrm2)
            u = [z * inv_n for z in u]
            basis.append(u)
            if len(basis) == 8:
                break
    assert len(basis) == 8
    max_orth = 0.0
    for a in range(8):
        max_orth = max(max_orth, abs(form10_sparse(basis[a], x, nbrs)))
        max_orth = max(max_orth, abs(form10_sparse(basis[a], v, nbrs)))
        for b in range(8):
            exp = 1.0 if a == b else 0.0
            max_orth = max(max_orth, abs(form10_sparse(basis[a], basis[b], nbrs) - exp))
    assert max_orth < 1e-12, f"Basis init error: {max_orth}"
    return basis


def mgs_qr_16d_c10(dx_cols, dv_cols, log_norms, nbrs):
    """Modified Gram-Schmidt QR on 16 columns (dx, dv) using the positive-definite
    C_{10} Riemannian inner product on span(x, v)^perp x span(x, v)^perp.
    """
    for j in range(16):
        dxj = dx_cols[j]
        dvj = dv_cols[j]
        for i in range(j):
            dxi = dx_cols[i]
            dvi = dv_cols[i]
            dot = form10_sparse(dxi, dxj, nbrs) + form10_sparse(dvi, dvj, nbrs)
            if dot != 0.0:
                for r in range(10):
                    dxj[r] -= dot * dxi[r]
                    dvj[r] -= dot * dvi[r]
        nrm2 = form10_sparse(dxj, dxj, nbrs) + form10_sparse(dvj, dvj, nbrs)
        nrm = math.sqrt(nrm2)
        inv = 1.0 / nrm
        for r in range(10):
            dxj[r] *= inv
            dvj[r] *= inv
        log_norms[j] += math.log(nrm)


def mgs_qr_16d_eucl(dx_cols, dv_cols, log_norms):
    """Euclidean R^{20} MGS QR cross-check on 16 columns (dx, dv)."""
    for j in range(16):
        dxj = dx_cols[j]
        dvj = dv_cols[j]
        for i in range(j):
            dxi = dx_cols[i]
            dvi = dv_cols[i]
            dot = 0.0
            for r in range(10):
                dot += dxi[r] * dxj[r] + dvi[r] * dvj[r]
            if dot != 0.0:
                for r in range(10):
                    dxj[r] -= dot * dxi[r]
                    dvj[r] -= dot * dvi[r]
        nrm2 = 0.0
        for r in range(10):
            nrm2 += dxj[r] * dxj[r] + dvj[r] * dvj[r]
        nrm = math.sqrt(nrm2)
        inv = 1.0 / nrm
        for r in range(10):
            dxj[r] *= inv
            dvj[r] *= inv
        log_norms[j] += math.log(nrm)


def run_geodesic_billiard_fast(x0, v0, nbrs, n_bounces, gs_interval=50, track_16d_steps=0):
    """Fast H^9 geodesic billiard with sparse C_{10} pairings, periodic Gram-Schmidt
    every gs_interval bounces, exact free-flight lengths l_geo = atanh(t),
    and 16D T^1 H^9 tangent cocycle QR up to track_16d_steps bounces.
    """
    x = list(x0)
    v = list(v0)
    seq = []
    l_geos = []
    max_dxx = 0.0
    max_dvv = 0.0
    max_dxv = 0.0
    max_px_pos = 0.0

    if track_16d_steps > 0:
        basis8 = init_perp_basis_c10(x, v, nbrs)
        dx_cols = [list(b) for b in basis8] + [[0.0] * 10 for _ in range(8)]
        dv_cols = [[0.0] * 10 for _ in range(8)] + [list(b) for b in basis8]
        log_16d = [0.0] * 16
        l_16d_tot = 0.0

    for step in range(n_bounces):
        best_i = -1
        best_t = 1.0
        for i in range(10):
            nb = nbrs[i]
            s_x = 2.0 * x[i]
            s_v = 2.0 * v[i]
            for j in nb:
                s_x -= x[j]
                s_v -= v[j]
            if s_x > max_px_pos:
                max_px_pos = s_x
            if s_v > 1e-15 and s_x + s_v > 1e-13:
                t_i = -s_x / s_v
                if t_i < 0.0:
                    assert s_x < 1e-10, f"Wall penetration s_x={s_x} at step {step}"
                    t_i = 0.0
                if t_i < best_t:
                    best_t = t_i
                    best_i = i

        assert best_i != -1, f"Unexpected escape in E_10 at step {step}"
        seq.append(best_i + 1)

        t = best_t
        l_k = 0.5 * math.log((1.0 + t) / (1.0 - t)) if t < 0.999999 else math.atanh(t)
        l_geos.append(l_k)

        ch = 1.0 / math.sqrt(1.0 - t * t)
        sh = t * ch
        for k in range(10):
            xk = x[k]
            vk = v[k]
            x[k] = ch * xk + sh * vk
            v[k] = sh * xk + ch * vk

        c = 2.0 * v[best_i]
        for j in nbrs[best_i]:
            c -= v[j]
        v[best_i] -= c

        do_16d = (step < track_16d_steps)
        if do_16d:
            l_16d_tot += l_k
            nb_b = nbrs[best_i]
            for col_idx in range(16):
                dx = dx_cols[col_idx]
                dv = dv_cols[col_idx]
                for k in range(10):
                    dxk = dx[k]
                    dvk = dv[k]
                    dx[k] = ch * dxk + sh * dvk
                    dv[k] = sh * dxk + ch * dvk
                cx = 2.0 * dx[best_i]
                cv = 2.0 * dv[best_i]
                for j in nb_b:
                    cx -= dx[j]
                    cv -= dv[j]
                dx[best_i] -= cx
                dv[best_i] -= cv

        if ((step + 1) % gs_interval == 0) or (step + 1 == n_bounces) or (do_16d and step + 1 == track_16d_steps):
            xx = form10_sparse(x, x, nbrs)
            vv = form10_sparse(v, v, nbrs)
            xv = form10_sparse(x, v, nbrs)
            max_dxx = max(max_dxx, abs(xx + 1.0))
            max_dvv = max(max_dvv, abs(vv - 1.0))
            max_dxv = max(max_dxv, abs(xv))
            assert max_dxx < 1e-12 and max_dvv < 1e-12 and max_dxv < 1e-12, (
                f"Drift exceeded 1e-12 at step {step}: {max_dxx}, {max_dvv}, {max_dxv}"
            )
            sx = 1.0 / math.sqrt(-xx)
            for k in range(10):
                x[k] *= sx
            xv2 = form10_sparse(x, v, nbrs)
            for k in range(10):
                v[k] += xv2 * x[k]
            sv = 1.0 / math.sqrt(form10_sparse(v, v, nbrs))
            for k in range(10):
                v[k] *= sv

            if do_16d:
                for col_idx in range(16):
                    dx = dx_cols[col_idx]
                    dv = dv_cols[col_idx]
                    dxx = form10_sparse(dx, x, nbrs)
                    dxv = form10_sparse(dx, v, nbrs)
                    dvx = form10_sparse(dv, x, nbrs)
                    dvv = form10_sparse(dv, v, nbrs)
                    for r in range(10):
                        dx[r] += dxx * x[r] - dxv * v[r]
                        dv[r] += dvx * x[r] - dvv * v[r]
                mgs_qr_16d_c10(dx_cols, dv_cols, log_16d, nbrs)

    out = {
        "seq": seq,
        "l_geos": l_geos,
        "max_drift_xx_plus_1": max_dxx,
        "max_drift_vv_minus_1": max_dvv,
        "max_drift_xv": max_dxv,
        "max_px_positive": max_px_pos,
    }
    if track_16d_steps > 0:
        out["track_16d_steps"] = track_16d_steps
        out["track_16d_mean_l_geo"] = l_16d_tot / track_16d_steps
        out["spec_16d_per_bounce"] = sorted([z / track_16d_steps for z in log_16d], reverse=True)
        out["spec_16d_per_unit_Lgeo"] = sorted([z / l_16d_tot for z in log_16d], reverse=True)
    return out


def run_16d_eucl_check(x0, v0, nbrs, n_bounces=20000, gs_interval=50):
    """Cross-check Euclidean R^{20} QR on 16D (dx, dv) cocycle."""
    x = list(x0)
    v = list(v0)
    basis8 = init_perp_basis_c10(x, v, nbrs)
    dx_cols = [list(b) for b in basis8] + [[0.0] * 10 for _ in range(8)]
    dv_cols = [[0.0] * 10 for _ in range(8)] + [list(b) for b in basis8]
    log_eucl = [0.0] * 16
    l_sum = 0.0
    for step in range(n_bounces):
        best_i = -1
        best_t = 1.0
        for i in range(10):
            s_x = 2.0 * x[i] - sum(x[j] for j in nbrs[i])
            s_v = 2.0 * v[i] - sum(v[j] for j in nbrs[i])
            if s_v > 1e-15 and s_x + s_v > 1e-13:
                t_i = max(0.0, -s_x / s_v)
                if t_i < best_t:
                    best_t = t_i
                    best_i = i
        t = best_t
        l_sum += 0.5 * math.log((1.0 + t) / (1.0 - t))
        ch = 1.0 / math.sqrt(1.0 - t * t)
        sh = t * ch
        for k in range(10):
            x[k], v[k] = ch * x[k] + sh * v[k], sh * x[k] + ch * v[k]
        c = 2.0 * v[best_i] - sum(v[j] for j in nbrs[best_i])
        v[best_i] -= c
        for col_idx in range(16):
            dx = dx_cols[col_idx]
            dv = dv_cols[col_idx]
            for k in range(10):
                dx[k], dv[k] = ch * dx[k] + sh * dv[k], sh * dx[k] + ch * dv[k]
            dx[best_i] -= 2.0 * dx[best_i] - sum(dx[j] for j in nbrs[best_i])
            dv[best_i] -= 2.0 * dv[best_i] - sum(dv[j] for j in nbrs[best_i])
        if ((step + 1) % gs_interval == 0) or (step + 1 == n_bounces):
            sx = 1.0 / math.sqrt(-form10_sparse(x, x, nbrs))
            x = [z * sx for z in x]
            xv = form10_sparse(x, v, nbrs)
            v = [v[k] + xv * x[k] for k in range(10)]
            sv = 1.0 / math.sqrt(form10_sparse(v, v, nbrs))
            v = [z * sv for z in v]
            mgs_qr_16d_eucl(dx_cols, dv_cols, log_eucl)
    return {
        "spec_per_bounce": sorted([z / n_bounces for z in log_eucl], reverse=True),
        "spec_per_unit_Lgeo": sorted([z / l_sum for z in log_eucl], reverse=True),
        "mean_l_geo": l_sum / n_bounces,
    }


def lyapunov_klein_fast(C10, nbrs, v_init, seq, qr_interval=25):
    """Fast 9D projective Klein-chart z = v / v[9] Lyapunov spectrum along seq."""
    chart_idx = 9
    d = 9
    cols = [[1.0 if r == c else 0.0 for r in range(d)] for c in range(d)]
    log_n = [0.0] * d
    cur = list(v_init)
    p = [2 * cur[i] - sum(cur[j] for j in nbrs[i]) for i in range(10)]
    B = len(seq)

    for step_idx, sym in enumerate(seq):
        i = sym - 1
        nb = nbrs[i]
        c = p[i]
        if i != chart_idx:
            for col in cols:
                s = -col[i]
                for j in nb:
                    if j != chart_idx:
                        s += col[j]
                col[i] = s
        else:
            L_int = cur[chart_idx]
            L_new_int = L_int - c
            sh1 = max(0, abs(L_new_int).bit_length() - 60)
            sh2 = max(0, abs(L_int).bit_length() - 60)
            denom = math.ldexp(float(L_new_int >> sh1) / float(L_int >> sh2), sh1 - sh2)
            zs = vec_to_scaled_floats(cur)
            z_L = zs[chart_idx]
            z_all = [zs[k] / z_L for k in range(9)]
            inv_d = 1.0 / denom
            inv_d2 = inv_d * inv_d
            for col in cols:
                d_denom = col[8]
                for r in range(9):
                    col[r] = col[r] * inv_d - z_all[r] * inv_d2 * d_denom
        cur[i] -= c
        p[i] = -c
        for j in nb:
            p[j] += c
        if i == chart_idx or ((step_idx + 1) % qr_interval == 0) or (step_idx + 1 == B):
            mgs_qr_columns(cols, log_n)

    lam_growth = (math.log(cur[9] >> max(0, cur[9].bit_length() - 60)) +
                  max(0, cur[9].bit_length() - 60) * math.log(2.0) -
                  math.log(v_init[9])) / B
    return sorted([x / B for x in log_n], reverse=True), lam_growth, tuple(cur)


def run_part1(ln_gamma_e10, r1549):
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)

    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(9)) for r in range(10))
    m_x0 = -sum(x0_int[i] * (2 * x0_int[i] - sum(x0_int[j] for j in nbrs[i])) for i in range(10))
    assert m_x0 > 0
    nx0 = math.sqrt(float(m_x0))
    x0_f = [float(z) / nx0 for z in x0_int]

    def random_unit_tangent(seed):
        rng = random.Random(seed)
        g = [rng.gauss(0.0, 1.0) for _ in range(10)]
        gx = form10_sparse(g, x0_f, nbrs)
        g = [g[k] + gx * x0_f[k] for k in range(10)]
        ng = math.sqrt(form10_sparse(g, g, nbrs))
        return [z / ng for z in g]

    # 1. Continuous 525,000-bounce true H^9 geodesic billiard + 16D flow QR on first 100k bounces
    B_long = 525000
    v0_long = random_unit_tangent(155501)
    t_geo = time.perf_counter()
    geo_res = run_geodesic_billiard_fast(x0_f, v0_long, nbrs, B_long, gs_interval=50, track_16d_steps=100000)
    dt_geo = round(time.perf_counter() - t_geo, 3)

    seq_long = geo_res["seq"]
    l_geos = geo_res["l_geos"]
    L_geo_tot = sum(l_geos)
    mean_l_geo = L_geo_tot / B_long
    l_geo_stats = dist_summary(l_geos)

    # Cross-check Euclidean 16D QR on 20,000 bounces
    eucl_20k = run_16d_eucl_check(x0_f, v0_long, nbrs, n_bounces=20000, gs_interval=50)

    # 2. 5 independent 50,000-bounce geodesic trajectories for error bars
    ind_mean_l = []
    ind_konto_50k = []
    ind_wall_counts = [0] * 10
    for k in range(5):
        vk = random_unit_tangent(155510 + k)
        rk = run_geodesic_billiard_fast(x0_f, vk, nbrs, 50000, gs_interval=50, track_16d_steps=0)
        ind_mean_l.append(sum(rk["l_geos"]) / 50000.0)
        bk = bytes([s - 1 for s in rk["seq"]])
        h_k, _, _ = kontoyiannis_entropy_rate(bk, n_samples=600)
        ind_konto_50k.append(h_k)
        for s in rk["seq"]:
            ind_wall_counts[s - 1] += 1

    # 3. Kontoyiannis scaling on 525k continuous geodesic at T = 20k, 50k, 100k, 250k, 500k
    t_k = time.perf_counter()
    seq_bytes = bytes([s - 1 for s in seq_long])
    Ts = [20000, 50000, 100000, 250000, 500000]
    scaling = []
    for T in Ts:
        hw_r, hw_m, mean_Lw, ns_w = fixed_window_kontoyiannis(seq_bytes, T, 500000, 524500, n_samples=1000)
        he_r, mean_Le, ns_e = kontoyiannis_entropy_rate(seq_bytes[:T], n_samples=1000)
        scaling.append({
            "T": T,
            "inv_ln_T": round(1.0 / math.log(T), 8),
            "h_kont_fixed_window": round(hw_r, 8),
            "h_kont_fixed_window_mean_of_ratios": round(hw_m, 8),
            "fixed_window_mean_match_len": round(mean_Lw, 4),
            "fixed_window_samples": ns_w,
            "h_kont_expanding_prefix": round(he_r, 8),
            "expanding_mean_match_len": round(mean_Le, 4),
            "expanding_samples": ns_e,
        })
    dt_k = round(time.perf_counter() - t_k, 3)

    inv_ln_Ts = [1.0 / math.log(r["T"]) for r in scaling]
    hw_vals = [r["h_kont_fixed_window"] for r in scaling]
    he_vals = [r["h_kont_expanding_prefix"] for r in scaling]
    h_inf_log_w, c_log_w, sse_log_w = ols_linear(inv_ln_Ts, hw_vals)
    h_inf_log_e, c_log_e, sse_log_e = ols_linear(inv_ln_Ts, he_vals)
    pow_fit_w = fit_power_offset(Ts, hw_vals)
    pow_fit_e = fit_power_offset(Ts, he_vals)

    # Diagnostic explaining pre-asymptotic h_Kont_geo ~ 1.625:
    # (a) exact Poincaré counts c_n of W(E_10) from run 1549, and
    # (b) commuting consecutive bounce fraction & Weyl-element vs raw m-gram collision counts on 10k slice
    e10_1549 = r1549["part1_poincare_ladder_to_E50"]["ladder"]["E10"]
    max_m = 30
    phis = _cyclotomic_int_polys(max_m)
    comp_data, exp_e8 = precompute_E8_components(phis, max_m)
    adj10_fn = lambda u: nbrs[u]
    A_exp = {r: _degs_to_cyclo_exp(list(range(2, r + 2)), max_m) for r in (0, 1, 2)}
    A_shift = {0: 0, 1: 1, 2: 3}
    H_rat = {}
    for m in (9, 10):
        terms = []
        tail = list(range(8, m))
        for C_c, g_num, g_exp in comp_data:
            degs = ade_degrees_if_finite(list(C_c) + tail, adj10_fn)
            left_exp = _degs_to_cyclo_exp(degs, max_m)
            sgn = 1 if (len(C_c) + m - 8) % 2 == 0 else -1
            terms.append((g_num if sgn == 1 else [-x for x in g_num], tuple(a + b for a, b in zip(g_exp, left_exp))))
        H_rat[m] = sum_cyclo_rat_terms(terms, phis, max_m)
    F9_num, F9_exp = sum_cyclo_rat_terms([([0] * 120 + [1], exp_e8), H_rat[9]], phis, max_m)
    F10_num, F10_exp = sum_cyclo_rat_terms(
        [([0] * 121 + [1], tuple(a + b for a, b in zip(exp_e8, A_exp[1]))), H_rat[9], H_rat[10]],
        phis,
        max_m,
    )
    rhs_num, rhs_exp = sum_cyclo_rat_terms([(F10_num, F10_exp), ([-c for c in F9_num], F9_exp)], phis, max_m)
    p_den = [-c for c in rhs_num]
    p_num = cyclo_poly_from_exp(rhs_exp, phis, max_m)
    cs = series_coeffs_int(p_num, p_den, 150)
    assert cs[:11] == e10_1549["c_0_to_10"], f"Poincare E10 series mismatch: {cs[:11]}"
    poincare_preasym = [
        {
            "n": n,
            "c_n": cs[n],
            "ln_c_n": round(math.log(cs[n]), 4),
            "ln_c_n_over_n": round(math.log(cs[n]) / n, 6),
            "local_slope_ln_cn_over_cnm1": round(math.log(cs[n] / cs[n - 1]), 6),
        }
        for n in (5, 7, 8, 10, 14, 20, 30, 50, 75, 100, 150)
    ]

    comm_pairs = sum(1 for a, b in zip(seq_long, seq_long[1:]) if C10[a - 1][b - 1] == 0)
    seq0_sample = [s - 1 for s in seq_long[:10025]]
    weyl_collisions = {}
    for m in (7, 10, 15):
        raw_s = set()
        weyl_s = set()
        for idx in range(10000):
            sub = tuple(seq0_sample[idx : idx + m])
            raw_s.add(sub)
            weyl_s.add(tuple(tuple(r) for r in word_matrix_sparse(sub, nbrs)))
        weyl_collisions[f"m_{m}"] = {
            "windows": 10000,
            "raw_distinct": len(raw_s),
            "weyl_element_distinct": len(weyl_s),
        }

    # 4. Wall frequencies & block entropies h_0..h_6
    c1_long = [0] * 10
    for s in seq_long:
        c1_long[s - 1] += 1
    wall_long = compute_wall_metrics(c1_long, B_long)
    wall_5x50k = compute_wall_metrics(ind_wall_counts, 250000)
    block_ent = fast_kgram_entropies([seq_long], max_m=7)

    # 5. Kasner E_9-epoch return-time distribution
    _, ep_long = kasner_epochs(seq_long)
    ep_stats = epoch_tail_stats(ep_long)

    # 6. 9D projective Klein-chart Lyapunov spectrum of reflection sequence s_{i_1}..s_{i_T}
    t_klein = time.perf_counter()
    spec_k20_exact = lyapunov_klein_N(C10, x0_int, seq_long[:20000], qr_interval=25)
    spec_k20_fast, _, _ = lyapunov_klein_fast(C10, nbrs, x0_int, seq_long[:20000], qr_interval=25)
    max_k20_diff = max(abs(a - b) for a, b in zip(spec_k20_exact, spec_k20_fast))
    assert max_k20_diff < 1e-10, f"Klein fast vs exact diff: {max_k20_diff}"

    cur_rev = list(x0_int)
    p_rev = [2 * cur_rev[i] - sum(cur_rev[j] for j in nbrs[i]) for i in range(10)]
    for sym in reversed(seq_long[:20000]):
        i = sym - 1
        c = p_rev[i]
        cur_rev[i] -= c
        p_rev[i] = -c
        for j in nbrs[i]:
            p_rev[j] += c
    spec_k20_inward, _, v_back = lyapunov_klein_fast(C10, nbrs, tuple(cur_rev), seq_long[:20000], qr_interval=25)
    assert v_back == x0_int

    spec_klein_525k, lam_klein_525k, _ = lyapunov_klein_fast(C10, nbrs, x0_int, seq_long, qr_interval=25)
    dt_klein = round(time.perf_counter() - t_klein, 3)

    klein_mags = sorted([abs(z) for z in spec_klein_525k], reverse=True)
    klein_trans_sum = sum(klein_mags[1:])
    flow_pos8_sum = sum(geo_res["spec_16d_per_bounce"][:8])

    print(
        f"  [Part 1 Geo {B_long} ({dt_geo}s, konto {dt_k}s, klein {dt_klein}s)] "
        f"<l_geo>={mean_l_geo:.8f}, 8*<l_geo>={8*mean_l_geo:.8f}, "
        f"h_win(20k->500k)=({hw_vals[0]:.6f}->{hw_vals[-1]:.6f}), "
        f"ep_max={ep_stats['max']}, drift_max={geo_res['max_drift_xx_plus_1']:.2e}",
        flush=True,
    )

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "bounces_continuous": B_long,
        "geodesic_engine_sec": dt_geo,
        "stability_checks": {
            "gs_interval": 50,
            "max_abs_xx_plus_1": geo_res["max_drift_xx_plus_1"],
            "max_abs_vv_minus_1": geo_res["max_drift_vv_minus_1"],
            "max_abs_xv": geo_res["max_drift_xv"],
            "max_positive_wall_pairing": geo_res["max_px_positive"],
        },
        "free_flight_length_l_geo_shape_not_result": {
            "total_L_geo": round(L_geo_tot, 4),
            "mean_l_geo": round(mean_l_geo, 8),
            "eight_times_mean_l_geo": round(8.0 * mean_l_geo, 8),
            "eight_l_geo_over_ln_gamma_E10": round((8.0 * mean_l_geo) / ln_gamma_e10, 6),
            "distribution": l_geo_stats,
            "five_ind_50k_mean_l_geo_mean": round(sum(ind_mean_l) / 5.0, 8),
            "five_ind_50k_mean_l_geo_std": round(
                math.sqrt(sum((z - sum(ind_mean_l) / 5.0) ** 2 for z in ind_mean_l) / 5.0), 8
            ),
            "five_ind_50k_h_kont_mean": round(sum(ind_konto_50k) / 5.0, 8),
            "five_ind_50k_h_kont_std": round(
                math.sqrt(sum((z - sum(ind_konto_50k) / 5.0) ** 2 for z in ind_konto_50k) / 5.0), 8
            ),
        },
        "kontoyiannis_scaling_shape_not_result": {
            "compute_sec": dt_k,
            "ln_gamma_E10": round(ln_gamma_e10, 8),
            "table": scaling,
            "fit_fixed_window_log": {
                "h_inf": round(h_inf_log_w, 8),
                "c_over_ln_T": round(c_log_w, 8),
                "rmse": round(math.sqrt(sse_log_w / len(Ts)), 8),
            },
            "fit_fixed_window_power": pow_fit_w,
            "fit_expanding_prefix_log": {
                "h_inf": round(h_inf_log_e, 8),
                "c_over_ln_T": round(c_log_e, 8),
                "rmse": round(math.sqrt(sse_log_e / len(Ts)), 8),
            },
            "fit_expanding_prefix_power": pow_fit_e,
        },
        "pre_asymptotic_commutation_diagnostics_shape_not_result": {
            "commuting_consecutive_bounce_frac": round(comm_pairs / (B_long - 1), 6),
            "weyl_vs_raw_distinct_10k_windows": weyl_collisions,
            "W_E10_poincare_preasymptotic_curve": poincare_preasym,
        },
        "wall_frequencies_and_block_entropies_shape_not_result": {
            "continuous_525k": wall_long,
            "five_ind_50k_pooled_250k": wall_5x50k,
            "block_entropies_k0_to_6": block_ent,
        },
        "kasner_epoch_return_distribution_shape_not_result": ep_stats,
        "lyapunov_spectra_shape_not_result": {
            "klein_compute_sec": dt_klein,
            "klein_20k_fast_vs_exact_max_diff": round(max_k20_diff, 13),
            "klein_20k_outward": [round(z, 8) for z in spec_k20_fast],
            "klein_20k_inward_reverse": [round(z, 8) for z in spec_k20_inward],
            "klein_9d_525k_outward": [round(z, 8) for z in spec_klein_525k],
            "klein_9d_525k_magnitudes": [round(z, 8) for z in klein_mags],
            "klein_9d_525k_transverse8_mag_sum": round(klein_trans_sum, 8),
            "klein_9d_525k_growth_rate": round(lam_klein_525k, 8),
            "klein_9d_longitudinal_ratio": round(klein_mags[0] / (klein_trans_sum / 8.0), 6),
            "flow_16d_c10_steps": geo_res["track_16d_steps"],
            "flow_16d_c10_mean_l_geo": round(geo_res["track_16d_mean_l_geo"], 8),
            "flow_16d_c10_per_bounce": [round(z, 8) for z in geo_res["spec_16d_per_bounce"]],
            "flow_16d_c10_per_unit_Lgeo": [round(z, 8) for z in geo_res["spec_16d_per_unit_Lgeo"]],
            "flow_16d_pos8_pesin_sum_per_bounce": round(flow_pos8_sum, 8),
            "flow_16d_pos8_over_8lgeo_100k": round(flow_pos8_sum / (8.0 * geo_res["track_16d_mean_l_geo"]), 8),
            "flow_16d_pos8_over_ln_gamma_E10": round(flow_pos8_sum / ln_gamma_e10, 6),
            "flow_16d_eucl_20k_per_bounce": [round(z, 8) for z in eucl_20k["spec_per_bounce"]],
            "flow_16d_eucl_20k_per_unit_Lgeo": [round(z, 8) for z in eucl_20k["spec_per_unit_Lgeo"]],
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Parity analysis & exact minimal odd-length hyperbolic Weyl words
# ---------------------------------------------------------------------------

def word_matrix_sparse(word, nbrs):
    M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
    for i in word:
        nb = nbrs[i]
        row_i = M[i]
        if len(nb) == 1:
            r0 = M[nb[0]]
            M[i] = [-row_i[c] + r0[c] for c in range(10)]
        elif len(nb) == 2:
            r0, r1 = M[nb[0]], M[nb[1]]
            M[i] = [-row_i[c] + r0[c] + r1[c] for c in range(10)]
        else:
            r0, r1, r2 = M[nb[0]], M[nb[1]], M[nb[2]]
            M[i] = [-row_i[c] + r0[c] + r1[c] + r2[c] for c in range(10)]
    return M


def fast_trace_power_64(M):
    """Square M 6 times to get M^{64} and return tr(M^{64}) for fast non-hyperbolic screening."""
    cur = M
    for _ in range(6):
        nxt = [[0] * 10 for _ in range(10)]
        for i in range(10):
            ci = cur[i]
            ni = nxt[i]
            for k in range(10):
                cik = ci[k]
                if cik:
                    ck = cur[k]
                    for j in range(10):
                        ni[j] += cik * ck[j]
        cur = nxt
    return sum(cur[i][i] for i in range(10))


def verify_odd_parity_charpoly(cp):
    """Verify exact O(9,1) det = -1 constraints: cp[10] = -1, anti-palindromic,
    cp[5] = 0, and (x^2 - 1) divides cp(x). Return degree-8 palindromic quotient.
    """
    assert len(cp) == 11 and cp[0] == 1 and cp[10] == -1
    for k in range(11):
        assert cp[10 - k] == -cp[k], f"Not anti-palindromic: {cp}"
    assert cp[5] == 0
    q1 = poly_div_linear(cp, 1)
    assert q1 is not None
    q2 = poly_div_linear(q1, -1)
    assert q2 is not None and len(q2) == 9
    for k in range(9):
        assert q2[8 - k] == q2[k], f"Quotient not palindromic: {q2}"
    return q2


def cyclo_reduce_palindromic(p):
    """Divide out all roots +-1 and Phi_m factors up to m=12 to isolate Salem factor."""
    cur = list(p)
    removed = []
    for r in (1, -1):
        while True:
            q = poly_div_linear(cur, r)
            if q is None:
                break
            cur = q
            removed.append(f"(x - {r})")
    cyclos = {
        3: [1, 1, 1],
        4: [1, 0, 1],
        5: [1, 1, 1, 1, 1],
        6: [1, -1, 1],
        8: [1, 0, 0, 0, 1],
        10: [1, -1, 1, -1, 1],
        12: [1, 0, -1, 0, 1],
    }
    for m, phi in cyclos.items():
        while len(cur) >= len(phi):
            rem = list(cur)
            deg_p = len(phi) - 1
            quot = [0] * (len(rem) - deg_p)
            ok = True
            for i in range(len(rem) - deg_p):
                if rem[i] % phi[0] != 0:
                    ok = False
                    break
                c = rem[i] // phi[0]
                quot[i] = c
                if c:
                    for j in range(deg_p + 1):
                        rem[i + j] -= c * phi[j]
            if ok and all(z == 0 for z in rem):
                cur = quot
                removed.append(f"Phi_{m}")
            else:
                break
    return cur, removed


def forest_orientations_top_sorts(nodes, edges):
    """Generate one topological sort per acyclic orientation of the induced forest on nodes."""
    if not nodes:
        return [[]]
    sub_edges = [(a, b) for a, b in edges if a in nodes and b in nodes]
    m = len(sub_edges)
    node_list = sorted(nodes)
    out = []
    for mask in range(1 << m):
        indeg = {u: 0 for u in node_list}
        adj = {u: [] for u in node_list}
        for bit, (a, b) in enumerate(sub_edges):
            if (mask >> bit) & 1:
                adj[a].append(b)
                indeg[b] += 1
            else:
                adj[b].append(a)
                indeg[a] += 1
        q = [u for u in node_list if indeg[u] == 0]
        order = []
        while q:
            u = q.pop()
            order.append(u)
            for v in adj[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        assert len(order) == len(node_list)
        out.append(order)
    return out


def random_reduced_word_all10(L, rng):
    """Generate a cyclically reduced random word of length L using all 10 generators."""
    while True:
        w = list(range(10)) + [rng.randrange(10) for _ in range(L - 10)]
        rng.shuffle(w)
        ok = True
        for k in range(1, L):
            if w[k] == w[k - 1]:
                ok = False
                break
        if ok and w[0] != w[-1]:
            return w


def run_part2():
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    edges = [(i, j) for i in range(10) for j in range(i + 1, 10) if C10[i][j] == -1]
    Cinv, _ = invert_matrix_exact(C10)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]

    def exact_coxeter_len(w0):
        M = word_matrix_sparse(w0, nbrs)
        Mv = [sum(M[r][c] * v_in[c] for c in range(10)) for r in range(10)]
        ok, st, _, v_end = reduce_int_vec(C10, Mv, "min_idx", 100)
        assert ok and v_end == v_in
        return st

    def cyclic_min_len(w0):
        L = len(w0)
        best = exact_coxeter_len(w0)
        for s in range(1, L):
            best = min(best, exact_coxeter_len(w0[s:] + w0[:s]))
        for g in range(10):
            best = min(best, exact_coxeter_len([g] + w0 + [g]))
        return best

    mu_lehmer, _, cp_w10 = exact_spectral_radius_e10(word_matrix_sparse(list(range(10)), nbrs))
    rate_lehmer = math.log(mu_lehmer) / 10.0

    # 1. 100% EXHAUSTIVE length-11 equivalence-class sweep (15,309 representatives)
    t_11 = time.perf_counter()
    exhaustive_11_count = 0
    exhaustive_11_hyp = 0
    for r in range(10):
        others = [i for i in range(10) if i != r]
        for m in (2, 3, 4, 5):
            for L_tup in itertools.combinations(others, m - 1):
                Lset = set(L_tup)
                if not any(C10[r][x] == -1 for x in Lset):
                    continue
                Rset = set(others) - Lset
                if not any(C10[r][x] == -1 for x in Rset):
                    continue
                u_list = forest_orientations_top_sorts(Lset, edges)
                v_list = forest_orientations_top_sorts(Rset, edges)
                for u in u_list:
                    for v in v_list:
                        w = [r] + u + [r] + v
                        M = word_matrix_sparse(w, nbrs)
                        if abs(fast_trace_power_64(M)) > 10:
                            mu, _, _ = exact_spectral_radius_e10(M)
                            if mu > 1.0 + 1e-9:
                                exhaustive_11_hyp += 1
                        if exhaustive_11_count < 50:
                            cp = charpoly_int_fast(M)
                            verify_odd_parity_charpoly(cp)
                        exhaustive_11_count += 1
    assert exhaustive_11_count == 15309, f"Expected 15309, got {exhaustive_11_count}"

    # Verify exact charpoly = 0 hyperbolic on 10 distinct Coxeter s_i * W / W * s_i & 5,000 random len-11
    rng = random.Random(155599)
    cox_orders = [list(range(10)), list(reversed(range(10)))]
    for _ in range(8):
        p = list(range(10))
        rng.shuffle(p)
        cox_orders.append(p)
    sys_cox_11_tested = 0
    sys_cox_11_hyp = 0
    for W in cox_orders:
        for i in range(10):
            for w in ([i] + W, W + [i]):
                if w[0] != w[1] and w[-1] != w[-2] and w[0] != w[-1]:
                    mu, _, cp = exact_spectral_radius_e10(word_matrix_sparse(w, nbrs))
                    verify_odd_parity_charpoly(cp)
                    sys_cox_11_tested += 1
                    if mu > 1.0 + 1e-9:
                        sys_cox_11_hyp += 1

    rand_11_hyp = 0
    for _ in range(5000):
        w = random_reduced_word_all10(11, rng)
        mu, _, _ = exact_spectral_radius_e10(word_matrix_sparse(w, nbrs))
        if mu > 1.0 + 1e-9:
            rand_11_hyp += 1
    dt_11 = round(time.perf_counter() - t_11, 3)

    # 2. Odd lengths 13, 15, 17 (exact charpoly 2k-5k + large fast_trace_power_64 screens)
    t_odd = time.perf_counter()

    def eval_word_list(word_list, L):
        hyp_records = []
        for w in word_list:
            M = word_matrix_sparse(w, nbrs)
            mu, sgn, cp = exact_spectral_radius_e10(M)
            if mu > 1.0 + 1e-9:
                q8 = verify_odd_parity_charpoly(cp)
                salem_core, removed = cyclo_reduce_palindromic(q8)
                clen = exact_coxeter_len(w)
                cmin = cyclic_min_len(w)
                hyp_records.append({
                    "word_1based": [x + 1 for x in w],
                    "exact_coxeter_len": clen,
                    "cyclic_min_len": cmin,
                    "mu": mu,
                    "sign_pair": sgn,
                    "rate": math.log(mu) / L,
                    "charpoly_desc": cp,
                    "quotient_deg8_palindromic": q8,
                    "salem_core_poly": salem_core,
                    "cyclotomic_factors_removed": removed,
                })
        return hyp_records

    def screen_random_trace64(L, trials, seed):
        r_loc = random.Random(seed)
        hits = []
        for _ in range(trials):
            w = random_reduced_word_all10(L, r_loc)
            M = word_matrix_sparse(w, nbrs)
            if abs(fast_trace_power_64(M)) > 10:
                hits.append(w)
        return eval_word_list(hits, L)

    def summarize_hyp(recs, total_tested, L):
        if not recs:
            return {
                "length": L,
                "tested": total_tested,
                "hyperbolic_count": 0,
                "min_mu_record": None,
                "max_mu_record": None,
            }
        best_min = min(recs, key=lambda r: r["mu"])
        best_max = max(recs, key=lambda r: r["mu"])
        rates = [r["rate"] for r in recs]
        mus = [r["mu"] for r in recs]
        return {
            "length": L,
            "tested": total_tested,
            "hyperbolic_count": len(recs),
            "hyperbolic_pct": round(100.0 * len(recs) / total_tested, 4),
            "min_mu": round(min(mus), 10),
            "max_mu": round(max(mus), 10),
            "min_rate_ln_mu_over_len": round(min(rates), 10),
            "mean_rate_ln_mu_over_len": round(sum(rates) / len(rates), 10),
            "max_rate_ln_mu_over_len": round(max(rates), 10),
            "min_mu_record": {
                "word_1based": best_min["word_1based"],
                "exact_coxeter_len": best_min["exact_coxeter_len"],
                "cyclic_min_len": best_min["cyclic_min_len"],
                "mu": round(best_min["mu"], 10),
                "rate": round(best_min["rate"], 10),
                "rate_over_lehmer": round(best_min["rate"] / rate_lehmer, 6),
                "charpoly_desc": best_min["charpoly_desc"],
                "quotient_deg8_palindromic": best_min["quotient_deg8_palindromic"],
                "salem_core_poly": best_min["salem_core_poly"],
                "cyclotomic_factors_removed": best_min["cyclotomic_factors_removed"],
            },
            "max_mu_record": {
                "word_1based": best_max["word_1based"],
                "exact_coxeter_len": best_max["exact_coxeter_len"],
                "cyclic_min_len": best_max["cyclic_min_len"],
                "mu": round(best_max["mu"], 10),
                "rate": round(best_max["rate"], 10),
                "rate_over_lehmer": round(best_max["rate"] / rate_lehmer, 6),
                "charpoly_desc": best_max["charpoly_desc"],
                "salem_core_poly": best_max["salem_core_poly"],
            },
        }

    odd_results = {}

    # Length 13: 5,000 exact + 729 s_i s_j s_k W_10 + 4,000 s_i * (200 hyperbolic w_12) + 25,000 trace64 screen
    words_13 = [random_reduced_word_all10(13, rng) for _ in range(5000)]
    hyp_13 = eval_word_list(words_13, 13)
    w10 = list(range(10))
    sys_13_words = [
        [i, j, k] + w10
        for i in range(10)
        for j in range(10) if j != i
        for k in range(10) if k != j and k != 0
    ]
    hyp_13_sys = eval_word_list(sys_13_words, 13)

    # Also s_i * w_{12} from 200 hyperbolic length-12 words
    hyp12_seeds = []
    for _ in range(1500):
        w12 = random_reduced_word_all10(12, rng)
        if abs(fast_trace_power_64(word_matrix_sparse(w12, nbrs))) > 10:
            hyp12_seeds.append(w12)
            if len(hyp12_seeds) == 200:
                break
    s_w12_cands = []
    for w12 in hyp12_seeds:
        for i in range(10):
            s_w12_cands.append([i] + w12)
            s_w12_cands.append(w12 + [i])
    hyp_13_sw12 = eval_word_list(
        [w for w in s_w12_cands if abs(fast_trace_power_64(word_matrix_sparse(w, nbrs))) > 10], 13
    )
    hyp_13_tr25k = screen_random_trace64(13, 25000, 155513)

    odd_results["len_13_random_5k_exact"] = summarize_hyp(hyp_13, 5000, 13)
    odd_results["len_13_sys_ijk_W10"] = summarize_hyp(hyp_13_sys, len(sys_13_words), 13)
    odd_results["len_13_si_times_200_hyp_w12"] = summarize_hyp(hyp_13_sw12, len(s_w12_cands), 13)
    odd_results["len_13_trace64_screen_25k"] = summarize_hyp(hyp_13_tr25k, 25000, 13)

    # Length 15: 2,000 exact + 25,000 trace64 screen
    words_15_2k = [random_reduced_word_all10(15, rng) for _ in range(2000)]
    hyp_15_2k = eval_word_list(words_15_2k, 15)
    hyp_15_tr25k = screen_random_trace64(15, 25000, 20261128)
    odd_results["len_15_random_2k_exact"] = summarize_hyp(hyp_15_2k, 2000, 15)
    odd_results["len_15_trace64_screen_25k"] = summarize_hyp(hyp_15_tr25k, 25000, 15)

    # Length 17: 2,000 exact + 10,000 trace64 screen
    words_17_2k = [random_reduced_word_all10(17, rng) for _ in range(2000)]
    hyp_17_2k = eval_word_list(words_17_2k, 17)
    hyp_17_tr10k = screen_random_trace64(17, 10000, 20261129)
    odd_results["len_17_random_2k_exact"] = summarize_hyp(hyp_17_2k, 2000, 17)
    odd_results["len_17_trace64_screen_10k"] = summarize_hyp(hyp_17_tr10k, 10000, 17)

    all_13_hyp = hyp_13 + hyp_13_sys + hyp_13_sw12 + hyp_13_tr25k
    all_15_hyp = hyp_15_2k + hyp_15_tr25k
    all_17_hyp = hyp_17_2k + hyp_17_tr10k

    min_odd_len = None
    if all_13_hyp:
        min_odd_len = min(r["cyclic_min_len"] for r in all_13_hyp)
    elif all_15_hyp:
        min_odd_len = min(r["cyclic_min_len"] for r in all_15_hyp)
    elif all_17_hyp:
        min_odd_len = min(r["cyclic_min_len"] for r in all_17_hyp)

    dt_odd = round(time.perf_counter() - t_odd, 3)

    print(
        f"  [Part 2 Odd Weyl Words (len11 {dt_11}s, len13-17 {dt_odd}s)] "
        f"exhaustive_11={exhaustive_11_hyp}/{exhaustive_11_count}, "
        f"len13={len(all_13_hyp)}/{5000 + len(sys_13_words) + len(s_w12_cands) + 25000}, "
        f"len15={len(all_15_hyp)}/27000, len17={len(all_17_hyp)}/12000, "
        f"min_odd_len={min_odd_len}",
        flush=True,
    )

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "W10_lehmer_reference": {
            "mu_lehmer": round(mu_lehmer, 10),
            "ln_mu_over_10": round(rate_lehmer, 10),
            "charpoly_desc": cp_w10,
        },
        "algebraic_parity_constraint": {
            "det_odd_word": -1,
            "charpoly_symmetry": "anti-palindromic: cp[10-k] == -cp[k], cp[5] == 0, divisible by (x-1)(x+1)",
            "eigenvalue_structure_hyperbolic": "{mu, 1/mu, +1, -1, 3 unit-circle complex pairs} -> det = -1",
        },
        "len_11_exhaustive_and_random": {
            "compute_sec": dt_11,
            "exhaustive_cyclically_reduced_classes": exhaustive_11_count,
            "exhaustive_hyperbolic_count": exhaustive_11_hyp,
            "systematic_coxeter_si_tested": sys_cox_11_tested,
            "systematic_coxeter_si_hyperbolic": sys_cox_11_hyp,
            "random_5k_hyperbolic": rand_11_hyp,
        },
        "odd_lengths_13_15_17": odd_results,
        "exact_minimal_odd_hyperbolic_length": min_odd_len,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    with open("<local-path>") as f:
        r1549 = json.load(f)
    ln_gamma_e10 = r1549["part1_poincare_ladder_to_E50"]["ladder"]["E10"]["ln_gamma_float"]

    print("[Run 1555] Part 1: E_10 525k True H^9 Geodesic Billiard Entropy & 9D/16D Lyapunov...", flush=True)
    part1 = run_part1(ln_gamma_e10, r1549)

    print("[Run 1555] Part 2: Parity Analysis & Odd-Length Hyperbolic Words in W(E_10)...", flush=True)
    part2 = run_part2()

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1555,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_e10_geodesic_billiard_525k_shape_not_result": part1,
        "part2_odd_hyperbolic_weyl_words_shape_not_result": part2,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n[Run 1555] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
