"""Run 1564 (Wave 18D):
Part 1: 1,050,000-bounce H^9 geodesic billiard + Global ShortLex Kontoyiannis convergence
        (T = 50k..1M) + 3-seed 225k trajectory variance check (shape, not a result).
Part 2: Full iterated cyclic-shift + ShortLex + generator-conjugation + braid audit of all
        distinct Salem/Perron cores from runs 1555, 1560, and 1564 across |w| = 10..19.
Part 3: Zero-blind-spot exact R(y) spectral check on |w| = 13 (all 3 multiplicity partitions),
        |w| = 15, |w| = 17, and |w| = 19 hunt for the second odd Salem polynomial, plus
        O^+(10, 2) and SO(32) finite orders via run 1558's homomorphism.

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1512/run.py, sims/run1549/run.py,
sims/run1552/run.py, sims/run1555/run.py, sims/run1556/run.py, sims/run1558/run.py,
sims/run1560/run.py).
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections, itertools, json).
"""
import json
import math
import os
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack
from sims.run1512.run import build_basis_B_and_U1_to_8, mat_add, mat_eye, mat_mul, sp_to_mat
from sims.run1549.run import find_smallest_positive_root_exact_80bit, kontoyiannis_entropy_rate
from sims.run1552.run import (
    fixed_window_kontoyiannis,
    invert_matrix_exact,
    ols_linear,
    poly_div_linear,
)
from sims.run1555.run import (
    build_sparse_nbrs,
    compute_wall_metrics,
    cyclo_reduce_palindromic,
    form10_sparse,
    random_reduced_word_all10,
    run_geodesic_billiard_fast,
    verify_odd_parity_charpoly,
)
from sims.run1556.run import kron_int
from sims.run1558.run import (
    charpoly_q2_from_scaled_int,
    f2_charpoly,
    f2_dot,
    f2_mat_eye,
    f2_mat_mul,
    f2_mat_order,
    int_mat_pow,
    mat_to_signed_perm,
    q2_poly_str_summary,
    sp32_canon,
    sp32_is_I,
    sp32_is_negI,
    sp32_mul,
    conj_Sk_on_sp32,
)
from sims.run1560.run import (
    apply_word_on_chamber,
    charpoly_o91_fast,
    exact_coxeter_len_fast,
    exact_spectral_radius_from_cp,
    random_word_partition,
    shortlex_reduce_word,
    word_matrix_fast,
)


# ---------------------------------------------------------------------------
# Fast exact O(9, 1) zero-blind-spot R(y) hyperbolic test (catches ALL mu > 1)
# ---------------------------------------------------------------------------

def _poly_eval(p, x):
    val = 0
    for c in p:
        val = val * x + c
    return val


def _poly_div_linear_desc(p, r):
    """Exact synthetic division of descending poly p by (y - r); returns quotient or None."""
    n = len(p)
    if n <= 1:
        return None
    q = [0] * (n - 1)
    acc = p[0]
    q[0] = acc
    for i in range(1, n - 1):
        acc = p[i] + acc * r
        q[i] = acc
    rem = p[-1] + acc * r
    if rem == 0:
        return q
    return None


def charpoly_odd_chebyshev_R(cp):
    """Given odd det=-1 degree-10 charpoly cp, return (Q_deg8, R_deg4) where
    cp(x) = (x^2 - 1) Q(x) and Q(x) = x^4 R(x + x^{-1}).
    """
    a1 = cp[1]
    a2 = cp[2] + 1
    a3 = cp[3] + a1
    a4 = cp[4] + a2
    Q = [1, a1, a2, a3, a4, a3, a2, a1, 1]
    R = [1, a1, a2 - 4, a3 - 3 * a1, a4 - 2 * a2 + 2]
    return Q, R


def charpoly_even_chebyshev_R(cp):
    """Given even det=+1 degree-10 palindromic charpoly cp, return R_deg5 where
    cp(x) = x^5 R(x + x^{-1}).
    """
    a1, a2, a3, a4, a5 = cp[1], cp[2], cp[3], cp[4], cp[5]
    R = [1, a1, a2 - 5, a3 - 4 * a1, a4 - 3 * a2 + 5, a5 - 2 * a3 + 2 * a1]
    return R


def is_hyperbolic_R(R):
    """Exact zero-blind-spot check for whether R(y) (for M in O(9, 1)) has a root
    outside [-2, 2], i.e., mu > 1.0 (catching ALL mu > 1 with zero floating-point error).
    """
    r2 = list(R)
    while len(r2) > 1:
        q = _poly_div_linear_desc(r2, 2)
        if q is None:
            break
        r2 = q
    if len(r2) > 1 and _poly_eval(r2, 2) < 0:
        return True

    rm2 = list(R)
    while len(rm2) > 1:
        q = _poly_div_linear_desc(rm2, -2)
        if q is None:
            break
        rm2 = q
    if len(rm2) > 1:
        d = len(rm2) - 1
        val = _poly_eval(rm2, -2)
        if (val if d % 2 == 0 else -val) < 0:
            return True
    return False


def is_hyperbolic_o91_exact(M, is_odd):
    """Return (is_hyp, cp) using 1-matmul charpoly + exact Chebyshev R(y) test."""
    cp = charpoly_o91_fast(M, is_odd)
    if is_odd:
        _, R = charpoly_odd_chebyshev_R(cp)
    else:
        R = charpoly_even_chebyshev_R(cp)
    return is_hyperbolic_R(R), cp


# ---------------------------------------------------------------------------
# Iterated cyclic-shift + ShortLex + generator-conjugation + braid minimizer
# ---------------------------------------------------------------------------

def iterated_cyclic_min(w0, nbrs, C10, v_in, max_states=400, braid_trials=0, rng=None):
    """True iterated conjugacy-class length minimization in W(E_{10}).
    Explores equal-length ShortLex words under all cyclic shifts and all 10 single-generator
    conjugations s_g w s_g via BFS up to max_states; whenever a shorter word is found,
    restarts immediately from the shorter ShortLex word.
    Optionally performs random braid/commutation + 2/3-generator conjugation stress trials.
    Returns dict with min_len, min_word (0-based), start_shortlex_len, states_explored,
    and shortening_trace.
    """
    cur = shortlex_reduce_word(w0, nbrs, v_in)
    start_sl_len = len(cur)
    trace = [len(w0), start_sl_len]
    total_states = 0

    while len(cur) > 0:
        L = len(cur)
        start_t = tuple(cur)
        visited = {start_t}
        q = deque([cur])
        improved = False

        while q and len(visited) < max_states:
            u = q.popleft()
            total_states += 1
            # 1. All cyclic shifts + ShortLex
            for s in range(1, L):
                cand = shortlex_reduce_word(u[s:] + u[:s], nbrs, v_in)
                lc = len(cand)
                if lc < L:
                    cur = cand
                    trace.append(lc)
                    improved = True
                    break
                tc = tuple(cand)
                if tc not in visited and len(visited) < max_states:
                    visited.add(tc)
                    q.append(cand)
            if improved:
                break

            # 2. All 10 single-generator conjugations s_g u s_g + ShortLex
            for g in range(10):
                cand = shortlex_reduce_word([g] + u + [g], nbrs, v_in)
                lc = len(cand)
                if lc < L:
                    cur = cand
                    trace.append(lc)
                    improved = True
                    break
                tc = tuple(cand)
                if tc not in visited and len(visited) < max_states:
                    visited.add(tc)
                    q.append(cand)
            if improved:
                break

        if not improved:
            # Optional random braid/commutation + multi-generator conjugation stress test
            if braid_trials > 0 and rng is not None:
                pool = [list(s) for s in visited]
                for _ in range(braid_trials):
                    base = list(pool[rng.randrange(len(pool))])
                    lb = len(base)
                    # Random walk of 3 local braid/commutation moves
                    for _ in range(3):
                        if lb >= 2:
                            pos = rng.randrange(lb - 1)
                            a, b = base[pos], base[pos + 1]
                            if C10[a][b] == 0:
                                base[pos], base[pos + 1] = b, a
                            elif pos + 2 < lb and base[pos + 2] == a and C10[a][b] == -1:
                                base[pos], base[pos + 1], base[pos + 2] = b, a, b
                    # Random cyclic shift
                    sh = rng.randrange(lb)
                    base = base[sh:] + base[:sh]
                    # Random 2- or 3-generator conjugation
                    kconj = rng.choice((0, 1, 2, 3))
                    if kconj > 0:
                        conj = [rng.randrange(10) for _ in range(kconj)]
                        base = conj + base + list(reversed(conj))
                    cand = shortlex_reduce_word(base, nbrs, v_in)
                    if len(cand) < L:
                        cur = cand
                        trace.append(len(cand))
                        improved = True
                        break
                    tc = tuple(cand)
                    if tc not in visited and len(pool) < max_states * 2:
                        visited.add(tc)
                        pool.append(cand)
                if improved:
                    continue
            break

    return {
        "min_len": len(cur),
        "min_word_0based": cur,
        "start_shortlex_len": start_sl_len,
        "states_explored": total_states,
        "shortening_trace": trace,
    }


# ---------------------------------------------------------------------------
# Part 1: 1,050,000-bounce Geodesic + Global ShortLex + 3-Seed Variance
# ---------------------------------------------------------------------------

def bytes_vocab_and_h6(seq0):
    """Fast bytes-based V_1..V_7, V_10, and h_6 (nats) on 0-based sequence."""
    n = len(seq0)
    sb = bytes(seq0)
    V = {}
    H = {}
    for m in (1, 2, 3, 4, 5, 6, 7):
        cnt = Counter(sb[i : i + m] for i in range(n - m + 1))
        V[f"V_{m}"] = len(cnt)
        tot = n - m + 1
        inv_tot = 1.0 / tot
        h_val = 0.0
        for c in cnt.values():
            p = c * inv_tot
            h_val -= p * math.log(p)
        H[f"H_{m}"] = round(h_val, 8)
    v10 = len({sb[i : i + 10] for i in range(n - 9)})
    V["V_10"] = v10
    h_cond = {
        "h_0": H["H_1"],
        "h_5": round(H["H_6"] - H["H_5"], 8),
        "h_6": round(H["H_7"] - H["H_6"], 8),
    }
    return {"V_distinct": V, "H_block_nats": H, "h_cond_nats": h_cond}


def run_geodesic_for_seed(seed, B_total, x0_f, nbrs, C10, v_in, Ts, eval_start, eval_end, n_samples=600):
    rng = random.Random(seed)
    g = [rng.gauss(0.0, 1.0) for _ in range(10)]
    gx = form10_sparse(g, x0_f, nbrs)
    g = [g[k] + gx * x0_f[k] for k in range(10)]
    ng = math.sqrt(form10_sparse(g, g, nbrs))
    v0_f = [z / ng for z in g]

    t_geo = time.perf_counter()
    geo_res = run_geodesic_billiard_fast(x0_f, v0_f, nbrs, B_total, gs_interval=50, track_16d_steps=0)
    dt_geo = round(time.perf_counter() - t_geo, 3)

    seq_raw0 = [s - 1 for s in geo_res["seq"]]
    l_geos = geo_res["l_geos"]
    mean_l_geo = sum(l_geos) / B_total
    pesin_8l = 8.0 * mean_l_geo

    t_gl = time.perf_counter()
    seq_global = shortlex_reduce_word(seq_raw0, nbrs, v_in)
    dt_gl = round(time.perf_counter() - t_gl, 3)
    letters_shortened = B_total - len(seq_global)
    assert letters_shortened == 0, f"Seed {seed}: shortened {letters_shortened} letters!"

    out_streams = {}
    for sname, s0 in (("raw_geodesic", seq_raw0), ("global_shortlex", seq_global)):
        t_an = time.perf_counter()
        counts = [0] * 10
        for s in s0:
            counts[s] += 1
        wall_stats = compute_wall_metrics(counts, len(s0))
        vocab_stats = bytes_vocab_and_h6(s0)
        sb = bytes(s0)
        comm_frac = sum(1 for a, b in zip(s0, s0[1:]) if C10[a][b] == 0) / (len(s0) - 1)

        scaling = []
        for T in Ts:
            hw_r, hw_m, mean_Lw, ns_w = fixed_window_kontoyiannis(sb, T, eval_start, eval_end, n_samples=n_samples)
            he_r, mean_Le, ns_e = kontoyiannis_entropy_rate(sb[:T], n_samples=n_samples)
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
        inv_ln_Ts = [1.0 / math.log(r["T"]) for r in scaling]
        hw_vals = [r["h_kont_fixed_window"] for r in scaling]
        he_vals = [r["h_kont_expanding_prefix"] for r in scaling]
        h_inf_w, c_w, sse_w = ols_linear(inv_ln_Ts, hw_vals)
        h_inf_e, c_e, sse_e = ols_linear(inv_ln_Ts, he_vals)

        out_streams[sname] = {
            "analysis_sec": round(time.perf_counter() - t_an, 3),
            "commuting_consecutive_frac": round(comm_frac, 6),
            "wall_frequencies": wall_stats,
            "vocab_and_block_entropies": vocab_stats,
            "kontoyiannis_scaling": {
                "table": scaling,
                "fit_fixed_window_log": {
                    "h_inf": round(h_inf_w, 8),
                    "c_over_ln_T": round(c_w, 8),
                    "rmse": round(math.sqrt(sse_w / len(Ts)), 8),
                },
                "fit_expanding_prefix_log": {
                    "h_inf": round(h_inf_e, 8),
                    "c_over_ln_T": round(c_e, 8),
                    "rmse": round(math.sqrt(sse_e / len(Ts)), 8),
                },
            },
        }

    return {
        "seed": seed,
        "bounces": B_total,
        "geodesic_sec": dt_geo,
        "global_shortlex_sec": dt_gl,
        "letters_shortened": letters_shortened,
        "mean_l_geo": round(mean_l_geo, 8),
        "eight_times_mean_l_geo": round(pesin_8l, 8),
        "stability_checks": {
            "max_abs_xx_plus_1": geo_res["max_drift_xx_plus_1"],
            "max_abs_vv_minus_1": geo_res["max_drift_vv_minus_1"],
            "max_abs_xv": geo_res["max_drift_xv"],
        },
        "streams": out_streams,
    }


def run_part1(ln_gamma_e10):
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]
    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(9)) for r in range(10))
    m_x0 = -sum(x0_int[i] * (2 * x0_int[i] - sum(x0_int[j] for j in nbrs[i])) for i in range(10))
    nx0 = math.sqrt(float(m_x0))
    x0_f = [float(z) / nx0 for z in x0_int]

    # 1a. Long 1,050,000-bounce run (seed 155501)
    B_long = 1050000
    Ts_long = [50000, 100000, 200000, 400000, 600000, 1000000]
    res_long = run_geodesic_for_seed(
        155501, B_long, x0_f, nbrs, C10, v_in, Ts_long, 1000000, 1049500, n_samples=600
    )
    gl_long = res_long["streams"]["global_shortlex"]
    gl_tab = gl_long["kontoyiannis_scaling"]["table"]
    print(
        f"  [Part 1a Long {B_long} ({res_long['geodesic_sec']}s geo, {res_long['global_shortlex_sec']}s SL)] "
        f"<l_geo>={res_long['mean_l_geo']:.8f}, 8*<l_geo>={res_long['eight_times_mean_l_geo']:.8f}",
        flush=True,
    )
    print(
        f"    Global SL: V7={gl_long['vocab_and_block_entropies']['V_distinct']['V_7']}, "
        f"V10={gl_long['vocab_and_block_entropies']['V_distinct']['V_10']}, "
        f"E9_L1={gl_long['wall_frequencies']['l1_dist_cond_e9_vs_delta30']}, "
        f"h_win(50k->1M)=({gl_tab[0]['h_kont_fixed_window']:.5f}->{gl_tab[-1]['h_kont_fixed_window']:.5f}), "
        f"mean_L=({gl_tab[0]['fixed_window_mean_match_len']:.2f}->{gl_tab[-1]['fixed_window_mean_match_len']:.2f}), "
        f"h_inf_win={gl_long['kontoyiannis_scaling']['fit_fixed_window_log']['h_inf']:.5f}, "
        f"h_inf_exp={gl_long['kontoyiannis_scaling']['fit_expanding_prefix_log']['h_inf']:.5f}",
        flush=True,
    )

    # 1b. Multi-seed 225,000-bounce trajectory variance check (3 independent seeds)
    seeds_multi = [156401, 156402, 156403]
    Ts_multi = [50000, 100000, 200000]
    multi_runs = []
    for sd in seeds_multi:
        rm = run_geodesic_for_seed(
            sd, 225000, x0_f, nbrs, C10, v_in, Ts_multi, 200000, 224500, n_samples=600
        )
        multi_runs.append(rm)
        gm = rm["streams"]["global_shortlex"]
        print(
            f"    [Seed {sd}] 8*<l_geo>={rm['eight_times_mean_l_geo']:.6f}, "
            f"GL h_win(200k)={gm['kontoyiannis_scaling']['table'][-1]['h_kont_fixed_window']:.5f}, "
            f"V7={gm['vocab_and_block_entropies']['V_distinct']['V_7']}, "
            f"E9_L1={gm['wall_frequencies']['l1_dist_cond_e9_vs_delta30']}",
            flush=True,
        )

    l_8s = [r["eight_times_mean_l_geo"] for r in multi_runs]
    h200_gl = [r["streams"]["global_shortlex"]["kontoyiannis_scaling"]["table"][-1]["h_kont_fixed_window"] for r in multi_runs]
    h200_raw = [r["streams"]["raw_geodesic"]["kontoyiannis_scaling"]["table"][-1]["h_kont_fixed_window"] for r in multi_runs]

    def mean_std(xs):
        m = sum(xs) / len(xs)
        v = sum((x - m) ** 2 for x in xs) / len(xs)
        return round(m, 8), round(math.sqrt(v), 8)

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "ln_gamma_E10": round(ln_gamma_e10, 8),
        "long_1050k_run": res_long,
        "multi_seed_225k": {
            "runs": multi_runs,
            "summary": {
                "eight_times_mean_l_geo_mean_std": mean_std(l_8s),
                "raw_h_win_200k_mean_std": mean_std(h200_raw),
                "global_shortlex_h_win_200k_mean_std": mean_std(h200_gl),
            },
        },
    }


# ---------------------------------------------------------------------------
# Part 2 & Part 3: Iterated Conjugacy Audit, |w| = 13 Exact, & |w| = 19 Hunt
# ---------------------------------------------------------------------------

def build_so32_homomorphism_ctx():
    """Build exact 32D H_{10} / O^+(10, 2) / SO(32) generators from Run 1558."""
    ctx = build_basis_B_and_U1_to_8()
    rho_B_q_root = ctx["rho_B_q_root"]
    hatT_16 = [sp_to_mat(rho_B_q_root[e8.node(i)]) for i in range(8)]
    hatT_16.append(sp_to_mat(rho_B_q_root[e8.neg(e8.THETA)]))

    I2 = [[1, 0], [0, 1]]
    sigma_z = [[1, 0], [0, -1]]
    J2 = [[0, -1], [1, 0]]
    I16 = mat_eye(16)
    I32 = mat_eye(32)

    T_list = [kron_int(hatT_16[k], I2) for k in range(8)]
    T_list.append(kron_int(hatT_16[8], sigma_z))
    T_list.append(kron_int(I16, J2))
    S_list = [mat_add(I32, Tk) for Tk in T_list]

    C10 = stack.C10
    omega_rows = [
        sum((1 << j) for j in range(10) if i != j and C10[i][j] == -1)
        for i in range(10)
    ]
    M_k_rows = []
    for k in range(10):
        ek = 1 << k
        rows_k = []
        for i in range(10):
            r_mask = 0
            for j in range(10):
                # M_k(e_j) = e_j ^ (omega(e_k, e_j) * e_k)
                img_j = (1 << j) ^ (ek if ((omega_rows[k] >> j) & 1) else 0)
                if (img_j >> i) & 1:
                    r_mask |= (1 << j)
            rows_k.append(r_mask)
        M_k_rows.append(tuple(rows_k))

    # Build H10 set for exact verification
    T_sp = [mat_to_signed_perm(Tk) for Tk in T_list]
    I32_sp = mat_to_signed_perm(I32)
    H10_set = {I32_sp}
    q = deque([I32_sp])
    while q:
        cur = q.popleft()
        for Tk in T_sp:
            nxt = sp32_mul(cur, Tk)
            if nxt not in H10_set:
                H10_set.add(nxt)
                q.append(nxt)
    assert len(H10_set) == 2048

    return {
        "I32": I32,
        "S_list": S_list,
        "M_k_rows": M_k_rows,
        "H10_set": H10_set,
    }


def word_so32_order(w0, so_ctx):
    """Compute exact O^+(10, 2) order, F_2 charpoly, H_{10} lift order, and SO(32) order."""
    L = len(w0)
    M_k_rows = so_ctx["M_k_rows"]
    S_list = so_ctx["S_list"]
    I32 = so_ctx["I32"]
    H10_set = so_ctx["H10_set"]

    Mw = f2_mat_eye()
    for k0 in w0:
        Mw = f2_mat_mul(M_k_rows[k0], Mw)
    d_f2 = f2_mat_order(Mw, max_ord=2000)
    assert d_f2 is not None
    cp_f2 = f2_charpoly(Mw)

    Sw = I32
    for k0 in w0:
        Sw = mat_mul(S_list[k0], Sw)

    assert (L * d_f2) % 2 == 0
    Sw_d = int_mat_pow(Sw, d_f2)
    scale_d = 1 << ((L * d_f2) // 2)
    Ud_int = [[0] * 32 for _ in range(32)]
    for i in range(32):
        for j in range(32):
            val = Sw_d[i][j]
            if val != 0:
                assert abs(val) == scale_d
                Ud_int[i][j] = 1 if val > 0 else -1
    Ud_sp = mat_to_signed_perm(Ud_int)
    assert Ud_sp in H10_set
    if sp32_is_I(Ud_sp):
        ord_Ud = 1
    elif sp32_is_negI(Ud_sp):
        ord_Ud = 2
    else:
        Ud_sp2 = sp32_mul(Ud_sp, Ud_sp)
        ord_Ud = 2 if sp32_is_I(Ud_sp2) else 4
        assert ord_Ud == 2 or sp32_is_negI(Ud_sp2)
    ord_U32 = d_f2 * ord_Ud
    assert int_mat_pow(Ud_int, ord_Ud) == I32

    return {
        "ord_Oplus10_2": d_f2,
        "ord_Ud_in_H10": ord_Ud,
        "ord_SO32": ord_U32,
        "f2_charpoly": cp_f2,
    }


def random_uniform_full_support_cyclically_reduced(L, rng):
    """True uniform sampling over cyclically reduced words of length L containing all 10 gens."""
    while True:
        w = [rng.randrange(10)]
        for _ in range(L - 1):
            g = rng.randrange(9)
            if g >= w[-1]:
                g += 1
            w.append(g)
        if w[0] != w[-1] and len(set(w)) == 10:
            return w


def run_part2_and_part3(rate_lehmer):
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, _ = invert_matrix_exact(C10)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]
    rng = random.Random(156400)

    # 0. Cross-check exact R(y) hyperbolic test vs exact_spectral_radius_from_cp on 500 words
    for is_odd, L_chk in ((True, 15), (False, 14)):
        for _ in range(250):
            wc = random_reduced_word_all10(L_chk, rng)
            Mc = word_matrix_fast(wc, nbrs)
            hyp_r, cp = is_hyperbolic_o91_exact(Mc, is_odd)
            mu_ex, _ = exact_spectral_radius_from_cp(cp)
            assert hyp_r == (mu_ex > 1.0 + 1e-9), f"Mismatch R(y) vs mu={mu_ex} on {wc}"
    print("  [Sanity] Exact Chebyshev R(y) check matches exact_spectral_radius on 500 odd+even words.", flush=True)

    # -----------------------------------------------------------------------
    # Part 2: Iterated minimal-length audit of ALL Salem cores from 1555 & 1560
    # -----------------------------------------------------------------------
    t_audit = time.perf_counter()
    prior_witnesses = [
        ("1560_len10_lehmer", 10, [7, 10, 6, 5, 4, 8, 2, 1, 3, 9]),
        ("1560_len12_1.216392", 12, [7, 9, 3, 4, 5, 3, 10, 8, 4, 6, 2, 1]),
        ("1560_len14_1.216392_ReadQ", 14, [10, 8, 2, 4, 6, 5, 9, 2, 3, 4, 7, 1, 3, 1]),
        ("1560_len14_1.261231", 14, [6, 4, 7, 5, 8, 6, 3, 4, 2, 7, 10, 5, 9, 1]),
        ("1560_len16_1.261231_ReadQ", 16, [9, 10, 4, 7, 6, 8, 3, 7, 5, 6, 2, 4, 3, 1, 3, 5]),
        ("1560_len16_1.280638_even", 16, [2, 7, 9, 5, 3, 1, 6, 5, 4, 2, 5, 3, 1, 8, 10, 4]),
        ("1560_len16_1.293486", 16, [10, 5, 1, 4, 6, 8, 7, 2, 6, 5, 8, 6, 7, 4, 9, 3]),
        ("1555_len15_1.280638_a", 15, [1, 3, 6, 4, 5, 9, 1, 6, 10, 3, 4, 2, 7, 8, 5]),
        ("1555_len15_1.280638_b", 15, [10, 1, 6, 4, 3, 9, 4, 8, 7, 5, 6, 4, 2, 5, 7]),
        ("1560_len15_1.280638_a", 15, [1, 4, 7, 8, 5, 10, 3, 2, 4, 3, 6, 5, 7, 6, 9]),
        ("1560_len15_1.280638_b", 15, [4, 3, 5, 1, 9, 4, 10, 6, 7, 8, 2, 3, 5, 6, 7]),
        ("1555_len17_1.280638_a", 17, [9, 3, 8, 2, 5, 6, 7, 8, 4, 5, 6, 3, 4, 7, 10, 1, 8]),
        ("1560_len17_1.280638_cmin17_1step", 17, [10, 3, 5, 6, 4, 5, 3, 8, 7, 1, 6, 3, 9, 8, 4, 2, 7]),
    ]

    prior_audit = []
    for tag, L, w1 in prior_witnesses:
        w0 = [x - 1 for x in w1]
        is_odd = (L % 2 == 1)
        M = word_matrix_fast(w0, nbrs)
        cp = charpoly_o91_fast(M, is_odd)
        mu, sgn = exact_spectral_radius_from_cp(cp)
        q_pal = verify_odd_parity_charpoly(cp) if is_odd else list(cp)
        core, removed = cyclo_reduce_palindromic(q_pal)
        res_min = iterated_cyclic_min(
            w0, nbrs, C10, v_in, max_states=1200, braid_trials=2000, rng=rng
        )
        # Verify minimal word preserves exact charpoly
        M_min = word_matrix_fast(res_min["min_word_0based"], nbrs)
        assert charpoly_o91_fast(M_min, len(res_min["min_word_0based"]) % 2 == 1) == cp
        prior_audit.append({
            "tag": tag,
            "orig_len": L,
            "mu": round(mu, 10),
            "core_poly": core,
            "removed_cyclotomic": removed,
            "iterated_min_len": res_min["min_len"],
            "shortening_trace": res_min["shortening_trace"],
            "states_explored": res_min["states_explored"],
            "min_word_1based": [x + 1 for x in res_min["min_word_0based"]],
        })
        print(
            f"    [Audit {tag:32s}] orig={L:2d} -> iter_min={res_min['min_len']:2d} "
            f"(trace={res_min['shortening_trace']}), mu={mu:.6f}",
            flush=True,
        )

    # -----------------------------------------------------------------------
    # Part 3a: |w| = 13 exact partition check (70,000 words) + collapse check
    # -----------------------------------------------------------------------
    t_13 = time.perf_counter()
    p4_words = []
    for _ in range(20000):
        k = rng.randrange(10)
        cnts = [1] * 10
        cnts[k] = 4
        p4_words.append(random_word_partition(cnts, rng))

    p32_words = []
    for _ in range(25000):
        k1, k2 = rng.sample(range(10), 2)
        cnts = [1] * 10
        cnts[k1] = 3
        cnts[k2] = 2
        p32_words.append(random_word_partition(cnts, rng))

    p222_words = []
    for _ in range(25000):
        ks = rng.sample(range(10), 3)
        cnts = [1] * 10
        for k in ks:
            cnts[k] = 2
        p222_words.append(random_word_partition(cnts, rng))

    len13_results = {}
    for pname, words in (
        ("partition_4_1x9", p4_words),
        ("partition_3_2_1x8", p32_words),
        ("partition_2_2_2_1x7", p222_words),
    ):
        hits = []
        distinct_cps = Counter()
        for w in words:
            M = word_matrix_fast(w, nbrs)
            hyp, cp = is_hyperbolic_o91_exact(M, True)
            distinct_cps[tuple(cp)] += 1
            if hyp:
                hits.append(w)
        # Iterated minimal length distribution on first 600 words of each partition
        cmin_hist = Counter()
        sl_hist = Counter()
        for w in words[:600]:
            sl_hist[exact_coxeter_len_fast(w, nbrs, v_in)] += 1
            cmin_hist[iterated_cyclic_min(w, nbrs, C10, v_in, max_states=150)["min_len"]] += 1
        len13_results[pname] = {
            "tested": len(words),
            "hyperbolic_hits": len(hits),
            "distinct_charpolys_seen": len(distinct_cps),
            "sample_600_shortlex_len_hist": dict(sorted(sl_hist.items())),
            "sample_600_iterated_min_len_hist": dict(sorted(cmin_hist.items())),
        }
        print(
            f"  [|w|=13 {pname:20s}] hits={len(hits)}/{len(words)}, "
            f"distinct_cp={len(distinct_cps)}, cmin_600={dict(sorted(cmin_hist.items()))}",
            flush=True,
        )
    dt_13 = round(time.perf_counter() - t_13, 3)

    # -----------------------------------------------------------------------
    # Part 3b: Reference even sampling |w| = 12, 14, 16, 18 (5,000 each) + iterated audit
    # -----------------------------------------------------------------------
    even_audit = {}
    hyp18_words = []
    for L_ev in (12, 14, 16, 18):
        t_ev = time.perf_counter()
        words_ev = [random_reduced_word_all10(L_ev, rng) for _ in range(5000)]
        cores_ev = {}
        hit_cnt = 0
        for w in words_ev:
            M = word_matrix_fast(w, nbrs)
            hyp, cp = is_hyperbolic_o91_exact(M, False)
            if not hyp:
                continue
            hit_cnt += 1
            if L_ev == 18:
                hyp18_words.append(w)
            core, removed = cyclo_reduce_palindromic(cp)
            ct = tuple(core)
            if ct not in cores_ev:
                mu, sgn = exact_spectral_radius_from_cp(cp)
                cores_ev[ct] = {
                    "core_poly": list(ct),
                    "degree": len(ct) - 1,
                    "mu": round(mu, 10),
                    "sign_pair": sgn,
                    "hit_count": 0,
                    "witnesses": [],
                }
            cores_ev[ct]["hit_count"] += 1
            if len(cores_ev[ct]["witnesses"]) < 5:
                cores_ev[ct]["witnesses"].append((w, removed))
        # Run iterated_cyclic_min on up to 5 witnesses per core
        core_summaries = []
        for ct, info in sorted(cores_ev.items(), key=lambda kv: kv[1]["mu"]):
            min_lens = []
            best_ex = None
            for w_ex, rem_ex in info["witnesses"]:
                rm = iterated_cyclic_min(w_ex, nbrs, C10, v_in, max_states=400, braid_trials=500, rng=rng)
                min_lens.append(rm["min_len"])
                if best_ex is None or rm["min_len"] < best_ex["iterated_min_len"]:
                    best_ex = {
                        "orig_word_1based": [x + 1 for x in w_ex],
                        "iterated_min_len": rm["min_len"],
                        "min_word_1based": [x + 1 for x in rm["min_word_0based"]],
                        "cyclotomic_removed": rem_ex,
                    }
            core_summaries.append({
                "core_poly": info["core_poly"],
                "degree": info["degree"],
                "mu": info["mu"],
                "sign_pair": info["sign_pair"],
                "hit_count": info["hit_count"],
                "witness_iterated_min_lens": sorted(min_lens),
                "min_len_observed": min(min_lens),
                "best_witness": best_ex,
            })
        even_audit[f"len_{L_ev}"] = {
            "elapsed_sec": round(time.perf_counter() - t_ev, 3),
            "tested": len(words_ev),
            "hyperbolic_hits": hit_cnt,
            "distinct_cores": len(core_summaries),
            "cores": core_summaries,
        }
        print(
            f"  [Even |w|={L_ev} ({even_audit[f'len_{L_ev}']['elapsed_sec']}s)] "
            f"hits={hit_cnt}/5000, distinct_cores={len(core_summaries)}, "
            f"true_min_L_cores={sum(1 for c in core_summaries if c['min_len_observed'] == L_ev)}",
            flush=True,
        )

    # -----------------------------------------------------------------------
    # Part 3c: Tight exact odd hunts at |w| = 15 (30k), |w| = 17 (30k), |w| = 19 (55k)
    # -----------------------------------------------------------------------
    so_ctx = build_so32_homomorphism_ctx()

    def run_odd_hunt(L_odd, n_all10, n_unif, extra_words):
        t_h = time.perf_counter()
        w_all10 = [random_reduced_word_all10(L_odd, rng) for _ in range(n_all10)]
        w_unif = [random_uniform_full_support_cyclically_reduced(L_odd, rng) for _ in range(n_unif)]
        batches = [("random_all10", w_all10), ("uniform_full_support", w_unif)]
        if extra_words:
            batches.append(("si_times_hyp18", extra_words))

        batch_stats = {}
        cores = {}
        for bname, blist in batches:
            bhits = 0
            for w in blist:
                M = word_matrix_fast(w, nbrs)
                hyp, cp = is_hyperbolic_o91_exact(M, True)
                if not hyp:
                    continue
                bhits += 1
                q_pal = verify_odd_parity_charpoly(cp)
                core, removed = cyclo_reduce_palindromic(q_pal)
                key = (tuple(cp), tuple(core))
                if key not in cores:
                    mu, sgn = exact_spectral_radius_from_cp(cp)
                    cores[key] = {
                        "charpoly_deg10": list(cp),
                        "quotient_deg8_palindromic": q_pal,
                        "salem_or_perron_core": list(core),
                        "core_degree": len(core) - 1,
                        "cyclotomic_removed": removed,
                        "mu": round(mu, 12),
                        "sign_pair": sgn,
                        "rate_at_L": round(math.log(mu) / L_odd, 10),
                        "rate_over_lehmer": round((math.log(mu) / L_odd) / rate_lehmer, 6),
                        "hit_count": 0,
                        "witnesses": [],
                    }
                cores[key]["hit_count"] += 1
                if len(cores[key]["witnesses"]) < 6:
                    cores[key]["witnesses"].append(w)
            batch_stats[bname] = {"tested": len(blist), "hyperbolic_hits": bhits}

        # Iterated minimal length + SO(32) / O^+(10, 2) order for every distinct core
        core_list = []
        for key, info in sorted(cores.items(), key=lambda kv: kv[1]["mu"]):
            min_lens = []
            best_rm = None
            best_orig = None
            for w_ex in info["witnesses"]:
                rm = iterated_cyclic_min(
                    w_ex, nbrs, C10, v_in, max_states=1000, braid_trials=1500, rng=rng
                )
                min_lens.append(rm["min_len"])
                if best_rm is None or rm["min_len"] < best_rm["min_len"]:
                    best_rm = rm
                    best_orig = w_ex
            w_min = best_rm["min_word_0based"]
            so_info = word_so32_order(w_min, so_ctx)
            # Also check SO(32) order on original witness if length differs
            so_orig = word_so32_order(best_orig, so_ctx) if len(best_orig) != len(w_min) else so_info
            cmin_obs = min(min_lens)
            core_list.append({
                "charpoly_deg10": info["charpoly_deg10"],
                "quotient_deg8_palindromic": info["quotient_deg8_palindromic"],
                "salem_or_perron_core": info["salem_or_perron_core"],
                "core_degree": info["core_degree"],
                "cyclotomic_removed": info["cyclotomic_removed"],
                "mu": info["mu"],
                "sign_pair": info["sign_pair"],
                "rate_at_L": info["rate_at_L"],
                "rate_at_cmin": round(math.log(info["mu"]) / cmin_obs, 10),
                "rate_at_cmin_over_lehmer": round((math.log(info["mu"]) / cmin_obs) / rate_lehmer, 6),
                "hit_count": info["hit_count"],
                "witness_iterated_min_lens": sorted(min_lens),
                "iterated_min_conjugacy_len": cmin_obs,
                "orig_witness_1based": [x + 1 for x in best_orig],
                "min_witness_1based": [x + 1 for x in w_min],
                "so32_on_min_witness": so_info,
                "so32_on_orig_witness": so_orig,
            })

        tot_tested = sum(v["tested"] for v in batch_stats.values())
        tot_hits = sum(v["hyperbolic_hits"] for v in batch_stats.values())
        dt_h = round(time.perf_counter() - t_h, 3)
        print(
            f"  [Odd |w|={L_odd} ({dt_h}s)] hits={tot_hits}/{tot_tested}, "
            f"distinct_cp={len(core_list)}, mus={[c['mu'] for c in core_list]}",
            flush=True,
        )
        return {
            "length": L_odd,
            "elapsed_sec": dt_h,
            "total_tested": tot_tested,
            "total_hyperbolic_hits": tot_hits,
            "hyperbolic_pct": round(100.0 * tot_hits / tot_tested, 5),
            "batches": batch_stats,
            "distinct_charpolys": len(core_list),
            "cores": core_list,
        }

    # Build up to 5,000 s_i * w_{18} and w_{18} * s_i extensions for |w| = 19
    w19_ext = []
    for w18 in hyp18_words[:280]:
        for i in range(10):
            if i != w18[0] and i != w18[-1]:
                w19_ext.append([i] + w18)
                w19_ext.append(w18 + [i])
                if len(w19_ext) >= 5000:
                    break
        if len(w19_ext) >= 5000:
            break

    res_15 = run_odd_hunt(15, 20000, 10000, [])
    res_17 = run_odd_hunt(17, 20000, 10000, [])
    res_19 = run_odd_hunt(19, 25000, 25000, w19_ext)

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "prior_salem_iterated_audit": prior_audit,
        "len_13_exact_partition_check": {
            "elapsed_sec": dt_13,
            "total_tested": sum(v["tested"] for v in len13_results.values()),
            "total_hyperbolic_hits": sum(v["hyperbolic_hits"] for v in len13_results.values()),
            "partitions": len13_results,
        },
        "even_reference_iterated_audit": even_audit,
        "odd_exact_hunts": {
            "len_15": res_15,
            "len_17": res_17,
            "len_19": res_19,
        },
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)
    with open("<local-path>") as f:
        r1549 = json.load(f)
    ln_gamma_e10 = r1549["part1_poincare_ladder_to_E50"]["ladder"]["E10"]["ln_gamma_float"]

    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    cp_w10 = charpoly_o91_fast(word_matrix_fast(list(range(10)), nbrs), False)
    mu_lehmer, _ = exact_spectral_radius_from_cp(cp_w10)
    rate_lehmer = math.log(mu_lehmer) / 10.0

    print("[Run 1564] Part 1: 1,050k H^9 Geodesic + Global ShortLex + 3-Seed Check...", flush=True)
    part1 = run_part1(ln_gamma_e10)

    print("[Run 1564] Part 2 & 3: Iterated Conjugacy Audit, |w|=13 Exact, & |w|=15,17,19 Odd Hunt...", flush=True)
    part23 = run_part2_and_part3(rate_lehmer)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1564,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_geodesic_1m_and_multiseed_shape_not_result": part1,
        "part2_and_3_iterated_audit_and_odd_salem_l19": part23,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[Run 1564] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
