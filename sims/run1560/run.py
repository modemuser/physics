"""Run 1560 (Wave 17C):
Part 1: ShortLex (Coxeter canonical normal form) & trace-monoid commutation-sorting
        on the true H^9 geodesic billiard (225,000 bounces, shape, not a result)
        to resolve Wave 16B's 1.625 vs 0.128 Kontoyiannis entropy gap.
Part 2: Exhaustive |w| = 11 spectral/cyclic obstruction analysis (15,309 classes),
        105k+ structured |w| = 13 search across all 3 multiplicity partitions,
        and Salem polynomial spectrum across |w| = 10, 12, 14, 15, 16, 17.

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1549/run.py,
sims/run1552/run.py, sims/run1555/run.py).
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections, itertools, json).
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
    fast_kgram_entropies,
    find_smallest_positive_root_exact_80bit,
    kontoyiannis_entropy_rate,
)
from sims.run1552.run import (
    charpoly_int_fast,
    epoch_tail_stats,
    fixed_window_kontoyiannis,
    fit_power_offset,
    invert_matrix_exact,
    kasner_epochs,
    ols_linear,
    poly_div_linear,
    reduce_int_vec,
)
from sims.run1555.run import (
    build_sparse_nbrs,
    compute_wall_metrics,
    cyclo_reduce_palindromic,
    forest_orientations_top_sorts,
    form10_sparse,
    random_reduced_word_all10,
    run_geodesic_billiard_fast,
    verify_odd_parity_charpoly,
)


# ---------------------------------------------------------------------------
# Fast exact matrix & ShortLex / trace-monoid canonicalization helpers
# ---------------------------------------------------------------------------

def word_matrix_fast(word, nbrs):
    """Exact 10x10 integer reflection matrix for 0-based generator sequence word."""
    M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
    for i in word:
        nb = nbrs[i]
        ri = M[i]
        if len(nb) == 1:
            r0 = M[nb[0]]
            for c in range(10):
                ri[c] = r0[c] - ri[c]
        elif len(nb) == 2:
            r0, r1 = M[nb[0]], M[nb[1]]
            for c in range(10):
                ri[c] = r0[c] + r1[c] - ri[c]
        else:
            r0, r1, r2 = M[nb[0]], M[nb[1]], M[nb[2]]
            for c in range(10):
                ri[c] = r0[c] + r1[c] + r2[c] - ri[c]
    return M


def fast_trace_power_32(M):
    """4 matrix squarings + inner dot product = exact tr(M^{32})."""
    cur = M
    for _ in range(4):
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
    tr = 0
    for i in range(10):
        ci = cur[i]
        for j in range(10):
            tr += ci[j] * cur[j][i]
    return tr


def charpoly_o91_fast(M, is_odd):
    """Exact 10x10 integer characteristic polynomial for M in O(9, 1) using
    anti-palindromic (det = -1) or palindromic (det = +1) symmetry via Newton identities.
    Odd words require only 1 matrix multiplication (M^2); even words require 2 (M^2, M^3).
    """
    p1 = sum(M[i][i] for i in range(10))
    M2 = [[0] * 10 for _ in range(10)]
    p2 = 0
    for i in range(10):
        mi = M[i]
        m2i = M2[i]
        for j in range(10):
            p2 += mi[j] * M[j][i]
            s = 0
            for k in range(10):
                s += mi[k] * M[k][j]
            m2i[j] = s
    p3 = 0
    p4 = 0
    for i in range(10):
        m2i = M2[i]
        for j in range(10):
            m2ij = m2i[j]
            p3 += m2ij * M[j][i]
            p4 += m2ij * M2[j][i]

    e1 = p1
    s2 = e1 * p1 - p2
    assert s2 % 2 == 0
    e2 = s2 // 2
    s3 = e2 * p1 - e1 * p2 + p3
    assert s3 % 3 == 0
    e3 = s3 // 3
    s4 = e3 * p1 - e2 * p2 + e1 * p3 - p4
    assert s4 % 4 == 0
    e4 = s4 // 4

    if is_odd:
        return [1, -e1, e2, -e3, e4, 0, -e4, e3, -e2, e1, -1]

    # Even length (det = +1): need p5 = tr(M^2 * M^3)
    M3 = [[0] * 10 for _ in range(10)]
    for i in range(10):
        m2i = M2[i]
        m3i = M3[i]
        for j in range(10):
            s = 0
            for k in range(10):
                s += m2i[k] * M[k][j]
            m3i[j] = s
    p5 = 0
    for i in range(10):
        m2i = M2[i]
        for j in range(10):
            p5 += m2i[j] * M3[j][i]
    s5 = e4 * p1 - e3 * p2 + e2 * p3 - e1 * p4 + p5
    assert s5 % 5 == 0
    e5 = s5 // 5
    return [1, -e1, e2, -e3, e4, -e5, e4, -e3, e2, -e1, 1]


def exact_spectral_radius_from_cp(cp):
    """Given exact integer charpoly cp, return (mu >= 1.0, sign_pair)."""
    p = list(cp)
    for r in (1, -1):
        while True:
            q = poly_div_linear(p, r)
            if q is None:
                break
            p = q
    if len(p) <= 1:
        return 1.0, 1
    for sign in (1, -1):
        ps = p if sign == 1 else [((-1) ** k) * c for k, c in enumerate(p)]
        prev = ps[0]
        for m in range(1, 200):
            t = m / 200.0
            val = 0.0
            for c in reversed(ps):
                val = val * t + c
            if (prev > 0 and val <= 0) or (prev < 0 and val >= 0) or val == 0.0:
                t0 = find_smallest_positive_root_exact_80bit(ps, iters=80)
                return float(F(1) / t0), sign
            prev = val
    return 1.0, 1


def apply_word_on_chamber(w0, nbrs, v_in, reverse=False):
    """Apply 0-based word w0 (or reversed(w0)) to v_in, returning resulting vector v."""
    v = list(v_in)
    p = [-1] * 10  # (v_in, alpha_i) == -1 for all i
    it = reversed(w0) if reverse else w0
    for i in it:
        c = p[i]
        v[i] -= c
        p[i] = -c
        for j in nbrs[i]:
            p[j] += c
    return v, p


def shortlex_reduce_word(w0, nbrs, v_in):
    """Exact Coxeter ShortLex normal form of 0-based word w0 via min_idx reduction
    of M_{w0}(v_in). Returns 0-based canonical word and verifies v_end == v_in.
    """
    v, p = apply_word_on_chamber(w0, nbrs, v_in, reverse=True)
    out = []
    max_st = len(w0) + 10
    for _ in range(max_st):
        idx = -1
        for i in range(10):
            if p[i] > 0:
                idx = i
                break
        if idx == -1:
            assert v == v_in, "ShortLex reduction did not return to v_in!"
            return out
        out.append(idx)
        c = p[idx]
        v[idx] -= c
        p[idx] = -c
        for j in nbrs[idx]:
            p[j] += c
    raise RuntimeError("Exceeded max_steps in shortlex_reduce_word")


def exact_coxeter_len_fast(w0, nbrs, v_in):
    return len(shortlex_reduce_word(w0, nbrs, v_in))


def cyclic_min_len_fast(w0, nbrs, v_in):
    L = len(w0)
    best = exact_coxeter_len_fast(w0, nbrs, v_in)
    for s in range(1, L):
        cand = exact_coxeter_len_fast(w0[s:] + w0[:s], nbrs, v_in)
        if cand < best:
            best = cand
    for g in range(10):
        cand = exact_coxeter_len_fast([g] + w0 + [g], nbrs, v_in)
        if cand < best:
            best = cand
    return best


def trace_monoid_lex_min(seq0, nbrs):
    """Exact global lexicographically minimal trace-monoid (Cartier-Foata / commutation)
    normal form of 0-based word seq0 (no braid moves, only s_i s_j = s_j s_i for C[i][j]==0).
    Uses transitive reduction of non-commuting precedence DAG + Kahn min-generator sort.
    """
    n = len(seq0)
    pos_lists = [[] for _ in range(10)]
    adj_out = [[] for _ in range(n)]
    indeg = [0] * n
    last_occ = [-1] * 10
    for t, g in enumerate(seq0):
        pos_lists[g].append(t)
        u_same = last_occ[g]
        if u_same != -1:
            adj_out[u_same].append(t)
            indeg[t] += 1
        for h in nbrs[g]:
            uh = last_occ[h]
            if uh != -1:
                adj_out[uh].append(t)
                indeg[t] += 1
        last_occ[g] = t

    ptr = [0] * 10
    lens = [len(pl) for pl in pos_lists]
    out = []
    displacements = []
    for out_pos in range(n):
        chosen = -1
        for g in range(10):
            pg = ptr[g]
            if pg < lens[g] and indeg[pos_lists[g][pg]] == 0:
                chosen = g
                break
        assert chosen != -1, f"Cycle or deadlock in trace DAG at step {out_pos}"
        u = pos_lists[chosen][ptr[chosen]]
        ptr[chosen] += 1
        out.append(chosen)
        displacements.append(abs(u - out_pos))
        for nxt in adj_out[u]:
            indeg[nxt] -= 1
    assert len(out) == n
    return out, displacements


# ---------------------------------------------------------------------------
# Part 1: ShortLex & Commutation-Sorted Geodesic Billiard (225,000 bounces)
# ---------------------------------------------------------------------------

def analyze_symbolic_stream(name, seq0, C10, nbrs, Ts, eval_start, eval_end, n_samples=600):
    t0 = time.perf_counter()
    n = len(seq0)
    seq1 = [x + 1 for x in seq0]
    seq_bytes = bytes(seq0)

    comm_pairs = sum(1 for a, b in zip(seq0, seq0[1:]) if C10[a][b] == 0)
    comm_frac = comm_pairs / (n - 1)

    counts = [0] * 10
    for s in seq0:
        counts[s] += 1
    wall_stats = compute_wall_metrics(counts, n)

    block_ent = fast_kgram_entropies([seq1], max_m=7)
    _, ep_int = kasner_epochs(seq1)
    ep_stats = epoch_tail_stats(ep_int)

    scaling = []
    for T in Ts:
        hw_r, hw_m, mean_Lw, ns_w = fixed_window_kontoyiannis(seq_bytes, T, eval_start, eval_end, n_samples=n_samples)
        he_r, mean_Le, ns_e = kontoyiannis_entropy_rate(seq_bytes[:T], n_samples=n_samples)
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
    h_inf_log_w, c_log_w, sse_log_w = ols_linear(inv_ln_Ts, hw_vals)
    h_inf_log_e, c_log_e, sse_log_e = ols_linear(inv_ln_Ts, he_vals)
    pow_fit_w = fit_power_offset(Ts, hw_vals)

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"    [{name:22s} ({dt:5.2f}s)] comm={100*comm_frac:5.2f}%, V7={block_ent['V_distinct']['V_7']:6d}, "
        f"h6={block_ent['h_cond_nats']['h_6']:.4f}, h_win(10k->200k)=({hw_vals[0]:.5f}->{hw_vals[-1]:.5f}), "
        f"mean_L=({scaling[0]['fixed_window_mean_match_len']:.2f}->{scaling[-1]['fixed_window_mean_match_len']:.2f})",
        flush=True,
    )
    return {
        "analysis_sec": dt,
        "length": n,
        "commuting_consecutive_frac": round(comm_frac, 6),
        "wall_frequencies": wall_stats,
        "block_entropies_k0_to_6": block_ent,
        "kasner_epoch_stats_shape_not_result": ep_stats,
        "kontoyiannis_scaling": {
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
        },
    }


def run_part1(ln_gamma_e10):
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)

    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]
    p_vin = [sum(C10[i][j] * v_in[j] for j in range(10)) for i in range(10)]
    assert p_vin == [-1] * 10

    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(9)) for r in range(10))
    m_x0 = -sum(x0_int[i] * (2 * x0_int[i] - sum(x0_int[j] for j in nbrs[i])) for i in range(10))
    nx0 = math.sqrt(float(m_x0))
    x0_f = [float(z) / nx0 for z in x0_int]

    rng = random.Random(155501)
    g = [rng.gauss(0.0, 1.0) for _ in range(10)]
    gx = form10_sparse(g, x0_f, nbrs)
    g = [g[k] + gx * x0_f[k] for k in range(10)]
    ng = math.sqrt(form10_sparse(g, g, nbrs))
    v0_f = [z / ng for z in g]

    B_total = 225000
    t_geo = time.perf_counter()
    geo_res = run_geodesic_billiard_fast(x0_f, v0_f, nbrs, B_total, gs_interval=50, track_16d_steps=0)
    dt_geo = round(time.perf_counter() - t_geo, 3)

    seq_raw0 = [s - 1 for s in geo_res["seq"]]
    l_geos = geo_res["l_geos"]
    mean_l_geo = sum(l_geos) / B_total
    pesin_8l = 8.0 * mean_l_geo
    print(f"  [Part 1 Geodesic {B_total} ({dt_geo}s)] <l_geo>={mean_l_geo:.8f}, 8*<l_geo>={pesin_8l:.8f}", flush=True)

    # Verify non-confluence test case for trace_monoid_lex_min: [9, 4, 8] -> [4, 9, 8]
    test_lex, _ = trace_monoid_lex_min([9, 4, 8], nbrs)
    assert test_lex == [4, 9, 8], f"Trace lex-min check failed: {test_lex}"

    # Encoding 2: Exact global trace-monoid lex-min (commutation-sorted, no braid moves)
    t_c = time.perf_counter()
    seq_comm0, disps = trace_monoid_lex_min(seq_raw0, nbrs)
    dt_comm = round(time.perf_counter() - t_c, 3)
    v_raw_full, _ = apply_word_on_chamber(seq_raw0, nbrs, v_in, reverse=True)
    v_comm_full, _ = apply_word_on_chamber(seq_comm0, nbrs, v_in, reverse=True)
    assert v_raw_full == v_comm_full, "Commutation-sorted word changed W(E_10) element!"
    comm_changed_pos = sum(1 for a, b in zip(seq_raw0, seq_comm0) if a != b)

    # Encoding 3: Exact E_9-epoch ShortLex (each segment between s_{10} hits reduced by min_idx)
    t_e1 = time.perf_counter()
    seq_ep1 = []
    cur_ep = []
    ep1_total = 0
    ep1_changed = 0
    ep1_shortened = 0
    for s in seq_raw0:
        if s == 9:
            ep1_total += 1
            red = shortlex_reduce_word(cur_ep, nbrs, v_in)
            if len(red) != len(cur_ep):
                ep1_shortened += 1
            if red != cur_ep:
                ep1_changed += 1
            seq_ep1.extend(red)
            seq_ep1.append(9)
            cur_ep = []
        else:
            cur_ep.append(s)
    if cur_ep:
        ep1_total += 1
        red = shortlex_reduce_word(cur_ep, nbrs, v_in)
        if len(red) != len(cur_ep):
            ep1_shortened += 1
        if red != cur_ep:
            ep1_changed += 1
        seq_ep1.extend(red)
    dt_ep1 = round(time.perf_counter() - t_e1, 3)

    # Encoding 4: Exact 5-epoch-block ShortLex (5 consecutive E_9 epochs + their s_{10} hits reduced together)
    t_e5 = time.perf_counter()
    seq_ep5 = []
    cur_blk = []
    s10_in_blk = 0
    ep5_total = 0
    ep5_changed = 0
    ep5_shortened = 0
    for s in seq_raw0:
        cur_blk.append(s)
        if s == 9:
            s10_in_blk += 1
            if s10_in_blk == 5:
                ep5_total += 1
                red = shortlex_reduce_word(cur_blk, nbrs, v_in)
                if len(red) != len(cur_blk):
                    ep5_shortened += 1
                if red != cur_blk:
                    ep5_changed += 1
                seq_ep5.extend(red)
                cur_blk = []
                s10_in_blk = 0
    if cur_blk:
        ep5_total += 1
        red = shortlex_reduce_word(cur_blk, nbrs, v_in)
        if len(red) != len(cur_blk):
            ep5_shortened += 1
        if red != cur_blk:
            ep5_changed += 1
        seq_ep5.extend(red)
    dt_ep5 = round(time.perf_counter() - t_e5, 3)

    # Encoding 5: Exact GLOBAL 225,000-bounce Coxeter ShortLex (min_idx of full M_{seq}(v_in))
    t_gl = time.perf_counter()
    seq_global = shortlex_reduce_word(seq_raw0, nbrs, v_in)
    dt_gl = round(time.perf_counter() - t_gl, 3)
    global_shortened = B_total - len(seq_global)
    assert len(seq_global) == B_total, f"Geodesic word shortened globally by {global_shortened}!"

    Ts = [10000, 25000, 50000, 100000, 200000]
    eval_start = 200000
    eval_end = 224500

    streams = {
        "1_raw_geodesic": seq_raw0,
        "2_commutation_sorted": seq_comm0,
        "3_epoch_1_shortlex": seq_ep1,
        "4_epoch_5_block_shortlex": seq_ep5,
        "5_global_shortlex": seq_global,
    }
    analyses = {}
    for name, s0 in streams.items():
        analyses[name] = analyze_symbolic_stream(name, s0, C10, nbrs, Ts, eval_start, eval_end, n_samples=600)

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "bounces": B_total,
        "geodesic_engine_sec": dt_geo,
        "mean_l_geo": round(mean_l_geo, 8),
        "eight_times_mean_l_geo": round(pesin_8l, 8),
        "ln_gamma_E10": round(ln_gamma_e10, 8),
        "stability_checks": {
            "max_abs_xx_plus_1": geo_res["max_drift_xx_plus_1"],
            "max_abs_vv_minus_1": geo_res["max_drift_vv_minus_1"],
            "max_abs_xv": geo_res["max_drift_xv"],
        },
        "canonicalization_diagnostics": {
            "commutation_sorted": {
                "compute_sec": dt_comm,
                "exact_group_element_preserved": True,
                "positions_changed": comm_changed_pos,
                "positions_changed_frac": round(comm_changed_pos / B_total, 6),
                "mean_displacement": round(sum(disps) / len(disps), 4),
                "max_displacement": max(disps),
            },
            "epoch_1_shortlex": {
                "compute_sec": dt_ep1,
                "epochs_total": ep1_total,
                "epochs_changed": ep1_changed,
                "epochs_shortened": ep1_shortened,
            },
            "epoch_5_block_shortlex": {
                "compute_sec": dt_ep5,
                "blocks_total": ep5_total,
                "blocks_changed": ep5_changed,
                "blocks_shortened": ep5_shortened,
            },
            "global_shortlex": {
                "compute_sec": dt_gl,
                "exact_coxeter_length": len(seq_global),
                "letters_shortened": global_shortened,
            },
        },
        "Ts": Ts,
        "eval_window": [eval_start, eval_end],
        "streams": analyses,
    }


# ---------------------------------------------------------------------------
# Part 2: |w| = 11 Obstruction, |w| = 13 Structured Search, & |w| = 10..17 Salem Spectrum
# ---------------------------------------------------------------------------

def build_cyclotomics_upto_60():
    """Return dict {m: Phi_m(x)} as descending integer coefficient lists for m = 1..60."""
    # Exact recurrence: x^m - 1 = prod_{d|m} Phi_d(x)
    phis = {}
    for m in range(1, 61):
        # Start with x^m - 1
        cur = [1] + [0] * (m - 1) + [-1]
        for d in range(1, m):
            if m % d == 0:
                cur = poly_div_exact(cur, phis[d])
                assert cur is not None
        phis[m] = cur
    return phis


def poly_div_exact(num, den):
    """Exact integer polynomial division (descending order); returns quotient or None."""
    if len(num) < len(den):
        return None
    rem = list(num)
    deg_d = len(den) - 1
    d0 = den[0]
    quot = [0] * (len(rem) - deg_d)
    for i in range(len(rem) - deg_d):
        if rem[i] % d0 != 0:
            return None
        c = rem[i] // d0
        quot[i] = c
        if c:
            for j in range(deg_d + 1):
                rem[i + j] -= c * den[j]
    if all(z == 0 for z in rem):
        return quot
    return None


def factor_cyclotomic_complete(cp, phis):
    """Factor integer polynomial cp completely into Phi_m factors (m = 1..60) if possible."""
    cur = list(cp)
    factors = Counter()
    for m in range(1, 61):
        phi = phis[m]
        while len(cur) >= len(phi):
            q = poly_div_exact(cur, phi)
            if q is None:
                break
            cur = q
            factors[m] += 1
    return factors, cur


def random_word_partition(counts_by_gen, rng):
    """Generate a cyclically reduced word with exact multiplicity profile counts_by_gen."""
    base = []
    for g, cnt in enumerate(counts_by_gen):
        base.extend([g] * cnt)
    L = len(base)
    while True:
        rng.shuffle(base)
        ok = True
        for k in range(1, L):
            if base[k] == base[k - 1]:
                ok = False
                break
        if ok and base[0] != base[-1]:
            return list(base)


def run_part2():
    t_start = time.perf_counter()
    C10 = stack.C10
    nbrs = build_sparse_nbrs(C10)
    edges = [(i, j) for i in range(10) for j in range(i + 1, 10) if C10[i][j] == -1]
    Cinv, _ = invert_matrix_exact(C10)
    v_in = [sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10)]

    phis = build_cyclotomics_upto_60()

    # Cross-check charpoly_o91_fast vs charpoly_int_fast on 20 odd and 20 even matrices
    rng = random.Random(156001)
    for _ in range(20):
        wo = random_reduced_word_all10(13, rng)
        Mo = word_matrix_fast(wo, nbrs)
        assert charpoly_o91_fast(Mo, True) == charpoly_int_fast(Mo)
        we = random_reduced_word_all10(12, rng)
        Me = word_matrix_fast(we, nbrs)
        assert charpoly_o91_fast(Me, False) == charpoly_int_fast(Me)

    # -----------------------------------------------------------------------
    # Part 2a: Exhaustive |w| = 11 spectral & cyclic-length obstruction census
    # -----------------------------------------------------------------------
    t_11 = time.perf_counter()
    cp_counts_11 = Counter()
    cp_examples_11 = {}
    len_reduced_11 = Counter()
    cyc_len_11 = Counter()
    cyc_len_by_cp = {}
    exhaustive_11_count = 0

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
                        M = word_matrix_fast(w, nbrs)
                        cp = tuple(charpoly_o91_fast(M, True))
                        cp_counts_11[cp] += 1
                        if cp not in cp_examples_11:
                            cp_examples_11[cp] = w
                        cl = exact_coxeter_len_fast(w, nbrs, v_in)
                        len_reduced_11[cl] += 1
                        # Check cyclic minimal length: first check cyclic shifts (fast), then conjugations if still 11
                        best_c = cl
                        if best_c == 11:
                            for s in range(1, 11):
                                c2 = exact_coxeter_len_fast(w[s:] + w[:s], nbrs, v_in)
                                if c2 < best_c:
                                    best_c = c2
                                    break
                        if best_c == 11:
                            best_c = cyclic_min_len_fast(w, nbrs, v_in)
                        cyc_len_11[best_c] += 1
                        cyc_len_by_cp.setdefault(cp, Counter())[best_c] += 1
                        exhaustive_11_count += 1

    assert exhaustive_11_count == 15309
    len11_cp_summary = []
    parabolic_11_total = 0
    elliptic_11_total = 0
    for cp, cnt in cp_counts_11.most_common():
        facs, rem = factor_cyclotomic_complete(list(cp), phis)
        assert rem == [1], f"Unfactored remainder at len 11: {rem} for cp={cp}"
        # In O(9,1), repeated factor (e.g. Phi_1^3, Phi_2^3, or Phi_m^2 with m >= 3) can be parabolic or semisimple;
        # Check M^order == I for exact finite vs infinite parabolic order!
        ex_w = cp_examples_11[cp]
        M_ex = word_matrix_fast(ex_w, nbrs)
        lcm_ord = 1
        for m_cyc in facs:
            lcm_ord = (lcm_ord * m_cyc) // math.gcd(lcm_ord, m_cyc)
        # Compute M_ex^lcm_ord to test finite order vs infinite parabolic Jordan block
        Mp = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
        base = M_ex
        e = lcm_ord
        while e:
            if e & 1:
                Mp = [[sum(Mp[i][k] * base[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
            e >>= 1
            if e:
                base = [[sum(base[i][k] * base[k][j] for k in range(10)) for j in range(10)] for i in range(10)]
        is_finite_order = (Mp == [[1 if i == j else 0 for j in range(10)] for i in range(10)])
        if is_finite_order:
            elliptic_11_total += cnt
        else:
            parabolic_11_total += cnt
        len11_cp_summary.append({
            "count": cnt,
            "charpoly": list(cp),
            "cyclotomic_exponents": {f"Phi_{k}": v for k, v in sorted(facs.items())},
            "cyclotomic_lcm": lcm_ord,
            "finite_order": is_finite_order,
            "cyclic_min_len_hist": dict(sorted(cyc_len_by_cp[cp].items())),
            "example_word_1based": [x + 1 for x in ex_w],
        })
    dt_11 = round(time.perf_counter() - t_11, 3)
    print(
        f"  [Part 2a |w|=11 ({dt_11}s)] classes={exhaustive_11_count}, distinct_cp={len(cp_counts_11)}, "
        f"finite={elliptic_11_total}, parabolic={parabolic_11_total}, cyc_min_len={dict(sorted(cyc_len_11.items()))}",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # Part 2b: Salem census across |w| = 10, 12, 13, 14, 15, 16, 17
    # -----------------------------------------------------------------------
    mu_lehmer, _, cp_w10 = exact_spectral_radius_from_cp(
        charpoly_o91_fast(word_matrix_fast(list(range(10)), nbrs), False)
    ), None, charpoly_o91_fast(word_matrix_fast(list(range(10)), nbrs), False)
    # Wait: unpack cleanly
    cp_w10 = charpoly_o91_fast(word_matrix_fast(list(range(10)), nbrs), False)
    mu_lehmer, _ = exact_spectral_radius_from_cp(cp_w10)
    rate_lehmer = math.log(mu_lehmer) / 10.0

    def analyze_word_batch(words, L, is_odd, check_cyc_on_all=False, max_cyc_per_core=2):
        hits = []
        salem_cores = {}
        for w in words:
            M = word_matrix_fast(w, nbrs)
            if abs(fast_trace_power_32(M)) <= 10:
                continue
            cp = charpoly_o91_fast(M, is_odd)
            mu, sgn = exact_spectral_radius_from_cp(cp)
            if mu <= 1.0 + 1e-9:
                continue
            if is_odd:
                q_pal = verify_odd_parity_charpoly(cp)
            else:
                q_pal = list(cp)
            core, removed = cyclo_reduce_palindromic(q_pal)
            core_t = tuple(core)
            rec = {
                "word": w,
                "mu": mu,
                "sign_pair": sgn,
                "rate": math.log(mu) / L,
                "cp": cp,
                "core": core_t,
                "removed": removed,
            }
            hits.append(rec)
            if core_t not in salem_cores:
                salem_cores[core_t] = {
                    "salem_core_poly": list(core_t),
                    "degree": len(core_t) - 1,
                    "mu": round(mu, 10),
                    "sign_pair": sgn,
                    "rate_at_L": round(math.log(mu) / L, 10),
                    "rate_over_lehmer": round((math.log(mu) / L) / rate_lehmer, 6),
                    "hit_count": 0,
                    "examples": [],
                }
            salem_cores[core_t]["hit_count"] += 1
            if len(salem_cores[core_t]["examples"]) < max_cyc_per_core:
                cl = exact_coxeter_len_fast(w, nbrs, v_in)
                cml = cyclic_min_len_fast(w, nbrs, v_in)
                salem_cores[core_t]["examples"].append({
                    "word_1based": [x + 1 for x in w],
                    "exact_coxeter_len": cl,
                    "cyclic_min_len": cml,
                    "cyclotomic_removed": removed,
                })

        if check_cyc_on_all and hits:
            for r in hits:
                r["exact_coxeter_len"] = exact_coxeter_len_fast(r["word"], nbrs, v_in)
                r["cyclic_min_len"] = cyclic_min_len_fast(r["word"], nbrs, v_in)
                r["rate_true_cmin"] = math.log(r["mu"]) / r["cyclic_min_len"]

        # Verify cyclic_min_len == L on min-mu and max-mu cores (filtering true minimal-length hits if any)
        # For each core, also ensure we check whether ANY hit has cyclic_min_len == L (or check up to 5 examples)
        true_L_cores = []
        for core_t, info in salem_cores.items():
            # Check up to 8 hits of this core to see if cyclic_min_len == L occurs
            same_len_found = any(ex["cyclic_min_len"] == L for ex in info["examples"])
            if not same_len_found:
                checked = 0
                for r in hits:
                    if r["core"] == core_t:
                        cml = r.get("cyclic_min_len") or cyclic_min_len_fast(r["word"], nbrs, v_in)
                        if cml == L:
                            info["examples"].append({
                                "word_1based": [x + 1 for x in r["word"]],
                                "exact_coxeter_len": exact_coxeter_len_fast(r["word"], nbrs, v_in),
                                "cyclic_min_len": cml,
                                "cyclotomic_removed": r["removed"],
                            })
                            same_len_found = True
                            break
                        checked += 1
                        if checked >= 12:
                            break
            info["verified_cyclic_min_len_eq_L"] = same_len_found
            if same_len_found:
                true_L_cores.append(info)

        cores_sorted = sorted(salem_cores.values(), key=lambda d: d["mu"])
        true_sorted = sorted(true_L_cores, key=lambda d: d["mu"])
        return {
            "length": L,
            "tested": len(words),
            "hyperbolic_hits": len(hits),
            "hyperbolic_pct": round(100.0 * len(hits) / len(words), 4) if words else 0.0,
            "distinct_salem_cores_all_hits": len(cores_sorted),
            "distinct_salem_cores_verified_cmin_eq_L": len(true_sorted),
            "min_mu_all_hits": cores_sorted[0] if cores_sorted else None,
            "max_mu_all_hits": cores_sorted[-1] if cores_sorted else None,
            "min_mu_verified_cmin_eq_L": true_sorted[0] if true_sorted else None,
            "max_mu_verified_cmin_eq_L": true_sorted[-1] if true_sorted else None,
            "all_salem_cores": cores_sorted,
            "raw_hits": hits,
        }

    # |w| = 10: 500 random Coxeter elements
    w10_cands = []
    for _ in range(500):
        p = list(range(10))
        rng.shuffle(p)
        w10_cands.append(p)
    res_10 = analyze_word_batch(w10_cands, 10, False, max_cyc_per_core=2)

    # |w| = 12: 10,000 random cyclically reduced
    t_12 = time.perf_counter()
    w12_cands = [random_reduced_word_all10(12, rng) for _ in range(10000)]
    res_12 = analyze_word_batch(w12_cands, 12, False, max_cyc_per_core=3)
    hyp12_words = [r["word"] for r in res_12["raw_hits"]]
    print(
        f"  [|w|=12 ({time.perf_counter()-t_12:.2f}s)] hits={res_12['hyperbolic_hits']}/10000, "
        f"distinct_cores={res_12['distinct_salem_cores_all_hits']}",
        flush=True,
    )

    # |w| = 13: >105,000 structured + partition-stratified tests
    t_13 = time.perf_counter()
    # Partition (4, 1^9): 20,000
    w13_p4 = []
    for _ in range(20000):
        k = rng.randrange(10)
        cnts = [1] * 10
        cnts[k] = 4
        w13_p4.append(random_word_partition(cnts, rng))
    # Partition (3, 2, 1^8): 30,000
    w13_p32 = []
    for _ in range(30000):
        k1, k2 = rng.sample(range(10), 2)
        cnts = [1] * 10
        cnts[k1] = 3
        cnts[k2] = 2
        w13_p32.append(random_word_partition(cnts, rng))
    # Partition (2, 2, 2, 1^7): 35,000
    w13_p222 = []
    for _ in range(35000):
        ks = rng.sample(range(10), 3)
        cnts = [1] * 10
        for k in ks:
            cnts[k] = 2
        w13_p222.append(random_word_partition(cnts, rng))
    # Systematic s_i s_j s_k * W_10 across 10 Coxeter permutations: 7,290
    cox10_list = [list(range(10)), list(reversed(range(10)))]
    for _ in range(8):
        p = list(range(10))
        rng.shuffle(p)
        cox10_list.append(p)
    w13_sys_ijk = []
    for W in cox10_list:
        for i in range(10):
            for j in range(10):
                if j == i:
                    continue
                for k in range(10):
                    if k == j or k == W[0] or i == W[-1]:
                        continue
                    w13_sys_ijk.append([i, j, k] + W)
    # Systematic s_i * w_{12} and w_{12} * s_i from up to 400 hyperbolic w_{12}
    w13_sw12 = []
    for w12 in hyp12_words[:400]:
        for i in range(10):
            if i != w12[0] and i != w12[-1]:
                w13_sw12.append([i] + w12)
                w13_sw12.append(w12 + [i])
    # Extra 5,000 uniform random
    w13_unif = [random_reduced_word_all10(13, rng) for _ in range(5000)]

    sub_13 = {
        "partition_4_1x9": analyze_word_batch(w13_p4, 13, True, check_cyc_on_all=True),
        "partition_3_2_1x8": analyze_word_batch(w13_p32, 13, True, check_cyc_on_all=True),
        "partition_2_2_2_1x7": analyze_word_batch(w13_p222, 13, True, check_cyc_on_all=True),
        "sys_ijk_times_10_coxeter": analyze_word_batch(w13_sys_ijk, 13, True, check_cyc_on_all=True),
        "sys_si_times_400_hyp_w12": analyze_word_batch(w13_sw12, 13, True, check_cyc_on_all=True),
        "uniform_random_5k": analyze_word_batch(w13_unif, 13, True, check_cyc_on_all=True),
    }
    total_13_tested = sum(d["tested"] for d in sub_13.values())
    total_13_hits = sum(d["hyperbolic_hits"] for d in sub_13.values())
    print(
        f"  [|w|=13 ({time.perf_counter()-t_13:.2f}s)] hits={total_13_hits}/{total_13_tested}",
        flush=True,
    )

    # |w| = 14: 10,000 random
    t_14 = time.perf_counter()
    w14_cands = [random_reduced_word_all10(14, rng) for _ in range(10000)]
    res_14 = analyze_word_batch(w14_cands, 14, False, max_cyc_per_core=3)
    hyp14_words = [r["word"] for r in res_14["raw_hits"]]
    print(
        f"  [|w|=14 ({time.perf_counter()-t_14:.2f}s)] hits={res_14['hyperbolic_hits']}/10000, "
        f"distinct_cores={res_14['distinct_salem_cores_all_hits']}",
        flush=True,
    )

    # |w| = 15: 25,000 random + s_i * w_{14} from 200 hyperbolic w_{14}
    t_15 = time.perf_counter()
    w15_rand = [random_reduced_word_all10(15, rng) for _ in range(25000)]
    w15_sw14 = []
    for w14 in hyp14_words[:200]:
        for i in range(10):
            if i != w14[0] and i != w14[-1]:
                w15_sw14.append([i] + w14)
                w15_sw14.append(w14 + [i])
    res_15 = analyze_word_batch(w15_rand + w15_sw14, 15, True, check_cyc_on_all=True, max_cyc_per_core=4)
    print(
        f"  [|w|=15 ({time.perf_counter()-t_15:.2f}s)] hits={res_15['hyperbolic_hits']}/{len(w15_rand)+len(w15_sw14)}, "
        f"distinct_cores={res_15['distinct_salem_cores_all_hits']}",
        flush=True,
    )

    # |w| = 16: 10,000 random
    t_16 = time.perf_counter()
    w16_cands = [random_reduced_word_all10(16, rng) for _ in range(10000)]
    res_16 = analyze_word_batch(w16_cands, 16, False, max_cyc_per_core=3)
    hyp16_words = [r["word"] for r in res_16["raw_hits"]]
    print(
        f"  [|w|=16 ({time.perf_counter()-t_16:.2f}s)] hits={res_16['hyperbolic_hits']}/10000, "
        f"distinct_cores={res_16['distinct_salem_cores_all_hits']}",
        flush=True,
    )

    # |w| = 17: 15,000 random + s_i * w_{16} from 200 hyperbolic w_{16}
    t_17 = time.perf_counter()
    w17_rand = [random_reduced_word_all10(17, rng) for _ in range(15000)]
    w17_sw16 = []
    for w16 in hyp16_words[:200]:
        for i in range(10):
            if i != w16[0] and i != w16[-1]:
                w17_sw16.append([i] + w16)
                w17_sw16.append(w16 + [i])
    res_17 = analyze_word_batch(w17_rand + w17_sw16, 17, True, check_cyc_on_all=True, max_cyc_per_core=4)
    print(
        f"  [|w|=17 ({time.perf_counter()-t_17:.2f}s)] hits={res_17['hyperbolic_hits']}/{len(w17_rand)+len(w17_sw16)}, "
        f"distinct_cores={res_17['distinct_salem_cores_all_hits']}",
        flush=True,
    )

    # Strip raw_hits from JSON output to keep results.json clean and compact
    def clean_summary(d):
        out = dict(d)
        out.pop("raw_hits", None)
        return out

    sub_13_clean = {k: clean_summary(v) for k, v in sub_13.items()}

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "W10_lehmer_reference": {
            "mu_lehmer": round(mu_lehmer, 10),
            "ln_mu_over_10": round(rate_lehmer, 10),
            "charpoly_desc": cp_w10,
        },
        "len_11_exhaustive_obstruction": {
            "compute_sec": dt_11,
            "total_classes": exhaustive_11_count,
            "hyperbolic_hits": 0,
            "distinct_charpolys": len(cp_counts_11),
            "finite_order_total": elliptic_11_total,
            "parabolic_infinite_order_total": parabolic_11_total,
            "exact_coxeter_len_hist": dict(sorted(len_reduced_11.items())),
            "cyclic_min_len_hist": dict(sorted(cyc_len_11.items())),
            "charpoly_classes": len11_cp_summary,
        },
        "len_13_deep_search": {
            "total_tested": total_13_tested,
            "total_hyperbolic_hits": total_13_hits,
            "sub_searches": sub_13_clean,
        },
        "salem_census_by_length": {
            "len_10": clean_summary(res_10),
            "len_12": clean_summary(res_12),
            "len_14": clean_summary(res_14),
            "len_15": clean_summary(res_15),
            "len_16": clean_summary(res_16),
            "len_17": clean_summary(res_17),
        },
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)
    with open("<local-path>") as f:
        r1549 = json.load(f)
    ln_gamma_e10 = r1549["part1_poincare_ladder_to_E50"]["ladder"]["E10"]["ln_gamma_float"]

    print("[Run 1560] Part 1: ShortLex & Commutation-Sorted Geodesic Billiard (225k bounces)...", flush=True)
    part1 = run_part1(ln_gamma_e10)

    print("[Run 1560] Part 2: |w|=11 Obstruction, |w|=13 Deep Search, & |w|=10..17 Salem Census...", flush=True)
    part2 = run_part2()

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1560,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_geodesic_shortlex_and_commutation_shape_not_result": part1,
        "part2_odd_obstruction_and_salem_spectrum": part2,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[Run 1560] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
