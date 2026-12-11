"""Run 1552: E_{10..14} Exact Signatures, Billiard Escape vs Eternal Chaos,
Non-Escaping (N-1)D Klein-Chart Lyapunov Spectra, 1M-Bounce E_{10} Kontoyiannis
Scaling & Kasner Cusp-Excursion Tail, and Hyperbolic Weyl Word Rates (shape, not a result).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1528/run.py,
sims/run1542/run.py, sims/run1549/run.py).
Pure Python 3.9 stdlib only (int, Fraction, math, random, collections, json).
"""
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
from sims.run1528.run import (
    build_adj10,
    billiard_reduce,
    dist_summary,
    invert_matrix_exact,
    kasner_epochs,
    random_outward_walk,
)
from sims.run1542.run import build_cN, charpoly_int_fast
from sims.run1549.run import (
    find_smallest_positive_root_exact_80bit,
    kontoyiannis_entropy_rate,
    mgs_qr_columns,
)


# ---------------------------------------------------------------------------
# General exact helpers
# ---------------------------------------------------------------------------

def form_N(C, u, v):
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n))


def exact_sylvester_inertia(C):
    """Exact congruence diagonalization U^T C U = D in Fraction arithmetic.
    Handles zero pivots (e.g. E_9 affine node) and verifies U^T C U == D identically.
    """
    n = len(C)
    M = [[F(C[i][j]) for j in range(n)] for i in range(n)]
    U = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]

    def swap_rc(a, b):
        if a == b:
            return
        M[a], M[b] = M[b], M[a]
        for r in range(n):
            M[r][a], M[r][b] = M[r][b], M[r][a]
            U[r][a], U[r][b] = U[r][b], U[r][a]

    def add_rc(dst, src, coeff):
        for c in range(n):
            M[dst][c] += coeff * M[src][c]
        for r in range(n):
            M[r][dst] += coeff * M[r][src]
            U[r][dst] += coeff * U[r][src]

    for k in range(n):
        if M[k][k] == 0:
            piv_diag = next((p for p in range(k + 1, n) if M[p][p] != 0), None)
            if piv_diag is not None:
                swap_rc(k, piv_diag)
            else:
                piv_off = next((p for p in range(k + 1, n) if M[k][p] != 0), None)
                if piv_off is not None:
                    add_rc(k, piv_off, F(1))
                else:
                    # Check if any nonzero remains in M[k:, k:]
                    found = None
                    for p in range(k + 1, n):
                        for q in range(p + 1, n):
                            if M[p][q] != 0:
                                found = (p, q)
                                break
                        if found is not None:
                            break
                    if found is not None:
                        swap_rc(k, found[0])
                        add_rc(k, found[1], F(1))
        if M[k][k] != 0:
            piv = M[k][k]
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    add_rc(i, k, -M[i][k] / piv)

    D = [M[i][i] for i in range(n)]
    # Verify U^T C U == diag(D) identically
    CU = [[sum(F(C[i][m]) * U[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    UTCU = [[sum(U[m][i] * CU[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            expected = D[i] if i == j else F(0)
            assert UTCU[i][j] == expected, f"Congruence check failed at ({i}, {j})"

    n_pos = sum(1 for d in D if d > 0)
    n_neg = sum(1 for d in D if d < 0)
    n_zero = sum(1 for d in D if d == 0)
    return {
        "diag_fracs": [str(d) for d in D],
        "n_pos": n_pos,
        "n_neg": n_neg,
        "n_zero": n_zero,
        "signature": [n_pos, n_neg, n_zero],
        "congruence_verified": True,
    }


# ---------------------------------------------------------------------------
# Part 1: E_{10..14} signatures, escape vs eternal chaos, & Klein Lyapunov
# ---------------------------------------------------------------------------

def run_geodesic_billiard(C, x0, v0, max_steps=5000):
    """True H^{N-1} geodesic billiard (shape, not a result) starting at (x0, v0)
    with (x0, x0) = -1, (x0, v0) = 0, (v0, v0) = 1.
    Returns (escaped_bool, bounces, seq_1based).
    """
    N = len(C)
    cur_x = list(x0)
    cur_v = list(v0)
    seq = []
    for step in range(max_steps):
        px = [sum(C[i][j] * cur_x[j] for j in range(N)) for i in range(N)]
        pv = [sum(C[i][j] * cur_v[j] for j in range(N)) for i in range(N)]
        best_i = None
        best_t = 1.0
        for i in range(N):
            if px[i] + pv[i] > 1e-13 and pv[i] > 1e-15:
                t_i = -px[i] / pv[i]
                if 0.0 <= t_i < best_t:
                    best_t = t_i
                    best_i = i
        if best_i is None:
            return True, step, seq
        seq.append(best_i + 1)
        t = best_t
        denom = math.sqrt(max(1e-30, 1.0 - t * t))
        x_new = [(cur_x[k] + t * cur_v[k]) / denom for k in range(N)]
        v_in = [(t * cur_x[k] + cur_v[k]) / denom for k in range(N)]
        c = sum(C[best_i][j] * v_in[j] for j in range(N))
        v_in[best_i] -= c
        xx = -form_N(C, x_new, x_new)
        assert xx > 0.0, f"Lost hyperboloid constraint at step {step}: xx={xx}"
        sx = 1.0 / math.sqrt(xx)
        x_new = [z * sx for z in x_new]
        xv = form_N(C, x_new, v_in)
        v_in = [v_in[k] + xv * x_new[k] for k in range(N)]
        sv = 1.0 / math.sqrt(form_N(C, v_in, v_in))
        v_in = [z * sv for z in v_in]
        cur_x, cur_v = x_new, v_in
    return False, max_steps, seq


def is_pos_quad(a, b, d):
    if a >= 0 and b >= 0:
        return a > 0 or b > 0
    if a <= 0 and b <= 0:
        return False
    if a > 0:
        return a * a > d * b * b
    return d * b * b > a * a


def cmp_quad(a1, b1, a2, b2, d):
    return is_pos_quad(a1 - a2, b1 - b2, d)


def reduce_quad_null(C, ua0, ub0, d, strategy="min_idx", max_steps=5000):
    """Exact Z[sqrt(d)] vector reflection map (min_idx or max_pair) on null vectors."""
    N = len(C)
    ua = list(ua0)
    ub = list(ub0)
    pa = [sum(C[i][j] * ua[j] for j in range(N)) for i in range(N)]
    pb = [sum(C[i][j] * ub[j] for j in range(N)) for i in range(N)]
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] != 0) for i in range(N)]
    for step in range(max_steps):
        if strategy == "min_idx":
            idx = next((i for i in range(N) if is_pos_quad(pa[i], pb[i], d)), None)
        else:
            idx = None
            ba, bb = 0, 0
            for i in range(N):
                if is_pos_quad(pa[i], pb[i], d):
                    if idx is None or cmp_quad(pa[i], pb[i], ba, bb, d):
                        idx, ba, bb = i, pa[i], pb[i]
        if idx is None:
            return True, step
        ca, cb = pa[idx], pb[idx]
        ua[idx] -= ca
        ub[idx] -= cb
        pa[idx] = -ca
        pb[idx] = -cb
        for j in nbrs[idx]:
            cji = C[j][idx]
            pa[j] -= ca * cji
            pb[j] -= cb * cji
    return False, max_steps


def reduce_int_vec(C, v_init, strategy="min_idx", max_steps=5000):
    """Exact integer vector reflection map (min_idx or max_pair)."""
    N = len(C)
    cur = list(v_init)
    p = [sum(C[i][j] * cur[j] for j in range(N)) for i in range(N)]
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] != 0) for i in range(N)]
    seq = []
    for step in range(max_steps):
        if strategy == "min_idx":
            idx = next((i for i in range(N) if p[i] > 0), None)
        else:
            idx = None
            best_p = 0
            for i in range(N):
                if p[i] > best_p:
                    best_p = p[i]
                    idx = i
        if idx is None:
            return True, step, seq, cur
        seq.append(idx + 1)
        c = p[idx]
        cur[idx] -= c
        p[idx] = -c
        for j in nbrs[idx]:
            p[j] -= c * C[j][idx]
    return False, max_steps, seq, cur


def lyapunov_klein_N(C, v_init, seq, qr_interval=25):
    """(N-1)-dimensional projective Klein-chart z = v / v[9] Lyapunov spectrum
    for future-timelike trajectories in E_N (v[9] = -(v, DELTA_N) > 0 everywhere).
    Uses exact Fraction ratios at chart_idx = 9 to avoid catastrophic cancellation.
    """
    N = len(C)
    chart_idx = 9
    d = N - 1
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
    other = [k for k in range(N) if k != chart_idx]
    pos_in_other = {k: idx for idx, k in enumerate(other)}

    cols = [[1.0 if r == c else 0.0 for r in range(d)] for c in range(d)]
    log_n = [0.0] * d
    cur = list(v_init)
    p = [sum(C[i][j] * cur[j] for j in range(N)) for i in range(N)]
    adj_all = [tuple(j for j in range(N) if C[j][i] != 0) for i in range(N)]
    B = len(seq)

    for step_idx, sym in enumerate(seq):
        i = sym - 1
        nb = nbrs[i]
        c = p[i]
        if i != chart_idx:
            row = pos_in_other[i]
            for col in cols:
                s = -col[row]
                for j in nb:
                    if j != chart_idx:
                        s += col[pos_in_other[j]]
                col[row] = s
        else:
            L_int = cur[chart_idx]
            L_new_int = L_int - c
            denom = float(F(L_new_int, L_int))
            z_all = [float(F(cur[k], L_int)) for k in range(N)]
            inv_d = 1.0 / denom
            inv_d2 = inv_d * inv_d
            nb_other = [pos_in_other[j] for j in nb if j != chart_idx]
            for col in cols:
                d_denom = sum(col[idx_j] for idx_j in nb_other)
                for r in range(d):
                    k = other[r]
                    col[r] = col[r] * inv_d - z_all[k] * inv_d2 * d_denom
        cur[i] -= c
        p[i] = -c
        for j in adj_all[i]:
            if j != i:
                p[j] -= c * C[j][i]
        if i == chart_idx or ((step_idx + 1) % qr_interval == 0) or (step_idx + 1 == B):
            mgs_qr_columns(cols, log_n)

    return sorted([x / B for x in log_n], reverse=True)


def lyapunov_spherical_N(C, v_init, seq, qr_interval=25):
    """(N-1)-dimensional spherical projective chart u = v / ||v||_2 on S^{N-1}
    (never divides by zero for spacelike or timelike trajectories).
    Tracks tangent space u^perp in Euclidean R^N via P_{u'} S_i / ||S_i u||.
    """
    N = len(C)
    nbrs = [tuple(j for j in range(N) if j != i and C[i][j] == -1) for i in range(N)]
    v_f = [float(x) for x in v_init]
    vn = math.sqrt(sum(x * x for x in v_f))
    u = [x / vn for x in v_f]

    # Initial orthonormal basis for u^perp (N-1 cols of length N)
    piv = max(range(N), key=lambda k: abs(u[k]))
    cols = []
    for i in range(N):
        if i == piv:
            continue
        col = [1.0 if r == i else 0.0 for r in range(N)]
        dot = u[i]
        for r in range(N):
            col[r] -= dot * u[r]
        cols.append(col)
    log_n = [0.0] * (N - 1)
    mgs_qr_columns(cols, [0.0] * (N - 1))

    B = len(seq)
    for step_idx, sym in enumerate(seq):
        i = sym - 1
        nb = nbrs[i]
        u_new = list(u)
        u_new[i] = -u[i] + sum(u[j] for j in nb)
        r_norm = math.sqrt(sum(x * x for x in u_new))
        inv_r = 1.0 / r_norm
        u_new = [x * inv_r for x in u_new]
        for col in cols:
            col[i] = -col[i] + sum(col[j] for j in nb)
            dot = sum(u_new[k] * col[k] for k in range(N))
            for k in range(N):
                col[k] = (col[k] - dot * u_new[k]) * inv_r
        u = u_new
        if ((step_idx + 1) % qr_interval == 0) or (step_idx + 1 == B):
            mgs_qr_columns(cols, log_n)
            # Re-project u orthogonal out of cols for numerical cleanliness
            for col in cols:
                dot = sum(u[k] * col[k] for k in range(N))
                for k in range(N):
                    col[k] -= dot * u[k]

    return sorted([x / B for x in log_n], reverse=True)


def run_part1(ln_gammas_exact):
    t_start = time.perf_counter()
    part1_res = {}

    for N in range(10, 15):
        t_n = time.perf_counter()
        C = build_cN(N)
        Cinv, det = invert_matrix_exact(C)
        assert det == F(-(N - 9)), f"Unexpected det at E_{N}: {det}"
        inertia = exact_sylvester_inertia(C)
        assert inertia["signature"] == [N - 1, 1, 0], f"Unexpected signature at E_{N}: {inertia}"

        coweight_sq = [Cinv[i][i] for i in range(N)]
        tl_cnt = sum(1 for x in coweight_sq if x < 0)
        null_cnt = sum(1 for x in coweight_sq if x == 0)
        sp_cnt = sum(1 for x in coweight_sq if x > 0)
        assert tl_cnt == 9 and null_cnt == 1 and sp_cnt == N - 10

        # Reference interior timelike point x0 (unit H^{N-1}) and exact integer x0_int
        scale_det = abs(int(det))
        x0_int = [sum(int(-Cinv[r][c] * scale_det) for c in range(9)) for r in range(N)]
        m_x0 = -form_N(C, x0_int, x0_int)
        assert m_x0 > 0
        nx0 = math.sqrt(float(m_x0))
        x0_f = [float(z) / nx0 for z in x0_int]

        # (a) 50 true H^{N-1} geodesic billiard rays (max 5000 bounces)
        rng_geo = random.Random(15520 + N)
        geo_esc = 0
        geo_steps = []
        for _ in range(50):
            g = [rng_geo.gauss(0.0, 1.0) for _ in range(N)]
            gx = form_N(C, g, x0_f)
            g = [g[k] + gx * x0_f[k] for k in range(N)]
            ng = math.sqrt(form_N(C, g, g))
            v0_f = [z / ng for z in g]
            ok, st, _ = run_geodesic_billiard(C, x0_f, v0_f, max_steps=5000)
            if ok:
                geo_esc += 1
                geo_steps.append(st)

        # (b) 50 exact Z[sqrt(d)] future null vectors under min_idx & max_neg
        rng_null = random.Random(25520 + N)
        null_min_esc = 0
        null_max_esc = 0
        null_min_steps = []
        null_max_steps = []
        for _ in range(50):
            while True:
                y = [rng_null.randint(-12, 12) for _ in range(N)]
                xy = form_N(C, x0_int, y)
                yp = [m_x0 * y[r] + xy * x0_int[r] for r in range(N)]
                k_val = form_N(C, yp, yp)
                if k_val <= 0:
                    continue
                mk = m_x0 * k_val
                sr = math.isqrt(mk)
                if sr * sr != mk:
                    break
            ua = [k_val * x0_int[r] for r in range(N)]
            ub = [yp[r] for r in range(N)]
            ok1, st1 = reduce_quad_null(C, ua, ub, mk, "min_idx", 5000)
            ok2, st2 = reduce_quad_null(C, ua, ub, mk, "max_pair", 5000)
            if ok1:
                null_min_esc += 1
                null_min_steps.append(st1)
            if ok2:
                null_max_esc += 1
                null_max_steps.append(st2)

        # (c) 50 exact integer random spacelike vectors in [1, 200]^N
        rng_sp = random.Random(35520 + N)
        sp_min_esc = 0
        sp_max_esc = 0
        sp_min_trapped_e9 = 0
        sp_max_all_walls = 0
        sp_seqs_for_lyap = []
        for idx_sp in range(50):
            while True:
                v_sp = [rng_sp.randint(1, 200) for _ in range(N)]
                if form_N(C, v_sp, v_sp) > 0:
                    break
            ok1, _, seq1, _ = reduce_int_vec(C, v_sp, "min_idx", 5000)
            ok2, _, seq2, _ = reduce_int_vec(C, v_sp, "max_pair", 5000)
            if ok1:
                sp_min_esc += 1
            elif all(s <= 9 for s in seq1[50:]):
                sp_min_trapped_e9 += 1
            if ok2:
                sp_max_esc += 1
            elif len(set(seq2)) == N:
                sp_max_all_walls += 1
            if idx_sp < 5 and not ok2:
                sp_seqs_for_lyap.append((v_sp, seq2))

        # (d) Non-escaping Klein-chart Lyapunov spectra (5 x 25k outward-walk -> billiard_reduce)
        timelike_nodes = [8, 0, 7, 3, 1]  # 0-based nodes 9, 1, 8, 4, 2 (all timelike for N=10..14)
        adj_N = [[j for j in range(N) if C[j][i] != 0] for i in range(N)]
        klein_specs = []
        lam_b_list = []
        for k_traj, node_idx in enumerate(timelike_nodes):
            v0_t = tuple(int(-Cinv[r][node_idx] * scale_det) for r in range(N))
            assert form_N(C, v0_t, v0_t) < 0
            cur = list(v0_t)
            p = [sum(C[i][j] * cur[j] for j in range(N)) for i in range(N)]
            rng_w = random.Random(45520 + 100 * N + k_traj)
            prev_i = None
            for _ in range(25000):
                cands = [i for i in range(N) if p[i] < 0 and i != prev_i]
                if not cands:
                    cands = [i for i in range(N) if p[i] < 0]
                idx = rng_w.choice(cands)
                c = p[idx]
                cur[idx] -= c
                p[idx] = -c
                for j in adj_N[idx]:
                    if j != idx:
                        p[j] -= c * C[j][idx]
                prev_i = idx
            v_init = tuple(cur)
            ok_r, st_r, seq_r, v_end = reduce_int_vec(C, v_init, "min_idx", 25100)
            assert ok_r and tuple(v_end) == v0_t and st_r == 25000
            lam_b = (math.log(v_init[9]) - math.log(v0_t[9])) / 25000.0
            sp_klein = lyapunov_klein_N(C, v_init, seq_r, qr_interval=25)
            klein_specs.append(sp_klein)
            lam_b_list.append(lam_b)

        mean_klein = [sum(sp[k] for sp in klein_specs) / len(klein_specs) for k in range(N - 1)]
        std_klein = [
            math.sqrt(sum((sp[k] - mean_klein[k]) ** 2 for sp in klein_specs) / len(klein_specs))
            for k in range(N - 1)
        ]
        lam_b_mean = sum(lam_b_list) / len(lam_b_list)
        lam_b_std = math.sqrt(sum((x - lam_b_mean) ** 2 for x in lam_b_list) / len(lam_b_list))
        trans_vals = mean_klein[1:]
        trans_pesin = sum(trans_vals)
        trans_spread = max(trans_vals) - min(trans_vals)
        ln_g = ln_gammas_exact[N]

        # Also spherical-chart Lyapunov on 5 x 10k non-escaping spacelike max_neg trajectories
        sp_lyap_specs = []
        for idx_s in range(5):
            rng_s = random.Random(55520 + 100 * N + idx_s)
            while True:
                v_s = [rng_s.randint(1, 200) for _ in range(N)]
                if form_N(C, v_s, v_s) > 0:
                    break
            ok_s, _, seq_s, _ = reduce_int_vec(C, v_s, "max_pair", 10000)
            assert not ok_s and len(seq_s) == 10000
            sp_sph = lyapunov_spherical_N(C, v_s, seq_s, qr_interval=25)
            sp_lyap_specs.append(sp_sph)
        mean_sph = [sum(sp[k] for sp in sp_lyap_specs) / len(sp_lyap_specs) for k in range(N - 1)]

        # Diagnostic check on E_10: exact integer null vectors -> 100% land on k*DELTA10; float null -> drift
        e10_diag = None
        if N == 10:
            n0 = [2, 3, 4, 6, 5, 4, 3, 2, 1, 0]
            rng_d = random.Random(65520)
            int_null_cusp = 0
            for _ in range(10):
                while True:
                    yv = [rng_d.randint(-20, 20) for _ in range(10)]
                    ny = form_N(C, n0, yv)
                    if ny != 0:
                        break
                yy = form_N(C, yv, yv)
                uv = [2 * ny * yv[k] - yy * n0[k] for k in range(10)]
                if form_N(C, uv, x0_int) > 0:
                    uv = [-z for z in uv]
                ok_d, _, _, v_end = reduce_int_vec(C, uv, "min_idx", 5000)
                if ok_d and any(v_end[k] != 0 for k in range(10)):
                    # Check if positive integer multiple of n0
                    k_mult = v_end[8]
                    if k_mult > 0 and v_end == [k_mult * z for z in n0]:
                        int_null_cusp += 1
            e10_diag = {"exact_int_null_cusp_hits_out_of_10": int_null_cusp}

        dt_n = round(time.perf_counter() - t_n, 3)
        part1_res[f"E{N}"] = {
            "N": N,
            "det_C_N": str(det),
            "sylvester_inertia": inertia,
            "coweight_norms_sq": [str(x) for x in coweight_sq],
            "coweight_counts": {"timelike": tl_cnt, "null": null_cnt, "spacelike_ultra_ideal": sp_cnt},
            "escape_test_50_rays_max5000": {
                "geodesic_H_Nm1_billiard_shape_not_result": {
                    "escaped": geo_esc,
                    "total": 50,
                    "escape_frac": round(geo_esc / 50.0, 4),
                    "median_escape_bounces": sorted(geo_steps)[len(geo_steps) // 2] if geo_steps else None,
                    "min_escape_bounces": min(geo_steps) if geo_steps else None,
                    "max_escape_bounces": max(geo_steps) if geo_steps else None,
                },
                "exact_Z_sqrtd_null_min_idx": {
                    "escaped": null_min_esc,
                    "total": 50,
                    "escape_frac": round(null_min_esc / 50.0, 4),
                    "median_escape_bounces": sorted(null_min_steps)[len(null_min_steps) // 2] if null_min_steps else None,
                },
                "exact_Z_sqrtd_null_max_neg": {
                    "escaped": null_max_esc,
                    "total": 50,
                    "escape_frac": round(null_max_esc / 50.0, 4),
                    "median_escape_bounces": sorted(null_max_steps)[len(null_max_steps) // 2] if null_max_steps else None,
                },
                "exact_int_spacelike_min_idx": {
                    "escaped": sp_min_esc,
                    "total": 50,
                    "trapped_in_E9_tail": sp_min_trapped_e9,
                },
                "exact_int_spacelike_max_neg": {
                    "escaped": sp_max_esc,
                    "total": 50,
                    "bounced_all_N_walls": sp_max_all_walls,
                },
            },
            "klein_lyapunov_5x25k_timelike_reduce_shape_not_result": {
                "lambda_billiard_mean": round(lam_b_mean, 8),
                "lambda_billiard_std": round(lam_b_std, 8),
                "spectrum_mean": [round(x, 8) for x in mean_klein],
                "spectrum_std": [round(x, 8) for x in std_klein],
                "longitudinal_ratio_to_lambda": round(mean_klein[0] / lam_b_mean, 6),
                "transverse_count": N - 2,
                "transverse_spread": round(trans_spread, 8),
                "transverse_pesin_sum": round(trans_pesin, 8),
                "ln_gamma_E_N_exact": round(ln_g, 8),
                "transverse_pesin_over_ln_gamma": round(trans_pesin / ln_g, 6),
            },
            "spherical_lyapunov_5x10k_spacelike_max_neg_shape_not_result": {
                "spectrum_mean": [round(x, 8) for x in mean_sph],
                "transverse_mag_sum_N_minus_2": round(sum(abs(x) for x in mean_sph[:-1]), 8),
                "longitudinal_mag": round(abs(mean_sph[-1]), 8),
            },
            "e10_int_null_diagnostic": e10_diag,
            "elapsed_sec": dt_n,
        }
        print(
            f"  [Part 1 E_{N}] sig={inertia['signature']}, geo_esc={geo_esc}/50, "
            f"null_esc(min/max)=({null_min_esc}/50, {null_max_esc}/50), "
            f"trans_pesin={trans_pesin:.6f} vs ln_gamma={ln_g:.6f} ({trans_pesin/ln_g:.4f}x) ({dt_n}s)",
            flush=True,
        )

    return {"elapsed_sec": round(time.perf_counter() - t_start, 3), "ladder": part1_res}


# ---------------------------------------------------------------------------
# Part 2: E_{10} 1M-bounce Kontoyiannis scaling & Kasner cusp-excursion tail
# ---------------------------------------------------------------------------

def fixed_window_kontoyiannis(seq_bytes, T, eval_start, eval_end, n_samples=1000):
    """Kontoyiannis match-length estimator on fixed preceding window seq[i - T : i]."""
    step = max(1, (eval_end - eval_start) // n_samples)
    lengths = []
    n_tot = len(seq_bytes)
    for i in range(eval_start, eval_end, step):
        win_start = i - T
        pos = win_start
        L = 1
        while i + L <= n_tot:
            p = seq_bytes.find(seq_bytes[i : i + L], pos, i + L - 1)
            if p == -1:
                break
            pos = p
            while i + L < n_tot and seq_bytes[pos + L] == seq_bytes[i + L]:
                L += 1
            L += 1
            pos += 1
        lengths.append(L)
    mean_L = sum(lengths) / len(lengths)
    ln_T = math.log(T)
    h_ratio_of_means = ln_T / mean_L
    h_mean_of_ratios = sum(ln_T / L for L in lengths) / len(lengths)
    return h_ratio_of_means, h_mean_of_ratios, mean_L, len(lengths)


def ols_linear(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    sse = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    return intercept, slope, sse


def fit_power_offset(Ts, hs):
    """Fit h(T) = h_inf + c / T^a by scanning a in [0.05, 1.50] and refining."""
    best = None
    for k in range(5, 151):
        a = k * 0.01
        xs = [T ** (-a) for T in Ts]
        h_inf, c, sse = ols_linear(xs, hs)
        if best is None or sse < best[0]:
            best = (sse, a, h_inf, c)
    _, a0, _, _ = best
    # Fine grid +-0.01
    for j in range(-100, 101):
        a = max(0.01, a0 + j * 0.0001)
        xs = [T ** (-a) for T in Ts]
        h_inf, c, sse = ols_linear(xs, hs)
        if sse < best[0]:
            best = (sse, a, h_inf, c)
    sse, a, h_inf, c = best
    return {"h_inf": round(h_inf, 8), "c": round(c, 8), "alpha": round(a, 5), "rmse": round(math.sqrt(sse / len(Ts)), 8)}


def epoch_tail_stats(epochs):
    """Compute summary, survival probabilities, and tail power-law fit on epoch lengths."""
    base = dist_summary(epochs)
    n = len(epochs)
    thresholds = [10, 20, 40, 60, 80, 100, 150, 200, 300, 500]
    surv = {}
    for k in thresholds:
        cnt = sum(1 for x in epochs if x >= k)
        surv[str(k)] = round(cnt / n, 6) if n > 0 else 0.0

    # Tail power-law fit P(tau >= k) ~ k^{-alpha} for k >= k_min where count >= 10
    # Use unique sorted integer values in upper 20% or >= median
    s = sorted(epochs)
    k_min = max(10, int(s[int(0.75 * n)]))
    pts_x, pts_y = [], []
    unique_k = sorted(set(x for x in s if x >= k_min))
    for k in unique_k:
        cnt = sum(1 for x in s if x >= k)
        if cnt >= 5:
            pts_x.append(math.log(k))
            pts_y.append(math.log(cnt / n))
    ols_alpha = None
    if len(pts_x) >= 3:
        _, slope, _ = ols_linear(pts_x, pts_y)
        ols_alpha = round(-slope, 4)

    # Hill MLE above k_min: alpha = 1 / mean(ln(tau / (k_min - 0.5)))
    tail_vals = [x for x in epochs if x >= k_min]
    hill_alpha = None
    if len(tail_vals) >= 10:
        denom = sum(math.log(x / (k_min - 0.5)) for x in tail_vals) / len(tail_vals)
        if denom > 0:
            hill_alpha = round(1.0 / denom, 4)

    base["survival_P_ge_k"] = surv
    base["tail_k_min"] = k_min
    base["tail_count_ge_k_min"] = len(tail_vals)
    base["tail_ols_alpha_shape_not_result"] = ols_alpha
    base["tail_hill_alpha_shape_not_result"] = hill_alpha
    return base


def run_part2(ln_gamma_e10):
    t_start = time.perf_counter()
    C10 = stack.C10
    adj10 = build_adj10(C10)
    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)
    w9 = tuple(int(-Cinv[r][8]) for r in range(10))

    # 1. Generate 1,050,000-bounce E_10 min_idx trajectory
    B_long = 1050000
    t_b = time.perf_counter()
    v_init = random_outward_walk(C10, adj10, w9, B_long, 155201)
    res_long = billiard_reduce(C10, adj10, v_init, strategy="min_idx", max_steps=B_long + 100, track_swaps=False)
    assert res_long["v0"] == w9 and res_long["bounces"] == B_long
    lam_long = (math.log(v_init[9]) - math.log(w9[9])) / B_long
    seq_long = res_long["seq"]
    dt_long = round(time.perf_counter() - t_b, 3)
    seq_bytes = bytes([x - 1 for x in seq_long])

    # 2. 5 independent 100,000-bounce min_idx trajectories for error bars
    ind_lams = []
    ind_kontos = []
    for k in range(5):
        vi = random_outward_walk(C10, adj10, w9, 100000, 155211 + k)
        ri = billiard_reduce(C10, adj10, vi, strategy="min_idx", max_steps=100100, track_swaps=False)
        assert ri["v0"] == w9 and ri["bounces"] == 100000
        ind_lams.append((math.log(vi[9]) - math.log(w9[9])) / 100000.0)
        bi = bytes([x - 1 for x in ri["seq"]])
        rk_i, _, _ = kontoyiannis_entropy_rate(bi, n_samples=600)
        ind_kontos.append(rk_i)

    # 3. Kontoyiannis scaling at T = 20k, 50k, 100k, 250k, 500k, 1M
    Ts = [20000, 50000, 100000, 250000, 500000, 1000000]
    scaling = []
    t_k = time.perf_counter()
    for T in Ts:
        hw_r, hw_m, mean_Lw, ns_w = fixed_window_kontoyiannis(seq_bytes, T, 1000000, 1049500, n_samples=1000)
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

    # Fits on fixed-window h_kont(T)
    inv_ln_Ts = [1.0 / math.log(r["T"]) for r in scaling]
    hw_vals = [r["h_kont_fixed_window"] for r in scaling]
    he_vals = [r["h_kont_expanding_prefix"] for r in scaling]
    h_inf_log_w, c_log_w, sse_log_w = ols_linear(inv_ln_Ts, hw_vals)
    h_inf_log_e, c_log_e, sse_log_e = ols_linear(inv_ln_Ts, he_vals)
    pow_fit_w = fit_power_offset(Ts, hw_vals)
    pow_fit_e = fit_power_offset(Ts, he_vals)

    # 4. Kasner / E_9 cusp-excursion epoch distribution across 3 dynamics:
    # (a) 1.05M min_idx
    _, int_ep_min = kasner_epochs(seq_long)
    ep_stats_min = epoch_tail_stats(int_ep_min)

    # (b) 100k max_neg
    vi_m = random_outward_walk(C10, adj10, w9, 100000, 155230)
    ri_m = billiard_reduce(C10, adj10, vi_m, strategy="max_pair", max_steps=100100, track_swaps=False)
    _, int_ep_mneg = kasner_epochs(ri_m["seq"])
    ep_stats_mneg = epoch_tail_stats(int_ep_mneg)

    # (c) 100k true H^9 geodesic billiard (5 trajectories x 20,000 bounces)
    w_all = [[-float(Cinv[r][c]) for r in range(10)] for c in range(10)]
    x0_g = [sum(w_all[c][r] for c in range(9)) for r in range(10)]
    nx_g = math.sqrt(-form_N(C10, x0_g, x0_g))
    x0_g = [z / nx_g for z in x0_g]
    rng_g = random.Random(155240)
    geo_epochs = []
    geo_wall_counts = [0] * 10
    for _ in range(5):
        g = [rng_g.gauss(0.0, 1.0) for _ in range(10)]
        gx = form_N(C10, g, x0_g)
        g = [g[k] + gx * x0_g[k] for k in range(10)]
        ng = math.sqrt(form_N(C10, g, g))
        v0_g = [z / ng for z in g]
        ok_g, st_g, seq_g = run_geodesic_billiard(C10, x0_g, v0_g, max_steps=20000)
        assert not ok_g and st_g == 20000
        for s in seq_g:
            geo_wall_counts[s - 1] += 1
        _, ep_g = kasner_epochs(seq_g)
        geo_epochs.extend(ep_g)
    ep_stats_geo = epoch_tail_stats(geo_epochs)

    print(
        f"  [Part 2 1.05M min_idx ({dt_long}s, konto {dt_k}s)] lam={lam_long:.8f}, "
        f"h_win(20k->1M)=({hw_vals[0]:.6f}->{hw_vals[-1]:.6f}), fit_log_inf={h_inf_log_w:.6f}, "
        f"ep_max(min_idx/max_neg/geo)=({ep_stats_min['max']}/{ep_stats_mneg['max']}/{ep_stats_geo['max']})",
        flush=True,
    )

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "long_1050k_min_idx_shape_not_result": {
            "bounces": B_long,
            "generation_and_reduce_sec": dt_long,
            "lambda_billiard": round(lam_long, 8),
            "eight_times_lambda": round(8.0 * lam_long, 8),
            "ln_gamma_E10": round(ln_gamma_e10, 8),
        },
        "five_independent_100k_min_idx_shape_not_result": {
            "lambda_mean": round(sum(ind_lams) / 5.0, 8),
            "lambda_std": round(math.sqrt(sum((x - sum(ind_lams) / 5.0) ** 2 for x in ind_lams) / 5.0), 8),
            "h_kont_100k_mean": round(sum(ind_kontos) / 5.0, 8),
            "h_kont_100k_std": round(math.sqrt(sum((x - sum(ind_kontos) / 5.0) ** 2 for x in ind_kontos) / 5.0), 8),
        },
        "kontoyiannis_scaling_shape_not_result": {
            "compute_sec": dt_k,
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
        "kasner_epoch_return_distribution_shape_not_result": {
            "min_idx_1050k": ep_stats_min,
            "max_neg_100k": ep_stats_mneg,
            "geodesic_H9_5x20k": ep_stats_geo,
            "geodesic_H9_wall_pcts": [round(100.0 * c / 100000.0, 3) for c in geo_wall_counts],
        },
        "sample_seq_for_part3": seq_long[:25000],
    }


# ---------------------------------------------------------------------------
# Part 3: E_{10} hyperbolic Weyl words: ln(mu)/|w| vs lambda_billiard & Lehmer
# ---------------------------------------------------------------------------

def poly_div_linear(p, r):
    q = []
    rem = 0
    for c in p:
        val = c + rem * r
        q.append(val)
        rem = val
    return q[:-1] if rem == 0 else None


def exact_spectral_radius_e10(M):
    """Exact spectral radius mu(M) >= 1 via exact integer characteristic polynomial
    and 80-bit bisection (returns 1.0 if elliptic/parabolic).
    """
    cp = charpoly_int_fast(M)
    p = list(cp)
    for r in (1, -1):
        while True:
            q = poly_div_linear(p, r)
            if q is None:
                break
            p = q
    for sign in (1, -1):
        ps = p if sign == 1 else [((-1) ** k) * c for k, c in enumerate(p)]
        prev = ps[0]
        for m in range(1, 500):
            t = m / 500.0
            val = 0.0
            for c in reversed(ps):
                val = val * t + c
            if (prev > 0 and val <= 0) or (prev < 0 and val >= 0) or val == 0.0:
                t0 = find_smallest_positive_root_exact_80bit(ps, iters=80)
                return float(F(1) / t0), sign, cp
            prev = val
    return 1.0, 1, cp


def run_part3(seq_1based, lam_billiard):
    t_start = time.perf_counter()
    C10 = stack.C10
    Cinv, _ = invert_matrix_exact(C10)
    w9 = [int(-Cinv[r][8]) for r in range(10)]

    # Generator matrices S[0..9]
    S = []
    for i in range(10):
        M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
        for c in range(10):
            M[i][c] -= C10[i][c]
        S.append(M)

    def word_matrix(word):
        M = [[1 if r == c else 0 for c in range(10)] for r in range(10)]
        for idx in word:
            si = S[idx]
            M[idx] = [sum(si[idx][k] * M[k][c] for k in range(10)) for c in range(10)]
        return M

    # 1. Coxeter element W_10 (|w| = 10, mu = lambda_Lehmer) & its own Klein-chart Jacobian
    w_cox = list(range(10))
    mu_lehmer, sgn_cox, cp_cox = exact_spectral_radius_e10(word_matrix(w_cox))
    rate_lehmer = math.log(mu_lehmer) / 10.0

    # Verify Klein-chart spectrum on W_10^{+m} (outward) and W_10^{-m} (inward, m = 1000 -> 10k steps)
    m_rep = 1000
    seq_cox_out = list(range(1, 11)) * m_rep
    cur = list(w9)
    p = [sum(C10[i][j] * cur[j] for j in range(10)) for i in range(10)]
    for sym in seq_cox_out:
        i = sym - 1
        c = p[i]
        cur[i] -= c
        p[i] = -c
        for j in range(10):
            if j != i and C10[j][i] != 0:
                p[j] -= c * C10[j][i]
        assert cur[9] > 0
    v_cox_far = tuple(cur)
    seq_cox_in = list(reversed(seq_cox_out))

    spec_cox_out = lyapunov_klein_N(C10, w9, seq_cox_out, qr_interval=10)
    spec_cox_in = lyapunov_klein_N(C10, v_cox_far, seq_cox_in, qr_interval=10)

    # 2. Verify all 10 proper 9-node parabolic Coxeter elements & random |w|=2..9 words have mu == 1
    parabolic_9_all_mu1 = True
    for omitted in range(10):
        w9_sub = [i for i in range(10) if i != omitted]
        mu_sub, _, _ = exact_spectral_radius_e10(word_matrix(w9_sub))
        if abs(mu_sub - 1.0) > 1e-12:
            parabolic_9_all_mu1 = False

    rng = random.Random(75520)
    short_2_to_9_all_mu1 = True
    for L in range(2, 10):
        for _ in range(100):
            w = [rng.randrange(10)]
            while len(w) < L:
                nxt = rng.randrange(10)
                if nxt != w[-1]:
                    w.append(nxt)
            mu_s, _, _ = exact_spectral_radius_e10(word_matrix(w))
            if abs(mu_s - 1.0) > 1e-12:
                short_2_to_9_all_mu1 = False

    # 3. Random & systematic words of lengths 10..14 using all 10 generators
    words_10_to_14 = {}
    for L in range(10, 15):
        rates = []
        mus = []
        n_trials = 500
        for _ in range(n_trials):
            w = list(range(10)) + [rng.randrange(10) for _ in range(L - 10)]
            rng.shuffle(w)
            for k in range(1, L):
                while w[k] == w[k - 1]:
                    w[k] = rng.randrange(10)
            if len(set(w)) < 10:
                continue
            mu_w, _, _ = exact_spectral_radius_e10(word_matrix(w))
            if mu_w > 1.0 + 1e-9:
                mus.append(mu_w)
                rates.append(math.log(mu_w) / L)
        words_10_to_14[f"len_{L}"] = {
            "length": L,
            "trials": n_trials,
            "hyperbolic_count": len(rates),
            "min_mu": round(min(mus), 8) if mus else None,
            "max_mu": round(max(mus), 8) if mus else None,
            "min_rate_ln_mu_over_len": round(min(rates), 8) if rates else None,
            "mean_rate_ln_mu_over_len": round(sum(rates) / len(rates), 8) if rates else None,
            "max_rate_ln_mu_over_len": round(max(rates), 8) if rates else None,
        }

    # Systematic s_i * W_10 (len 11) and s_i s_j * W_10 (len 12)
    sys_11_hyp = 0
    for i in range(10):
        w = [i] + list(range(10))
        if w[0] != w[1]:
            mu_w, _, _ = exact_spectral_radius_e10(word_matrix(w))
            if mu_w > 1.0 + 1e-9:
                sys_11_hyp += 1
    sys_12_rates = []
    for i in range(10):
        for j in range(10):
            if i == j or j == 0:
                continue
            w = [i, j] + list(range(10))
            mu_w, _, _ = exact_spectral_radius_e10(word_matrix(w))
            if mu_w > 1.0 + 1e-9:
                sys_12_rates.append(math.log(mu_w) / 12.0)

    # 4. Observed subwords along the E_10 min_idx billiard trajectory
    seq0 = [s - 1 for s in seq_1based]
    s10_pos = [idx for idx, x in enumerate(seq0) if x == 9]

    def eval_subword_list(word_list):
        hyp_rates = []
        hyp_lens = []
        for w in word_list:
            mu_w, _, _ = exact_spectral_radius_e10(word_matrix(w))
            if mu_w > 1.0 + 1e-9:
                hyp_rates.append(math.log(mu_w) / len(w))
                hyp_lens.append(len(w))
        return {
            "tested": len(word_list),
            "hyperbolic_count": len(hyp_rates),
            "mean_len": round(sum(hyp_lens) / len(hyp_lens), 2) if hyp_lens else None,
            "min_rate": round(min(hyp_rates), 8) if hyp_rates else None,
            "mean_rate": round(sum(hyp_rates) / len(hyp_rates), 8) if hyp_rates else None,
            "max_rate": round(max(hyp_rates), 8) if hyp_rates else None,
            "ratio_mean_to_lambda_billiard": round((sum(hyp_rates) / len(hyp_rates)) / lam_billiard, 6) if hyp_rates else None,
            "ratio_mean_to_2lambda_billiard": round((sum(hyp_rates) / len(hyp_rates)) / (2.0 * lam_billiard), 6) if hyp_rates else None,
        }

    one_ep_words = [seq0[a:b] for a, b in zip(s10_pos[5:105], s10_pos[6:106])]
    two_ep_words = [seq0[a:b] for a, b in zip(s10_pos[5:105], s10_pos[7:107])]
    obs_one_ep = eval_subword_list(one_ep_words)
    obs_two_ep = eval_subword_list(two_ep_words)

    sliding_obs = {}
    for wlen in (10, 20, 40, 70, 100):
        wins = [seq0[1000 + k * 150 : 1000 + k * 150 + wlen] for k in range(100)]
        sliding_obs[f"win_{wlen}"] = eval_subword_list(wins)

    print(
        f"  [Part 3 Weyl words] Lehmer rate={rate_lehmer:.8f} vs lam_b={lam_billiard:.8f} "
        f"(+{100*(rate_lehmer/lam_billiard - 1):.3f}%), "
        f"W10_in=[{spec_cox_in[0]:.6f}, {spec_cox_in[1]:.6f}..{spec_cox_in[-1]:.6f}], "
        f"1ep_obs={obs_one_ep['hyperbolic_count']}/{obs_one_ep['tested']} mean={obs_one_ep['mean_rate']}",
        flush=True,
    )

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "W10_coxeter_element": {
            "word_length": 10,
            "charpoly_desc": cp_cox,
            "mu_lehmer": round(mu_lehmer, 10),
            "ln_mu_over_10": round(rate_lehmer, 10),
            "two_ln_mu_over_10": round(2.0 * rate_lehmer, 10),
            "lambda_billiard": round(lam_billiard, 10),
            "two_lambda_billiard": round(2.0 * lam_billiard, 10),
            "pct_diff_lehmer_rate_vs_lambda_billiard": round(100.0 * (rate_lehmer - lam_billiard) / lam_billiard, 4),
            "klein9_spectrum_W10_outward_1000_iters_shape_not_result": [round(x, 8) for x in spec_cox_out],
            "klein9_spectrum_W10_inward_1000_iters_shape_not_result": [round(x, 8) for x in spec_cox_in],
        },
        "short_words_2_to_9": {
            "all_10_proper_9node_coxeter_mu_eq_1": parabolic_9_all_mu1,
            "random_800_words_len_2_to_9_all_mu_eq_1": short_2_to_9_all_mu1,
        },
        "random_words_10_to_14_all_10_gens": words_10_to_14,
        "systematic_si_W10_len11_hyp_count": sys_11_hyp,
        "systematic_sisj_W10_len12": {
            "hyperbolic_count": len(sys_12_rates),
            "min_rate": round(min(sys_12_rates), 8) if sys_12_rates else None,
            "max_rate": round(max(sys_12_rates), 8) if sys_12_rates else None,
        },
        "observed_min_idx_subwords": {
            "single_epoch_s10_to_s10": obs_one_ep,
            "two_epoch_s10_to_s10": obs_two_ep,
            "sliding_windows": sliding_obs,
        },
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    with open("<local-path>") as f:
        r1549 = json.load(f)
    ladder_1549 = r1549["part1_poincare_ladder_to_E50"]["ladder"]
    ln_gammas_exact = {N: ladder_1549[f"E{N}"]["ln_gamma_float"] for N in range(10, 15)}

    print("[Run 1552] Part 1: E_10..E_14 Exact Signatures, Escape vs Eternal Chaos, & Klein Lyapunov...", flush=True)
    part1 = run_part1(ln_gammas_exact)

    print("[Run 1552] Part 2: E_10 1.05M-Bounce Kontoyiannis Scaling & Kasner Return Tail...", flush=True)
    part2 = run_part2(ln_gammas_exact[10])
    sample_seq = part2.pop("sample_seq_for_part3")
    lam_b = part2["long_1050k_min_idx_shape_not_result"]["lambda_billiard"]

    print("[Run 1552] Part 3: E_10 Hyperbolic Weyl Words vs lambda_billiard & Lehmer...", flush=True)
    part3 = run_part3(sample_seq, lam_b)

    elapsed = round(time.perf_counter() - t0, 3)
    results = {
        "meta": {
            "run": 1552,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
        },
        "part1_e10_to_e14_signatures_escape_lyapunov_shape_not_result": part1,
        "part2_e10_1m_kontoyiannis_kasner_tail_shape_not_result": part2,
        "part3_e10_hyperbolic_weyl_words_shape_not_result": part3,
    }

    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"\n[Run 1552] Finished in {elapsed}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
