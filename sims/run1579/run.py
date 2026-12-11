"""Run 1579 (Wave 23A, Pre-Registered Trial #7):
Phase 2: Gravity - Geodesic Deviation, Billiard Tidal Shear, Kasner Exponents & Scattering Delay.

Clean crystal only: tower/e8.py, tower/stack.py, tower/wires.py, plus H^9 billiard helpers
matching sims/run1555/run.py.
Pure Python 3.9 stdlib only (int, Fraction, math, random, json).
Zero long dashes anywhere. Zero comparisons with measured physical values.
"""
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, wires  # noqa: E402
from sims.run1552.run import invert_matrix_exact  # noqa: E402
from sims.run1555.run import build_sparse_nbrs, form10_sparse, init_perp_basis_c10  # noqa: E402


# ---------------------------------------------------------------------------
# General exact E10 matrix, web-coordinate, and polynomial helpers
# ---------------------------------------------------------------------------

C10 = stack.C10
F10_INDICES = (1, 2, 4, 6, 8)   # 0-based; Bourbaki {2, 3, 5, 7, 9}
G10_INDICES = (0, 3, 5, 7, 9)   # 0-based; Bourbaki {1, 4, 6, 8, 10}


def pair10_exact(u, v):
    return sum(u[i] * C10[i][j] * v[j] for i in range(10) for j in range(10))


def mirror_node10_exact(idx, v):
    c = sum(C10[idx][k] * v[k] for k in range(10))
    return tuple(v[k] - (c if k == idx else 0) for k in range(10))


def mirror_root10_exact(r_nodes, v_nodes):
    c = pair10_exact(v_nodes, r_nodes)
    return tuple(a - c * b for a, b in zip(v_nodes, r_nodes))


def apply_D10_exact(v):
    cur = v
    for idx in F10_INDICES:
        cur = mirror_node10_exact(idx, cur)
    for idx in G10_INDICES:
        cur = mirror_node10_exact(idx, cur)
    return cur


def apply_D10_inv_exact(v):
    cur = v
    for idx in G10_INDICES:
        cur = mirror_node10_exact(idx, cur)
    for idx in F10_INDICES:
        cur = mirror_node10_exact(idx, cur)
    return cur


def mat_mul_exact(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec_exact(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A)))


def mat_pow_exact(M, p):
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in M]
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul_exact(res, base)
        base = mat_mul_exact(base, base)
        e >>= 1
    return res


def mat_of_fn10(fn):
    cols = [fn(tuple(1 if i == j else 0 for i in range(10))) for j in range(10)]
    return [[cols[j][i] for j in range(10)] for i in range(10)]


def to_web(v):
    L = v[9]
    f = v[8] - v[9]
    x = tuple(v[i] - v[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def from_web(x, L, f):
    c8 = L + f
    return tuple(x[i] + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)


def h_e8_exact(x):
    sq = e8.pair(x, x)
    assert sq % 2 == 0
    return sq // 2


def stack_shift_web(s_vec, y):
    x, L, f = y
    hs = h_e8_exact(s_vec)
    return (tuple(a + L * b for a, b in zip(x, s_vec)), L, f + e8.pair(x, s_vec) + L * hs)


def place10_web(x):
    return (tuple(x), 1, h_e8_exact(x) - 1)


def charpoly_faddeev(A):
    n = len(A)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    M = [[0] * n for _ in range(n)]
    coeffs = [1]
    for k in range(1, n + 1):
        if k == 1:
            M = I
        else:
            M = [[AM_prev[i][j] + coeffs[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM_prev = mat_mul_exact(A, M)
        tr = sum(AM_prev[i][i] for i in range(n))
        assert tr % k == 0
        coeffs.append(-(tr // k))
    return coeffs


def fit_loglog_slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    slope = num / den if den > 0 else 0.0
    intercept = my - slope * mx
    return slope, math.exp(intercept)


def find_lehmer_root_highprec():
    # Lehmer polynomial t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1 = 0
    # Solve in Fraction bisection for 100 bits of precision, return Fraction and float
    coeffs = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

    def peval(t):
        acc = F(0)
        for c in coeffs:
            acc = acc * t + c
        return acc

    lo, hi = F(11, 10), F(13, 10)
    assert peval(lo) < 0 < peval(hi)
    for _ in range(100):
        mid = (lo + hi) / 2
        if peval(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ---------------------------------------------------------------------------
# Part (7a): Bare D_{10} geodesic deviation (0 extra operator)
# ---------------------------------------------------------------------------

def run_part_7a(M_D10, Cinv):
    print("\n=== PART (7a): Bare D_10 Geodesic Deviation (0 extra operator) ===")
    # Verify D10 preserves C10 identically
    for i in range(10):
        ei = tuple(1 if k == i else 0 for k in range(10))
        for j in range(10):
            ej = tuple(1 if k == j else 0 for k in range(10))
            assert pair10_exact(mat_vec_exact(M_D10, ei), mat_vec_exact(M_D10, ej)) == C10[i][j]

    # Fundamental coweights w_k = column k of (-C10^{-1})
    w = [tuple(-Cinv[r][c] for r in range(10)) for c in range(10)]
    w9 = tuple(int(z) for z in w[8])
    w10 = tuple(int(z) for z in w[9])
    assert w9 == stack.NEGVEC
    assert w10 == stack.DELTA10

    r0 = e8.node(0)
    # Construct pairs
    pairs_spec = [
        ("K10_w9_vs_w9+w10", w9, tuple(a + b for a, b in zip(w9, w10))),
        ("K10_w9_vs_w9+2w10", w9, tuple(a + 2 * b for a, b in zip(w9, w10))),
        ("K10_w9+w10_vs_w9+2w10", tuple(a + b for a, b in zip(w9, w10)), tuple(a + 2 * b for a, b in zip(w9, w10))),
        ("K10_w9_vs_Tr0(w9)", w9, from_web(*stack_shift_web(r0, to_web(w9)))),
    ]
    # Rational perturbation pairs: w9 vs w9 + eps * delta_v
    delta_vecs = [
        ("e8_root", from_web(r0, 0, 0)),
        ("w10_frame", w10),
        ("null_r0_1_1", from_web(r0, 1, 1)),
    ]
    for eps_den in (100, 1000):
        eps = F(1, eps_den)
        for dname, dv in delta_vecs:
            v2 = tuple(F(w9[k]) + eps * F(dv[k]) for k in range(10))
            pairs_spec.append((f"pert_{dname}_eps_1_{eps_den}", tuple(F(z) for z in w9), v2))

    lam_lehmer = float(find_lehmer_root_highprec())
    results_7a = []

    for name, v1_0, v2_0 in pairs_spec:
        M1_sq_0 = -pair10_exact(v1_0, v1_0)
        M2_sq_0 = -pair10_exact(v2_0, v2_0)
        B12_0 = -pair10_exact(v1_0, v2_0)
        assert M1_sq_0 > 0 and M2_sq_0 > 0 and B12_0 > 0
        cosh2_0 = F(B12_0 * B12_0, M1_sq_0 * M2_sq_0)

        v1 = v1_0
        v2 = v2_0
        max_M1_err = F(0)
        max_M2_err = F(0)
        max_cosh2_err = F(0)
        sep_sq_series = []
        clock_ratio_series = []

        for t in range(61):
            M1_sq = -pair10_exact(v1, v1)
            M2_sq = -pair10_exact(v2, v2)
            B12 = -pair10_exact(v1, v2)
            cosh2 = F(B12 * B12, M1_sq * M2_sq)
            max_M1_err = max(max_M1_err, abs(M1_sq - M1_sq_0))
            max_M2_err = max(max_M2_err, abs(M2_sq - M2_sq_0))
            max_cosh2_err = max(max_cosh2_err, abs(cosh2 - cosh2_0))

            x1, L1, f1 = to_web(v1)
            x2, L2, f2 = to_web(v2)
            dx = tuple(F(x1[i], L1) - F(x2[i], L2) for i in range(8))
            sep_sq = e8.pair(dx, dx)
            clk_rat = F(L1 + f1, L2 + f2)
            sep_sq_series.append(sep_sq)
            clock_ratio_series.append(clk_rat)

            if t < 60:
                v1 = mat_vec_exact(M_D10, v1)
                v2 = mat_vec_exact(M_D10, v2)

        assert max_M1_err == 0 and max_M2_err == 0 and max_cosh2_err == 0
        # Fit decay rate of |x1/L1 - x2/L2| over t = 20..60
        sep_floats = [math.sqrt(float(s)) for s in sep_sq_series]
        # Decay ratio per tick from t=20 to t=60
        decay_rate = (math.log(sep_floats[20]) - math.log(sep_floats[60])) / 40.0 if sep_floats[60] > 0 else 0.0
        dH9_val = math.acosh(math.sqrt(float(cosh2_0))) if cosh2_0 >= 1 else 0.0

        rec = {
            "name": name,
            "M1_sq": str(M1_sq_0),
            "M2_sq": str(M2_sq_0),
            "cosh2_dH9_exact": str(cosh2_0),
            "dH9_approx": round(dH9_val, 12),
            "max_M1_sq_err_exact": str(max_M1_err),
            "max_M2_sq_err_exact": str(max_M2_err),
            "max_cosh2_err_exact": str(max_cosh2_err),
            "coord_sep_t0": round(sep_floats[0], 10),
            "coord_sep_t30": round(sep_floats[30], 12),
            "coord_sep_t60": sep_floats[60],
            "coord_sep_decay_rate_20_60": round(decay_rate, 8),
            "ln_lambda_lehmer": round(math.log(lam_lehmer), 8),
            "clock_ratio_t0": round(float(clock_ratio_series[0]), 10),
            "clock_ratio_t30": round(float(clock_ratio_series[30]), 12),
            "clock_ratio_t60": round(float(clock_ratio_series[60]), 12),
            "clock_ratio_t60_exact": str(clock_ratio_series[60]) if len(str(clock_ratio_series[60])) < 80 else "long_fraction",
        }
        results_7a.append(rec)
        print(
            f"  {name:28s}: cosh2_err={max_cosh2_err}, dH9={dH9_val:.6f}, "
            f"|dx/L|(0)->(60)={sep_floats[0]:.4g}->{sep_floats[60]:.3e} (rate={decay_rate:.5f}), "
            f"clk(0)->(60)={float(clock_ratio_series[0]):.6f}->{float(clock_ratio_series[60]):.8f}"
        )

    return {
        "isometry_verified_exact": True,
        "pairs": results_7a,
    }


# ---------------------------------------------------------------------------
# Part (7b): Chamber-folded W(E_10) H^9 billiard tidal shear & deflection
# ---------------------------------------------------------------------------

def dist_h9_exact_pairs(x1, x2, nbrs):
    """Cancellation-free hyperbolic distance between x1, x2 in H^9."""
    dx = [x1[k] - x2[k] for k in range(10)]
    dx2 = form10_sparse(dx, dx, nbrs)
    return 2.0 * math.asinh(0.5 * math.sqrt(max(0.0, dx2)))


def parallel_transport_h9(x1, x2, v1, nbrs):
    """Exact cancellation-free parallel transport of v1 from x1 to x2 along H^9 geodesic."""
    mu = -form10_sparse(x1, x2, nbrs)
    vx2 = form10_sparse(v1, x2, nbrs)
    coef = vx2 / (1.0 + mu)
    return [v1[k] + coef * (x1[k] + x2[k]) for k in range(10)]


def angle_spacelike(u, w, nbrs):
    """Cancellation-free angle between unit spacelike vectors in H^9 tangent space."""
    du = [u[k] - w[k] for k in range(10)]
    du2 = form10_sparse(du, du, nbrs)
    val = 0.5 * math.sqrt(max(0.0, du2))
    return 2.0 * math.asin(min(1.0, val))


def reorthonorm_h9(x, v, nbrs):
    xx = -form10_sparse(x, x, nbrs)
    sx = 1.0 / math.sqrt(xx)
    x = [z * sx for z in x]
    xv = form10_sparse(x, v, nbrs)
    v = [v[k] + xv * x[k] for k in range(10)]
    sv = 1.0 / math.sqrt(form10_sparse(v, v, nbrs))
    v = [z * sv for z in v]
    return x, v


def next_wall_hit(x, v, nbrs):
    best_i = -1
    best_t = 1.0
    for i in range(10):
        nb = nbrs[i]
        s_x = 2.0 * x[i]
        s_v = 2.0 * v[i]
        for j in nb:
            s_x -= x[j]
            s_v -= v[j]
        if s_v > 1e-15 and s_x + s_v > 1e-13:
            t_i = -s_x / s_v
            if t_i < 0.0:
                t_i = 0.0
            if t_i < best_t:
                best_t = t_i
                best_i = i
    assert best_i != -1
    l_k = 0.5 * math.log((1.0 + best_t) / (1.0 - best_t)) if best_t < 0.999999 else math.atanh(best_t)
    return best_i, best_t, l_k


def step_billiard_to_L(x, v, nbrs, target_dl, word_out):
    """Advance (x, v) inside K_10 by exact proper hyperbolic length target_dl."""
    rem = target_dl
    bounces = 0
    while rem > 1e-14:
        best_i, best_t, l_hit = next_wall_hit(x, v, nbrs)
        if l_hit >= rem:
            ch = math.cosh(rem)
            sh = math.sinh(rem)
            x_new = [ch * x[k] + sh * v[k] for k in range(10)]
            v_new = [sh * x[k] + ch * v[k] for k in range(10)]
            x, v = reorthonorm_h9(x_new, v_new, nbrs)
            rem = 0.0
        else:
            ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
            sh = best_t * ch
            x_new = [ch * x[k] + sh * v[k] for k in range(10)]
            v_new = [sh * x[k] + ch * v[k] for k in range(10)]
            c = 2.0 * v_new[best_i] - sum(v_new[j] for j in nbrs[best_i])
            v_new[best_i] -= c
            x, v = x_new, v_new
            word_out.append(best_i)
            bounces += 1
            if bounces % 20 == 0:
                x, v = reorthonorm_h9(x, v, nbrs)
            rem -= l_hit
    x, v = reorthonorm_h9(x, v, nbrs)
    return x, v


def apply_word_vec(word, v, nbrs, reverse=False):
    cur = list(v)
    it = reversed(word) if reverse else word
    for idx in it:
        c = 2.0 * cur[idx] - sum(cur[j] for j in nbrs[idx])
        cur[idx] -= c
    return cur


def run_part_7b(Cinv):
    print("\n=== PART (7b): Chamber-Folded K_10 H^9 Billiard Tidal Shear & Deflection ===")
    nbrs = build_sparse_nbrs(C10)
    # Interior point of K10: sum of all 10 fundamental coweights w_0..w_9 (all pairings = -1 < 0)
    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10))
    m_x0 = -form10_sparse(x0_int, x0_int, nbrs)
    assert m_x0 > 0
    nx0 = math.sqrt(float(m_x0))
    x0_f = [float(z) / nx0 for z in x0_int]
    # Check strictly interior
    px0 = [2.0 * x0_f[i] - sum(x0_f[j] for j in nbrs[i]) for i in range(10)]
    assert all(p < -0.02 for p in px0), f"x0 not deep enough in K10: {px0}"

    b_values = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2]
    n_seeds = 5
    n_bounces = 500

    # First run 5 reference geodesics for 500 bounces
    ref_runs = []
    for seed_idx in range(n_seeds):
        rng = random.Random(157900 + seed_idx)
        g = [rng.gauss(0.0, 1.0) for _ in range(10)]
        gx = form10_sparse(g, x0_f, nbrs)
        g = [g[k] + gx * x0_f[k] for k in range(10)]
        ng = math.sqrt(form10_sparse(g, g, nbrs))
        v0 = [z / ng for z in g]

        basis8 = init_perp_basis_c10(x0_f, v0, nbrs)
        n_perp = basis8[0]

        # Record 500 bounces of reference ray
        x = list(x0_f)
        v = list(v0)
        seq = []
        l_geos = []
        for step in range(n_bounces):
            best_i, best_t, l_k = next_wall_hit(x, v, nbrs)
            seq.append(best_i)
            l_geos.append(l_k)
            ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
            sh = best_t * ch
            x_new = [ch * x[k] + sh * v[k] for k in range(10)]
            v_new = [sh * x[k] + ch * v[k] for k in range(10)]
            c = 2.0 * v_new[best_i] - sum(v_new[j] for j in nbrs[best_i])
            v_new[best_i] -= c
            x, v = x_new, v_new
            if (step + 1) % 25 == 0 or (step + 1) == n_bounces:
                x, v = reorthonorm_h9(x, v, nbrs)

        ref_runs.append({
            "seed": 157900 + seed_idx,
            "v0": v0,
            "n_perp": n_perp,
            "seq": seq,
            "l_geos": l_geos,
            "L_tot": sum(l_geos),
            "x_end": x,
            "v_end": v,
        })

    by_b = {}
    total_same_word_focus_events = 0
    total_same_word_steps = 0
    total_folded_focus_events = 0

    for b in b_values:
        lam_500_list = []
        lam_lin_list = []
        d_end_list = []
        theta_folded_list = []
        theta_unfolded_list = []
        k_split_list = []
        L_split_list = []
        same_focus_b = 0
        fold_focus_b = 0

        for rinfo in ref_runs:
            x1 = list(x0_f)
            v1 = list(rinfo["v0"])
            n_perp = rinfo["n_perp"]

            chb = math.cosh(b)
            shb = math.sinh(b)
            x2 = [chb * x1[k] + shb * n_perp[k] for k in range(10)]
            v2 = list(v1)
            # Verify x2 is inside K10
            px2 = [2.0 * x2[i] - sum(x2[j] for j in nbrs[i]) for i in range(10)]
            assert all(p <= 1e-12 for p in px2), f"x2 outside K10 for b={b}: {px2}"

            w1 = []
            w2 = []
            cur_L = 0.0
            prev_d = b
            k_split_step_lag = None
            k_split_true = None
            L_split_true = None
            L_hist = [0.0]
            d_hist = [b]

            for step in range(n_bounces):
                # Advance x1 by exact bounce step
                best_i, best_t, l_hit = next_wall_hit(x1, v1, nbrs)
                ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
                sh = best_t * ch
                x1n = [ch * x1[k] + sh * v1[k] for k in range(10)]
                v1n = [sh * x1[k] + ch * v1[k] for k in range(10)]
                c = 2.0 * v1n[best_i] - sum(v1n[j] for j in nbrs[best_i])
                v1n[best_i] -= c
                x1, v1 = x1n, v1n
                w1.append(best_i)
                if (step + 1) % 25 == 0 or (step + 1) == n_bounces:
                    x1, v1 = reorthonorm_h9(x1, v1, nbrs)

                # Advance x2 by exact same proper length l_hit
                x2, v2 = step_billiard_to_L(x2, v2, nbrs, l_hit, w2)
                cur_L += l_hit

                d_now = dist_h9_exact_pairs(x1, x2, nbrs)
                L_hist.append(cur_L)
                d_hist.append(d_now)

                if k_split_step_lag is None and w1 != w2:
                    k_split_step_lag = step + 1

                m_common = min(len(w1), len(w2))
                same_prefix = (w1[:m_common] == w2[:m_common]) and (abs(len(w1) - len(w2)) <= 1)
                if k_split_true is None and not same_prefix:
                    k_split_true = step + 1
                    L_split_true = cur_L

                if same_prefix:
                    total_same_word_steps += 1
                    if d_now < prev_d - 1e-14:
                        same_focus_b += 1
                        total_same_word_focus_events += 1
                else:
                    if d_now < prev_d - 1e-14:
                        fold_focus_b += 1
                        total_folded_focus_events += 1

                prev_d = d_now

            L_tot = cur_L
            d_end = prev_d
            lam_500 = math.log(d_end / b) / L_tot

            # Linear-regime differential rate (L >= 2.0 while same_prefix and d < 0.05)
            # Eliminates the cosh(L) = 0.5 e^L -> -ln(2)/L initial transient
            lin_end_idx = 0
            max_check = k_split_true - 1 if k_split_true is not None else n_bounces
            for idx_h in range(1, max_check + 1):
                if d_hist[idx_h] < 0.05:
                    lin_end_idx = idx_h
            lin_start_idx = next((idx_h for idx_h in range(1, lin_end_idx) if L_hist[idx_h] >= 2.0), None)
            if lin_start_idx is not None and L_hist[lin_end_idx] - L_hist[lin_start_idx] > 1.0:
                lam_lin = (math.log(d_hist[lin_end_idx]) - math.log(d_hist[lin_start_idx])) / (L_hist[lin_end_idx] - L_hist[lin_start_idx])
            elif lin_end_idx > 0 and L_hist[lin_end_idx] > 0.2:
                lam_lin = math.log(d_hist[lin_end_idx] / b) / L_hist[lin_end_idx]
            else:
                lam_lin = lam_500

            v1_tr = parallel_transport_h9(x1, x2, v1, nbrs)
            theta_folded = angle_spacelike(v1_tr, v2, nbrs)

            # Unfolded velocity comparison: transport unfolded v1_unf, v2_unf back at L_tot
            v1_unf = apply_word_vec(w1, v1, nbrs, reverse=True)
            v2_unf = apply_word_vec(w2, v2, nbrs, reverse=True)
            x1_unf = apply_word_vec(w1, x1, nbrs, reverse=True)
            x2_unf = apply_word_vec(w2, x2, nbrs, reverse=True)
            v1_unf_tr = parallel_transport_h9(x1_unf, x2_unf, v1_unf, nbrs)
            theta_unfolded = angle_spacelike(v1_unf_tr, v2_unf, nbrs)

            lam_500_list.append(lam_500)
            lam_lin_list.append(lam_lin)
            d_end_list.append(d_end)
            theta_folded_list.append(theta_folded)
            theta_unfolded_list.append(theta_unfolded)
            k_split_list.append(k_split_true if k_split_true is not None else n_bounces + 1)
            L_split_list.append(L_split_true if L_split_true is not None else L_tot)

        mean = lambda xs: sum(xs) / len(xs)
        by_b[str(b)] = {
            "b": b,
            "mean_L_500": round(mean([r["L_tot"] for r in ref_runs]), 6),
            "mean_d_500": round(mean(d_end_list), 6),
            "mean_lambda_tidal_500": round(mean(lam_500_list), 6),
            "mean_lambda_tidal_linear_regime": round(mean(lam_lin_list), 6),
            "mean_theta_folded_rad": round(mean(theta_folded_list), 6),
            "mean_theta_unfolded_rad": round(mean(theta_unfolded_list), 6),
            "mean_k_split": round(mean(k_split_list), 2),
            "mean_L_split": round(mean(L_split_list), 6),
            "same_word_focus_events": same_focus_b,
            "post_split_folded_contractions": fold_focus_b,
        }
        r = by_b[str(b)]
        print(
            f"  b={b:6.0e}: lam_lin={r['mean_lambda_tidal_linear_regime']:.5f}, "
            f"lam_500={r['mean_lambda_tidal_500']:.5f}, d_500={r['mean_d_500']:.4f}, "
            f"k_split={r['mean_k_split']:.1f} (L={r['mean_L_split']:.3f}), "
            f"theta_fold={r['mean_theta_folded_rad']:.4f}, theta_unf={r['mean_theta_unfolded_rad']:.2e}, "
            f"same_focus={same_focus_b}"
        )

    # Also check converging initial rays (dx = b n, dv = -alpha n) on single wall bounce vs free flight
    # to confirm walls never add focusing power beyond H^9 curvature -1
    converge_check = []
    r0_ref = ref_runs[0]
    for alpha in (0.5, 1.0, 2.0):
        b0 = 1e-4
        x1 = list(x0_f)
        v1 = list(r0_ref["v0"])
        n_p = r0_ref["n_perp"]
        x2 = [math.cosh(b0) * x1[k] + math.sinh(b0) * n_p[k] for k in range(10)]
        # Tilt v2 inward toward x1 by angle -alpha*b0 in n_p direction (Wait: in tangent space at x2)
        n_at_x2 = [math.sinh(b0) * x1[k] + math.cosh(b0) * n_p[k] for k in range(10)]
        th = -alpha * b0
        v2 = [math.cos(th) * v1[k] + math.sin(th) * n_at_x2[k] for k in range(10)]
        x2, v2 = reorthonorm_h9(x2, v2, nbrs)
        w1, w2 = [], []
        d_hist = [dist_h9_exact_pairs(x1, x2, nbrs)]
        for step in range(150):
            best_i, best_t, l_hit = next_wall_hit(x1, v1, nbrs)
            ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
            sh = best_t * ch
            x1n = [ch * x1[k] + sh * v1[k] for k in range(10)]
            v1n = [sh * x1[k] + ch * v1[k] for k in range(10)]
            v1n[best_i] -= 2.0 * v1n[best_i] - sum(v1n[j] for j in nbrs[best_i])
            x1, v1 = reorthonorm_h9(x1n, v1n, nbrs)
            w1.append(best_i)
            x2, v2 = step_billiard_to_L(x2, v2, nbrs, l_hit, w2)
            d_hist.append(dist_h9_exact_pairs(x1, x2, nbrs))
        # Compare d_end to free H^9 Jacobi solution: d_free(L) = b0 * |cosh(L) - alpha * sinh(L)|
        L_150 = sum(r0_ref["l_geos"][:150])
        d_free = b0 * abs(math.cosh(L_150) - alpha * math.sinh(L_150))
        converge_check.append({
            "alpha_inward": alpha,
            "L_150": round(L_150, 6),
            "d_min": round(min(d_hist), 8),
            "d_150": round(d_hist[-1], 8),
            "d_free_jacobi": round(d_free, 8),
            "same_word_all_150": (w1 == w2),
        })

    return {
        "n_seeds": n_seeds,
        "n_bounces": n_bounces,
        "total_same_word_steps": total_same_word_steps,
        "total_same_word_focus_events": total_same_word_focus_events,
        "total_post_split_folded_contractions": total_folded_focus_events,
        "by_b": by_b,
        "inward_ray_jacobi_check": converge_check,
    }


# ---------------------------------------------------------------------------
# Part (7c): Exact E10 Cartan Kasner Exponents (shape, not a result)
# ---------------------------------------------------------------------------

def build_dewitt_map_exact():
    """Construct exact rational 10x10 matrix Phi: E10 node coeffs -> D=11 DeWitt coords (beta^1..beta^10)
    with G_{AB} = delta_{AB} - 1, verifying Phi^T G Phi == C10 identically in Fraction arithmetic.
    """
    # Bourbaki 0-based node mapping:
    # 0 (node 1) -> e2 - e1
    # 2 (node 3) -> e3 - e2
    # 3 (node 4, hub) -> e4 - e3
    # 4..9 (nodes 5..10) -> e5 - e4 .. e10 - e9
    # 1 (node 2, electric wall) -> u10 = (2/3, 2/3, 2/3, -1/3, ..., -1/3)
    cols = []
    for idx in range(10):
        col = [F(0)] * 10
        if idx == 0:
            col[0], col[1] = F(-1), F(1)
        elif idx == 1:
            for a in range(10):
                col[a] = F(2, 3) if a < 3 else F(-1, 3)
        else:
            # idx in 2..9 -> e_{idx+1} - e_{idx} (0-based indices idx-1, idx)
            col[idx - 1], col[idx] = F(-1), F(1)
        cols.append(col)
    Phi = [[cols[j][i] for j in range(10)] for i in range(10)]

    def G_dw(u, v):
        su = sum(u)
        sv = sum(v)
        return sum(a * b for a, b in zip(u, v)) - su * sv

    for i in range(10):
        for j in range(10):
            assert G_dw(cols[i], cols[j]) == C10[i][j], f"DeWitt mismatch at ({i}, {j})"
    return Phi


def to_e8_plus_u_orthonormal(v):
    """Exact E8 (+) U orthonormal coordinates (beta^0; beta^1..beta^9) up to 1/sqrt(2) on 0,9."""
    x, L, f = to_web(v)
    wx = wires.to_wires(x)
    s2 = math.sqrt(2.0)
    beta0 = float(L + f) / s2
    betas = [float(z) for z in wx] + [float(L - f) / s2]
    return beta0, betas


# Exact polynomial arithmetic over Q[t] / (P_Lehmer(t))
LEHMER_POLY = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]  # high degree first: t^10 + t^9 - ... + 1


def poly_trim(p):
    # Low degree first representation [c0, c1, ...]
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [F(0)]


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([ (a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n) ])


def poly_sub(a, b):
    n = max(len(a), len(b))
    return poly_trim([ (a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n) ])


def poly_mul(a, b):
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    assert b != [F(0)]
    if len(a) < len(b):
        return [F(0)], a
    rem = list(a)
    q = [F(0)] * (len(a) - len(b) + 1)
    db = len(b) - 1
    lb = b[-1]
    for k in range(len(a) - 1, db - 1, -1):
        fac = rem[k] / lb
        q[k - db] = fac
        if fac != 0:
            for j in range(len(b)):
                rem[k - db + j] -= fac * b[j]
    return poly_trim(q), poly_trim(rem)


def poly_mod(a, modp):
    _, r = poly_divmod(a, modp)
    return r


def poly_inv_mod(a, modp):
    old_r, r = poly_mod(a, modp), list(modp)
    old_s, s = [F(1)], [F(0)]
    while r != [F(0)]:
        q, rem = poly_divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s))
    assert len(old_r) == 1 and old_r[0] != 0
    inv_c = F(1) / old_r[0]
    return [c * inv_c for c in old_s]


def solve_lehmer_eigenvector_exact(M_D10, Phi):
    """Find exact eigenvector v_Lehmer in Q(lambda_Lehmer)^{10} and exact Kasner tuple."""
    modp = [F(c) for c in reversed(LEHMER_POLY)]  # low degree first
    # Matrix A = M_D10 - t * I over Q[t]/(modp)
    A = []
    for i in range(10):
        row = []
        for j in range(10):
            if i == j:
                row.append([F(M_D10[i][j]), F(-1)])
            else:
                row.append([F(M_D10[i][j])])
        A.append(row)

    # Gaussian elimination on columns 0..8 (since ker is 1D, fix v[9] = 1)
    piv_row = 0
    piv_cols = []
    for col in range(10):
        found = None
        for r in range(piv_row, 10):
            if poly_mod(A[r][col], modp) != [F(0)]:
                found = r
                break
        if found is None:
            continue
        A[piv_row], A[found] = A[found], A[piv_row]
        inv_p = poly_inv_mod(A[piv_row][col], modp)
        A[piv_row] = [poly_mod(poly_mul(entry, inv_p), modp) for entry in A[piv_row]]
        for r in range(10):
            if r != piv_row and poly_mod(A[r][col], modp) != [F(0)]:
                fac = A[r][col]
                for c in range(col, 10):
                    A[r][c] = poly_mod(poly_sub(A[r][c], poly_mul(fac, A[piv_row][c])), modp)
        piv_cols.append(col)
        piv_row += 1

    assert len(piv_cols) == 9, f"Expected rank 9, got {len(piv_cols)}"
    free_col = [c for c in range(10) if c not in piv_cols][0]
    v_alg = [[F(0)] for _ in range(10)]
    v_alg[free_col] = [F(1)]
    for r, pc in enumerate(piv_cols):
        v_alg[pc] = poly_mod(poly_sub([F(0)], A[r][free_col]), modp)

    # Verify M_D10 * v_alg == t * v_alg mod modp
    for i in range(10):
        lhs = [F(0)]
        for j in range(10):
            if M_D10[i][j] != 0:
                lhs = poly_add(lhs, [c * M_D10[i][j] for c in v_alg[j]])
        lhs = poly_mod(lhs, modp)
        rhs = poly_mod(poly_mul([F(0), F(1)], v_alg[i]), modp)
        assert lhs == rhs, f"Eigenvector check failed at row {i}"

    # Verify B_10(v_alg, v_alg) == 0 mod modp
    nrm_alg = [F(0)]
    for i in range(10):
        for j in range(10):
            if C10[i][j] != 0:
                prod = poly_mul(v_alg[i], v_alg[j])
                nrm_alg = poly_add(nrm_alg, [c * C10[i][j] for c in prod])
    nrm_alg = poly_mod(nrm_alg, modp)
    assert nrm_alg == [F(0)], "Lehmer eigenvector must be exactly null!"

    # Map via Phi to DeWitt coordinates and normalize by sum_A = 1
    dw_alg = []
    for a in range(10):
        s = [F(0)]
        for j in range(10):
            if Phi[a][j] != 0:
                s = poly_add(s, [c * Phi[a][j] for c in v_alg[j]])
        dw_alg.append(poly_mod(s, modp))

    S_alg = [F(0)]
    for a in range(10):
        S_alg = poly_add(S_alg, dw_alg[a])
    S_inv = poly_inv_mod(S_alg, modp)
    p_alg = [poly_mod(poly_mul(dw_alg[a], S_inv), modp) for a in range(10)]

    # Verify sum(p_alg) == 1 and sum(p_alg^2) == 1 identically mod modp!
    sum_p = [F(0)]
    sum_p2 = [F(0)]
    for a in range(10):
        sum_p = poly_add(sum_p, p_alg[a])
        sum_p2 = poly_add(sum_p2, poly_mod(poly_mul(p_alg[a], p_alg[a]), modp))
    assert poly_mod(sum_p, modp) == [F(1)]
    assert poly_mod(sum_p2, modp) == [F(1)]

    return v_alg, p_alg


def eval_poly_low(p, lam):
    acc = 0.0
    pw = 1.0
    for c in p:
        acc += float(c) * pw
        pw *= lam
    return acc


def run_part_7c(M_D10, Cinv):
    print("\n=== PART (7c): Exact E10 Cartan Kasner Exponents (shape, not a result) ===")
    Phi = build_dewitt_map_exact()
    Phi_f = [[float(Phi[i][j]) for j in range(10)] for i in range(10)]

    # 1. Exact algebraic Lehmer Kasner tuple
    v_alg, p_alg = solve_lehmer_eigenvector_exact(M_D10, Phi)
    lam_exact = find_lehmer_root_highprec()
    lam_f = float(lam_exact)

    v_lehmer_f = [eval_poly_low(p, lam_f) for p in v_alg]
    # Make future-pointing (L + f > 0 -> v[8] > 0)
    if v_lehmer_f[8] < 0:
        v_lehmer_f = [-z for z in v_lehmer_f]

    p_lehmer_10 = [eval_poly_low(p, lam_f) for p in p_alg]
    sum_p10 = sum(p_lehmer_10)
    sum_p10_sq = sum(z * z for z in p_lehmer_10)
    p_lehmer_sorted = sorted(p_lehmer_10)

    # Also 9+1 E8(+)U orthonormal velocity unit vector u_1..u_9
    x_l, L_l, f_l = to_web(v_lehmer_f)
    wx_l = [sum(v_lehmer_f[i] - v_lehmer_f[8] * stack.DELTA[i] for i in range(0)) for _ in range(0)]  # unused
    # Direct E8 wires in float
    x_l_arr = [v_lehmer_f[i] - v_lehmer_f[8] * stack.DELTA[i] for i in range(8)]
    wx_l = [0.5 * sum(x_l_arr[i] * wires.B[i][k] for i in range(8)) for k in range(8)]
    s2 = math.sqrt(2.0)
    beta0_l = (L_l + f_l) / s2
    betas_l = wx_l + [(L_l - f_l) / s2]
    u9_lehmer = [b / beta0_l for b in betas_l]
    u9_norm_sq = sum(z * z for z in u9_lehmer)

    print(f"  Lehmer algebraic Kasner sum(p_1..10) = 1 (exact mod P_Lehmer), float={sum_p10:.15f}")
    print(f"  Lehmer algebraic Kasner sum(p_A^2)   = 1 (exact mod P_Lehmer), float={sum_p10_sq:.15f}")
    print(f"  Lehmer sorted p_(1..10) = {[round(z, 6) for z in p_lehmer_sorted]}")
    print(f"  Lehmer 9+1 unit velocity sum(u_1..9^2) = {u9_norm_sq:.15f}, sum(u_1..9) = {sum(u9_lehmer):.6f}")

    # 2. 200 E10 billiard epochs (run until >= 205 s_1 electric-wall bounces AND >= 205 s_{10} bounces)
    nbrs = build_sparse_nbrs(C10)
    x0_int = tuple(sum(int(-Cinv[r][c]) for c in range(10)) for r in range(10))
    nx0 = math.sqrt(-form10_sparse(x0_int, x0_int, nbrs))
    x0_f = [float(z) / nx0 for z in x0_int]

    rng = random.Random(157977)
    g = [rng.gauss(0.0, 1.0) for _ in range(10)]
    gx = form10_sparse(g, x0_f, nbrs)
    g = [g[k] + gx * x0_f[k] for k in range(10)]
    ng = math.sqrt(form10_sparse(g, g, nbrs))
    v0_f = [z / ng for z in g]

    x = list(x0_f)
    v = list(v0_f)

    def kasner_from_null(kvec):
        dw = [sum(Phi_f[a][j] * kvec[j] for j in range(10)) for a in range(10)]
        S = sum(dw)
        return [z / S for z in dw]

    def u9_from_null(kvec):
        L_k = kvec[9]
        f_k = kvec[8] - kvec[9]
        x_k = [kvec[i] - kvec[8] * stack.DELTA[i] for i in range(8)]
        wx_k = [0.5 * sum(x_k[i] * wires.B[i][m] for i in range(8)) for m in range(8)]
        b0 = (L_k + f_k) / s2
        bs = wx_k + [(L_k - f_k) / s2]
        return [b / b0 for b in bs]

    # Reset cleanly and use proper temp variables
    x = list(x0_f)
    v = list(v0_f)
    k_init = [x[i] + v[i] for i in range(10)]
    p_cur = kasner_from_null(k_init)
    cur_s1_len = 0
    cur_s10_len = 0
    s1_epochs = []
    s10_epochs = []
    s1_transitions = []
    bounce_records = []
    max_sum_err = 0.0
    max_sq_err = 0.0
    max_u9_err = 0.0
    max_a9_perm_err = 0.0
    max_s1_rule_err = 0.0
    step = 0
    while (len(s1_epochs) < 205 or len(s10_epochs) < 205) and step < 25000:
        step += 1
        best_i, best_t, l_k = next_wall_hit(x, v, nbrs)
        ch = 1.0 / math.sqrt(1.0 - best_t * best_t)
        sh = best_t * ch
        x_new = [ch * x[k] + sh * v[k] for k in range(10)]
        v_new = [sh * x[k] + ch * v[k] for k in range(10)]
        c = 2.0 * v_new[best_i] - sum(v_new[j] for j in nbrs[best_i])
        v_new[best_i] -= c
        x, v = x_new, v_new
        if step % 25 == 0:
            x, v = reorthonorm_h9(x, v, nbrs)

        k_now = [x[m] + v[m] for m in range(10)]
        p_now = kasner_from_null(k_now)
        u9_now = u9_from_null(k_now)

        err1 = abs(sum(p_now) - 1.0)
        err2 = abs(sum(z * z for z in p_now) - 1.0)
        err_u = abs(sum(z * z for z in u9_now) - 1.0)
        max_sum_err = max(max_sum_err, err1)
        max_sq_err = max(max_sq_err, err2)
        max_u9_err = max(max_u9_err, err_u)

        if best_i != 1:
            # A9 symmetry wall: sorted exponents must match!
            p_s_prev = sorted(p_cur)
            p_s_now = sorted(p_now)
            perr = max(abs(a - b) for a, b in zip(p_s_prev, p_s_now))
            max_a9_perm_err = max(max_a9_perm_err, perr)
            cur_s1_len += 1
        else:
            # s_1 electric wall bounce: check exact D=11 BKL transition law!
            s123 = p_cur[0] + p_cur[1] + p_cur[2]
            denom = 1.0 + s123 / 3.0
            p_pred = [
                (p_cur[a] - (2.0 / 3.0) * s123) / denom if a < 3 else (p_cur[a] + (1.0 / 3.0) * s123) / denom
                for a in range(10)
            ]
            rerr = max(abs(a - b) for a, b in zip(p_pred, p_now))
            max_s1_rule_err = max(max_s1_rule_err, rerr)

            p_s_prev = sorted(p_cur)
            p_s_now = sorted(p_now)
            # Effective 10-scale parameter u_eff = -p_min2 / p_min1 or p_max / (-p_min1)
            u_prev = p_s_prev[-1] / abs(p_s_prev[0]) if p_s_prev[0] != 0 else 0.0
            u_now = p_s_now[-1] / abs(p_s_now[0]) if p_s_now[0] != 0 else 0.0
            s1_epochs.append({
                "epoch_idx": len(s1_epochs),
                "a9_bounces": cur_s1_len,
                "s123": round(s123, 8),
                "p_min": round(p_s_prev[0], 6),
                "p_max": round(p_s_prev[-1], 6),
                "p_sorted": [round(z, 6) for z in p_s_prev],
            })
            s1_transitions.append((u_prev, u_now, s123))
            cur_s1_len = 0

        if best_i == 9:
            s10_epochs.append({
                "epoch_idx": len(s10_epochs),
                "e9_bounces": cur_s10_len,
                "p_sorted": [round(z, 6) for z in sorted(p_now)],
            })
            cur_s10_len = 0
        else:
            cur_s10_len += 1

        if step <= 200:
            bounce_records.append({
                "bounce": step,
                "wall_1based": best_i + 1,
                "sum_p_err": err1,
                "sum_p2_err": err2,
                "sum_u9_2_err": err_u,
            })

        p_cur = p_now

    # Compare 9-dim sum(p_1..9) and sum(p_1..9^2) on Lehmer and billiard
    # Note: in D=11 (10 spatial dims), sum_{i=1}^9 p_i = 1 - p_{10}, sum_{i=1}^9 p_i^2 = 1 - p_{10}^2
    s1_epochs = s1_epochs[:200]
    s10_epochs = s10_epochs[:200]
    p_min_mean = sum(e["p_min"] for e in s1_epochs) / len(s1_epochs)
    p_max_mean = sum(e["p_max"] for e in s1_epochs) / len(s1_epochs)
    # Check how often s123 < 0 (required for hitting electric wall!)
    neg_s123_count = sum(1 for _, _, s in s1_transitions[:200] if s < 0.0)

    print(f"  200 s1-epochs + 200 s10-epochs collected in {step} bounces.")
    print(f"  Max constraint errors: |sum p_A - 1|={max_sum_err:.2e}, |sum p_A^2 - 1|={max_sq_err:.2e}, |sum u_9^2 - 1|={max_u9_err:.2e}")
    print(f"  Max A9 permutation error={max_a9_perm_err:.2e}, max s1 BKL bounce rule error={max_s1_rule_err:.2e}")
    print(f"  s123 < 0 in {neg_s123_count}/200 s1 bounces; mean p_min={p_min_mean:.5f}, mean p_max={p_max_mean:.5f}")

    return {
        "total_bounces_run": step,
        "dewitt_isometry_verified_exact": True,
        "lehmer_eigenvector": {
            "lambda_lehmer": round(lam_f, 12),
            "p_1_to_10_sorted": [round(z, 10) for z in p_lehmer_sorted],
            "p_1_to_10_unsorted": [round(z, 10) for z in p_lehmer_10],
            "p_1_to_10_exact_poly_coeffs": [[str(c) for c in p] for p in p_alg],
            "exact_mod_P_Lehmer_sum_p_eq_1": True,
            "exact_mod_P_Lehmer_sum_p2_eq_1": True,
            "sum_p_1_to_9_float": round(sum(p_lehmer_10[:9]), 10),
            "sum_p_1_to_9_sq_float": round(sum(z * z for z in p_lehmer_10[:9]), 10),
            "u_9plus1_unit_vec": [round(z, 10) for z in u9_lehmer],
            "u_9plus1_norm_sq": round(u9_norm_sq, 15),
            "u_9plus1_sum": round(sum(u9_lehmer), 10),
        },
        "billiard_200_epochs": {
            "max_sum_p_err": max_sum_err,
            "max_sum_p2_err": max_sq_err,
            "max_sum_u9_2_err": max_u9_err,
            "max_A9_permutation_err": max_a9_perm_err,
            "max_s1_BKL_bounce_rule_err": max_s1_rule_err,
            "s1_bounces_with_negative_s123": neg_s123_count,
            "s1_epochs_mean_a9_len": round(sum(e["a9_bounces"] for e in s1_epochs) / len(s1_epochs), 3),
            "s1_epochs_mean_p_min": round(p_min_mean, 6),
            "s1_epochs_mean_p_max": round(p_max_mean, 6),
            "s10_epochs_mean_e9_len": round(sum(e["e9_bounces"] for e in s10_epochs) / len(s10_epochs), 3),
            "sample_first_10_s1_epochs": s1_epochs[:10],
            "sample_first_10_s10_epochs": s10_epochs[:10],
        },
    }


# ---------------------------------------------------------------------------
# Part (7d): Dynamical scattering past localized s_{p(0)} or B_body mirror
# ---------------------------------------------------------------------------

def build_orthogonal_frame_e8():
    """Find 8 mutually orthogonal E8 roots q_0..q_7 starting with q_0 = node(0)."""
    q = [e8.node(0)]
    for r in e8.ROOTS:
        if all(e8.pair(r, prev) == 0 for prev in q):
            q.append(r)
            if len(q) == 8:
                break
    assert len(q) == 8
    return q


def find_e8_vec_for_d(d, ortho, g_target=0):
    """Find exact E8 vector x with pair(x, x) = d and pair(x, ortho[0]) = g_target."""
    assert d % 2 == 0 and d >= 2
    h = d // 2
    if g_target == 0:
        # Express h as sum of up to 4 squares using ortho[1..7]
        for a in range(int(math.isqrt(h)) + 1):
            for b in range(a + 1):
                for c in range(b + 1):
                    rem = h - a * a - b * b - c * c
                    if rem >= 0:
                        k = int(math.isqrt(rem))
                        if k * k == rem:
                            x = (0,) * 8
                            for idx, coeff in enumerate((a, b, c, k), start=1):
                                if coeff:
                                    x = e8.add(x, e8.scale(coeff, ortho[idx]))
                            assert e8.pair(x, x) == d and e8.pair(x, ortho[0]) == 0
                            return x
    else:
        # g_target = 2 -> coeff 1 on ortho[0], remaining h - 1 on ortho[1..7]
        assert g_target == 2 and h >= 1
        rem_h = h - 1
        for a in range(int(math.isqrt(rem_h)) + 1):
            for b in range(a + 1):
                for c in range(b + 1):
                    rem = rem_h - a * a - b * b - c * c
                    if rem >= 0:
                        k = int(math.isqrt(rem))
                        if k * k == rem:
                            x = ortho[0]
                            for idx, coeff in enumerate((a, b, c, k), start=1):
                                if coeff:
                                    x = e8.add(x, e8.scale(coeff, ortho[idx]))
                            assert e8.pair(x, x) == d and e8.pair(x, ortho[0]) == 2
                            return x
    raise RuntimeError(f"Could not build E8 vector for d={d}, g={g_target}")


def e8_angle(x1, x2):
    """Euclidean angle in E8 between nonzero x1 and x2."""
    n1 = float(e8.pair(x1, x1))
    n2 = float(e8.pair(x2, x2))
    if n1 <= 0 or n2 <= 0:
        return None
    dot = float(e8.pair(x1, x2))
    cos_t = max(-1.0, min(1.0, dot / math.sqrt(n1 * n2)))
    return math.acos(cos_t)


def run_part_7d(M_D10, M_D10_inv):
    print("\n=== PART (7d): Dynamical Scattering Past Localized s_{p(0)} or B_body ===")
    ortho = build_orthogonal_frame_e8()
    r0 = ortho[0]
    p0_nodes = from_web(*place10_web((0,) * 8))
    a1_nodes = from_web(r0, 0, 1)
    a2_nodes = from_web(e8.neg(r0), 1, 0)
    assert pair10_exact(p0_nodes, p0_nodes) == 2
    assert pair10_exact(a1_nodes, a1_nodes) == 2
    assert pair10_exact(a2_nodes, a2_nodes) == 2

    M_sp0 = mat_of_fn10(lambda v: mirror_root10_exact(p0_nodes, v))
    M_Bbody = mat_mul_exact(
        mat_of_fn10(lambda v: mirror_root10_exact(a1_nodes, v)),
        mat_of_fn10(lambda v: mirror_root10_exact(a2_nodes, v)),
    )

    M_D10_60 = mat_pow_exact(M_D10, 60)
    M_D10_10 = mat_pow_exact(M_D10, 10)
    M_D10_14 = mat_pow_exact(M_D10, 14)
    M_D10_m60 = mat_pow_exact(M_D10_inv, 60)

    # Exact D10(e_f) == e_L check -> u_L / u_f == lambda_Lehmer identically!
    e_L = from_web((0,) * 8, 1, 0)
    e_f = from_web((0,) * 8, 0, 1)
    assert mat_vec_exact(M_D10, e_f) == e_L
    lam_exact_f = float(find_lehmer_root_highprec())
    img_eL = to_web(mat_vec_exact(M_D10_60, e_L))
    img_ef = to_web(mat_vec_exact(M_D10_60, e_f))
    uL_over_uf_60 = F(img_eL[1] + img_eL[2], img_ef[1] + img_ef[2])
    print(f"  Verified D10(e_f)==e_L => exact u_L/u_f = lambda_Lehmer = {lam_exact_f:.12f} (t=60: {float(uL_over_uf_60):.12f})")

    # Check delta_9 shift invariance under T_x
    delta9_web = ((0,) * 8, 0, 1)
    assert stack_shift_web(r0, delta9_web) == delta9_web

    d_list = [2, 4, 6, 8, 10, 12, 16, 20, 24, 30, 36]
    w9_web = ((0,) * 8, 1, 1)
    q0_web = (r0, 1, 1)  # M^2 = 0 null ray with L = 1

    configs = [
        ("M2_orth_sp0_tin0", "M2", 0, M_sp0, "s_p0", 0),
        ("M2_nonorth_sp0_tin0", "M2", 2, M_sp0, "s_p0", 0),
        ("M2_orth_Bbody_tin0", "M2", 0, M_Bbody, "B_body", 0),
        ("M2_nonorth_Bbody_tin0", "M2", 2, M_Bbody, "B_body", 0),
        ("Null_orth_sp0_tin0", "Null", 0, M_sp0, "s_p0", 0),
        ("Null_orth_Bbody_tin0", "Null", 0, M_Bbody, "B_body", 0),
        ("M2_orth_sp0_tin10", "M2", 0, M_sp0, "s_p0", 10),
        ("M2_orth_sp0_tin14", "M2", 0, M_sp0, "s_p0", 14),
        ("M2_orth_Bbody_tin10", "M2", 0, M_Bbody, "B_body", 10),
        ("M2_orth_Bbody_tin14", "M2", 0, M_Bbody, "B_body", 14),
    ]

    all_tables = {}
    for cfg_name, ray_kind, g_tgt, S_mat, s_name, t_in in configs:
        rows = []
        M_in = M_D10_10 if t_in == 10 else (M_D10_14 if t_in == 14 else None)
        for d in d_list:
            x = find_e8_vec_for_d(d, ortho, g_target=g_tgt)
            if ray_kind == "M2":
                v_at_0 = from_web(*stack_shift_web(x, w9_web))
                M2_val = 2
            else:
                v_at_0 = from_web(*stack_shift_web(x, q0_web))
                M2_val = 0
            assert -pair10_exact(v_at_0, v_at_0) == M2_val

            v_before = mat_vec_exact(M_in, v_at_0) if M_in is not None else v_at_0
            v_after_S = mat_vec_exact(S_mat, v_before)

            # Outgoing at t_out = 60
            v_ctrl_60 = mat_vec_exact(M_D10_60, v_before)
            v_scat_60 = mat_vec_exact(M_D10_60, v_after_S)

            # Incoming at t_in = -60 (from v_at_0 backwards)
            v_in_m60 = mat_vec_exact(M_D10_m60, v_at_0)

            # Exact hyperbolic deflection cosh d_H9 (only for M^2 > 0)
            if M2_val > 0:
                B_cs = -pair10_exact(v_before, v_after_S)
                B_cs_60 = -pair10_exact(v_ctrl_60, v_scat_60)
                assert B_cs == B_cs_60
                cosh_def = F(B_cs, M2_val)
                dH9_def = math.acosh(float(cosh_def))
            else:
                cosh_def = None
                dH9_def = None

            # E8 angles
            xb, Lb, fb = to_web(v_before)
            xa, La, fa = to_web(v_after_S)
            xc60, Lc60, fc60 = to_web(v_ctrl_60)
            xs60, Ls60, fs60 = to_web(v_scat_60)
            xim60, Lim60, fim60 = to_web(v_in_m60)

            theta_0_e8 = e8_angle(xb, xa)
            theta_60_e8 = e8_angle(xc60, xs60)
            theta_in_out_ctrl = e8_angle(xim60, xc60)
            theta_in_out_scat = e8_angle(xim60, xs60)
            tilt_0_after = math.sqrt(float(F(e8.pair(xa, xa), La * La))) if La != 0 else None

            # Clock ratios (L + f)
            clk_rat_0 = F(La + fa, Lb + fb)
            clk_rat_60 = F(Ls60 + fs60, Lc60 + fc60)
            clk_shift_60 = float(clk_rat_60) - 1.0

            rows.append({
                "d": d,
                "r": round(math.sqrt(d), 8),
                "cosh_dH9_deflection_exact": str(cosh_def) if cosh_def is not None else None,
                "dH9_deflection": round(dH9_def, 8) if dH9_def is not None else None,
                "tilt_after_S_t0": round(tilt_0_after, 8) if tilt_0_after is not None else None,
                "theta_E8_t0_rad": round(theta_0_e8, 8) if theta_0_e8 is not None else None,
                "theta_E8_t60_rad": theta_60_e8,
                "theta_in_to_out_ctrl_rad": round(theta_in_out_ctrl, 8) if theta_in_out_ctrl is not None else None,
                "theta_in_to_out_scat_rad": round(theta_in_out_scat, 8) if theta_in_out_scat is not None else None,
                "clock_ratio_t0": round(float(clk_rat_0), 8),
                "clock_ratio_t60": round(float(clk_rat_60), 10),
                "clock_shift_t60": round(clk_shift_60, 10),
            })

        # Fit power laws on tail d in [12, 16, 20, 24, 30, 36]
        tail = [r for r in rows if r["d"] >= 12]
        rs_tail = [r["r"] for r in tail]
        fits = {}
        if all(r["tilt_after_S_t0"] and r["tilt_after_S_t0"] > 0 for r in tail):
            sl, c0 = fit_loglog_slope(rs_tail, [r["tilt_after_S_t0"] for r in tail])
            fits["tilt_after_S_t0_slope"] = round(sl, 6)
        if all(r["dH9_deflection"] and r["dH9_deflection"] > 0 for r in tail):
            sl, c0 = fit_loglog_slope(rs_tail, [r["dH9_deflection"] for r in tail])
            fits["dH9_deflection_loglog_slope"] = round(sl, 6)
        # Fit |clock_ratio_t60 - asymp| if approaching constant, and raw |clock_shift_t60|
        if s_name == "s_p0" and t_in == 0:
            asymp = float(uL_over_uf_60)
            devs = [abs(r["clock_ratio_t60"] - asymp) for r in tail]
            if all(dv > 1e-12 for dv in devs):
                sl, _ = fit_loglog_slope(rs_tail, devs)
                fits["clock_ratio_dev_from_uL_uf_slope"] = round(sl, 6)
        raw_shifts = [abs(r["clock_shift_t60"]) for r in tail]
        if all(s > 1e-12 for s in raw_shifts):
            sl, _ = fit_loglog_slope(rs_tail, raw_shifts)
            fits["abs_clock_shift_t60_slope"] = round(sl, 6)

        all_tables[cfg_name] = {
            "ray_kind": ray_kind,
            "g_pair_r0": g_tgt,
            "scatterer": s_name,
            "t_in": t_in,
            "rows": rows,
            "tail_power_law_fits_d12_to_36": fits,
        }
        r_first, r_last = rows[0], rows[-1]
        print(
            f"  {cfg_name:24s}: dH9(d=2->36)={r_first['dH9_deflection']}->{r_last['dH9_deflection']}, "
            f"clk_rat60(d=2->36)={r_first['clock_ratio_t60']:.6f}->{r_last['clock_ratio_t60']:.6f}, "
            f"theta60(d=36)={r_last['theta_E8_t60_rad']:.3e}, fits={fits}"
        )

    return {
        "uL_over_uf_t60": round(float(uL_over_uf_60), 12),
        "delta9_invariant_under_Tx": True,
        "configs": all_tables,
    }


def main():
    t0 = time.perf_counter()
    os.makedirs("<local-path>", exist_ok=True)

    Cinv, det = invert_matrix_exact(C10)
    assert det == F(-1)
    M_D10 = mat_of_fn10(apply_D10_exact)
    M_D10_inv = mat_of_fn10(apply_D10_inv_exact)
    assert mat_mul_exact(M_D10, M_D10_inv) == [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    cp = charpoly_faddeev(M_D10)
    assert cp == LEHMER_POLY, f"Unexpected charpoly: {cp}"
    print(f"Verified D10 charpoly == Lehmer polynomial: {cp}")

    res_7a = run_part_7a(M_D10, Cinv)
    res_7b = run_part_7b(Cinv)
    res_7c = run_part_7c(M_D10, Cinv)
    res_7d = run_part_7d(M_D10, M_D10_inv)

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "meta": {
            "run": 1579,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "python_version": sys.version.split()[0],
            "lehmer_poly": cp,
        },
        "part_7a_bare_D10_geodesic_deviation": res_7a,
        "part_7b_chamber_folded_billiard_tidal": res_7b,
        "part_7c_cartan_kasner_exponents_shape_not_result": res_7c,
        "part_7d_dynamical_scattering": res_7d,
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[Run 1579] Completed in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
