"""Run 1528: Long-Trajectory E10 Billiard Wall Frequencies vs DELTA/30,
Hyperbolic Stretch / Lyapunov Rates (shape, not a result),
and E9 Kasner-Epoch Length & Cusp Excursion Distributions.

Clean crystal only (tower/e8.py, tower/stack.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled log/ratio diagnostics and summary statistics).
"""
import json
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack  # noqa: E402


# ---------------------------------------------------------------------------
# Exact linear algebra, Cartan helpers, and web coordinates
# ---------------------------------------------------------------------------

def invert_matrix_exact(M):
    n = len(M)
    aug = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug], det


def pair10(C10, u, v):
    return sum(u[i] * C10[i][j] * v[j] for i in range(10) for j in range(10))


def pairing_vec(C10, v):
    return [sum(C10[i][j] * v[j] for j in range(10)) for i in range(10)]


def mirror_node10(C10, idx, v):
    c = sum(C10[idx][k] * v[k] for k in range(10))
    return tuple(v[k] - (c if k == idx else 0) for k in range(10))


def mirror_root10(C10, r, v):
    c = pair10(C10, v, r)
    return tuple(a - c * b for a, b in zip(v, r))


def to_web(v10):
    L = v10[9]
    f = v10[8] - v10[9]
    x = tuple(v10[i] - v10[8] * stack.DELTA[i] for i in range(8))
    return x, L, f


def from_web(x, L, f):
    c8 = L + f
    return tuple(x[i] + c8 * stack.DELTA[i] for i in range(8)) + (c8, L)


def half_sq8(x):
    p = e8.pair(x, x)
    assert p % 2 == 0
    return p // 2


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_pow(M, p):
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in M]
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_of_e10(fn):
    cols = [fn(tuple(1 if i == j else 0 for i in range(10))) for j in range(10)]
    return [[cols[j][i] for j in range(10)] for i in range(10)]


# ---------------------------------------------------------------------------
# Fast E10 billiard reduction and outward Weyl walks
# ---------------------------------------------------------------------------

def build_adj10(C10):
    return [[j for j in range(10) if C10[j][i] != 0] for i in range(10)]


def random_outward_walk(C10, adj10, v0, steps, seed):
    rng = random.Random(seed)
    cur = list(v0)
    p = pairing_vec(C10, cur)
    prev_idx = None
    for _ in range(steps):
        cands = [i for i in range(10) if p[i] < 0 and i != prev_idx]
        if not cands:
            cands = [i for i in range(10) if p[i] < 0]
        assert cands, "Stuck in outward walk"
        idx = rng.choice(cands)
        c = p[idx]
        cur[idx] -= c
        for j in adj10[idx]:
            p[j] -= c * C10[j][idx]
        prev_idx = idx
    return tuple(cur)


def billiard_reduce(C10, adj10, v, strategy="max_pair", max_steps=500000, track_swaps=True):
    cur = list(v)
    seq = []
    p = pairing_vec(C10, cur)
    swap_logs = []
    for _ in range(max_steps):
        if strategy == "min_idx":
            idx = next((i for i in range(10) if p[i] > 0), None)
        elif strategy == "max_idx":
            idx = next((i for i in range(9, -1, -1) if p[i] > 0), None)
        elif strategy == "max_pair":
            best_i = None
            best_p = 0
            for i in range(10):
                pi = p[i]
                if pi > best_p:
                    best_p = pi
                    best_i = i
            idx = best_i
        else:
            raise ValueError(strategy)
        if idx is None:
            return {
                "v0": tuple(cur),
                "bounces": len(seq),
                "seq": seq,
                "e9_bounces": sum(1 for s in seq if s <= 9),
                "s10_bounces": sum(1 for s in seq if s == 10),
                "swap_logs": swap_logs,
            }
        c = p[idx]
        if track_swaps and idx == 9:
            L_bef = cur[9]
            f_bef = cur[8] - cur[9]
            assert L_bef > f_bef > 0, f"Unexpected s10 swap: L={L_bef}, f={f_bef}"
        cur[idx] -= c
        for j in adj10[idx]:
            p[j] -= c * C10[j][idx]
        if track_swaps and idx == 9:
            L_aft = cur[9]
            f_aft = cur[8] - cur[9]
            assert L_aft == f_bef and f_aft == L_bef
            swap_logs.append({
                "bounce_idx": len(seq) + 1,
                "ln_L_over_f_before": math.log(L_bef) - math.log(f_bef),
                "ln_L_before": math.log(L_bef),
                "ln_f_before": math.log(f_bef),
            })
        seq.append(idx + 1)
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


def trace_epoch_Lf_sample(C10, adj10, v, strategy="max_pair", max_swaps=6):
    """Verify monotonicity of L/f across E9 epochs on a short prefix of a reduction."""
    cur = list(v)
    p = pairing_vec(C10, cur)
    swaps_seen = 0
    s9_monotonic_ok = True
    epoch_L_const_ok = True
    prev_L = cur[9]
    prev_f = cur[8] - cur[9]
    epoch_ratios = []
    cur_epoch_ratios = [math.log(prev_L) - math.log(prev_f)]
    for step in range(1, 50000):
        if strategy == "min_idx":
            idx = next((i for i in range(10) if p[i] > 0), None)
        elif strategy == "max_pair":
            best_i = None
            best_p = 0
            for i in range(10):
                if p[i] > best_p:
                    best_p = p[i]
                    best_i = i
            idx = best_i
        else:
            idx = next((i for i in range(9, -1, -1) if p[i] > 0), None)
        if idx is None:
            break
        c = p[idx]
        cur[idx] -= c
        for j in adj10[idx]:
            p[j] -= c * C10[j][idx]
        L_now = cur[9]
        f_now = cur[8] - cur[9]
        if idx <= 7:
            assert L_now == prev_L and f_now == prev_f
        elif idx == 8:
            if L_now != prev_L:
                epoch_L_const_ok = False
            if not (f_now < prev_f):
                s9_monotonic_ok = False
            cur_epoch_ratios.append(math.log(L_now) - math.log(f_now))
        elif idx == 9:
            assert L_now == prev_f and f_now == prev_L
            epoch_ratios.append({
                "len_e9_steps": len(cur_epoch_ratios) - 1,
                "ln_Lf_start": round(cur_epoch_ratios[0], 6),
                "ln_Lf_end_before_s10": round(cur_epoch_ratios[-1], 6),
                "ln_Lf_after_s10": round(math.log(L_now) - math.log(f_now), 6),
            })
            swaps_seen += 1
            cur_epoch_ratios = [math.log(L_now) - math.log(f_now)]
            if swaps_seen >= max_swaps:
                break
        prev_L, prev_f = L_now, f_now
    return {
        "epoch_L_const_ok": epoch_L_const_ok,
        "s9_f_strictly_decreasing_ok": s9_monotonic_ok,
        "sample_epochs": epoch_ratios,
    }


def kasner_epochs(seq):
    all_epochs = []
    cur = 0
    for s in seq:
        if s == 10:
            all_epochs.append(cur)
            cur = 0
        else:
            cur += 1
    all_epochs.append(cur)
    # Interior epochs: strictly between consecutive s10 hits
    interior = all_epochs[1:-1] if len(all_epochs) >= 2 else []
    return all_epochs, interior


# ---------------------------------------------------------------------------
# Pure-Python integer factorization (for random web vectors at L, f ~ 10^4..10^6)
# ---------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n, rng):
    if n % 2 == 0:
        return 2
    if is_probable_prime(n):
        return n
    while True:
        c = rng.randrange(1, n)
        x = rng.randrange(0, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize(n, rng):
    factors = Counter()
    todo = [n]
    while todo:
        m = todo.pop()
        if m == 1:
            continue
        if is_probable_prime(m):
            factors[m] += 1
        else:
            d = pollard_rho(m, rng)
            todo.append(d)
            todo.append(m // d)
    return factors


def divisors_in_range(n, lo, hi, rng):
    fac = factorize(n, rng)
    divs = [1]
    for p, e in fac.items():
        new_divs = []
        p_pow = 1
        for _ in range(e + 1):
            for d in divs:
                val = d * p_pow
                if val <= hi:
                    new_divs.append(val)
            p_pow *= p
        divs = new_divs
    return [d for d in divs if lo <= d <= hi]


# ---------------------------------------------------------------------------
# Summary statistics helpers
# ---------------------------------------------------------------------------

def quantile(sorted_xs, q):
    n = len(sorted_xs)
    if n == 0:
        return None
    if n == 1:
        return float(sorted_xs[0])
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    return sorted_xs[lo] * (1.0 - frac) + sorted_xs[hi] * frac


def dist_summary(vals):
    if not vals:
        return {"count": 0}
    s = sorted(vals)
    n = len(s)
    mean = sum(s) / n
    var = sum((x - mean) ** 2 for x in s) / n
    std = math.sqrt(var)
    return {
        "count": n,
        "min": s[0],
        "p10": round(quantile(s, 0.10), 4),
        "p25": round(quantile(s, 0.25), 4),
        "p50_median": round(quantile(s, 0.50), 4),
        "p75": round(quantile(s, 0.75), 4),
        "p90": round(quantile(s, 0.90), 4),
        "p95": round(quantile(s, 0.95), 4),
        "p99": round(quantile(s, 0.99), 4),
        "max": s[-1],
        "mean": round(mean, 4),
        "std": round(std, 4),
        "std_over_mean": round(std / mean, 4) if mean > 0 else None,
        "frac_le_10": round(sum(1 for x in s if x <= 10) / n, 4),
        "frac_11_to_30": round(sum(1 for x in s if 11 <= x <= 30) / n, 4),
        "frac_31_to_60": round(sum(1 for x in s if 31 <= x <= 60) / n, 4),
        "frac_61_to_100": round(sum(1 for x in s if 61 <= x <= 100) / n, 4),
        "frac_gt_100": round(sum(1 for x in s if x > 100) / n, 4),
        "frac_gt_200": round(sum(1 for x in s if x > 200) / n, 4),
        "count_ge_100": sum(1 for x in s if x >= 100),
        "count_ge_200": sum(1 for x in s if x >= 200),
        "count_ge_500": sum(1 for x in s if x >= 500),
    }


def wall_metrics(counts, total_b):
    delta_frac = [F(d, 30) for d in stack.DELTA]
    freqs = [F(c, total_b) for c in counts]
    e9_total = sum(counts[:9])
    cond_e9 = [F(counts[i], e9_total) for i in range(9)] if e9_total > 0 else [F(0)] * 9
    l1_e9 = sum(abs(cond_e9[i] - delta_frac[i]) for i in range(9))
    linf_e9 = max(abs(cond_e9[i] - delta_frac[i]) for i in range(9))
    # Also compare full 10-vector against (1 - p10) * DELTA / 30
    p10 = freqs[9]
    expected_10 = [(1 - p10) * delta_frac[i] for i in range(9)]
    l1_full9 = sum(abs(freqs[i] - expected_10[i]) for i in range(9))
    return {
        "total_bounces": total_b,
        "e9_bounces": e9_total,
        "s10_bounces": counts[9],
        "wall_counts": list(counts),
        "wall_pcts_approx": [round(100.0 * float(f), 4) for f in freqs],
        "cond_e9_pcts_approx": [round(100.0 * float(f), 4) for f in cond_e9],
        "l1_dist_cond_e9_vs_delta30_exact": str(l1_e9),
        "l1_dist_cond_e9_vs_delta30_approx": round(float(l1_e9), 6),
        "linf_dist_cond_e9_vs_delta30_approx": round(float(linf_e9), 6),
        "l1_dist_scaled_vs_1minusp10_delta30_approx": round(float(l1_full9), 6),
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    C10 = stack.C10
    adj10 = build_adj10(C10)
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights = [tuple(W[r][i] for r in range(10)) for i in range(10)]

    # Starting orbits in K_10
    v_w9 = coweights[8]   # M2 = 2, L0 = 1
    v_w1 = coweights[0]   # M2 = 4, L0 = 2
    v_w8 = coweights[7]   # M2 = 6, L0 = 2
    v_w4 = coweights[3]   # M2 = 42, L0 = 6
    orbits_map = {
        "w9": (v_w9, 2, 1),
        "w1": (v_w1, 4, 2),
        "w8": (v_w8, 6, 2),
        "w4": (v_w4, 42, 6),
    }

    # ------------------------------------------------------------------
    # PART 1 & 3: Long non-periodic outward Weyl walks (34,000 bounces)
    # ------------------------------------------------------------------
    walk_specs = [
        # 3 very long independent walks
        ("long_2000_w9", "long", "w9", 2000, 152801),
        ("long_4000_w4", "long", "w4", 4000, 152802),
        ("long_8000_w1", "long", "w1", 8000, 152803),
        # 10 independent walks of length 2000 across w9, w1, w8, w4
        ("ens_w9_1", "ensemble", "w9", 2000, 2001),
        ("ens_w9_2", "ensemble", "w9", 2000, 2002),
        ("ens_w9_3", "ensemble", "w9", 2000, 2003),
        ("ens_w1_1", "ensemble", "w1", 2000, 2004),
        ("ens_w1_2", "ensemble", "w1", 2000, 2005),
        ("ens_w1_3", "ensemble", "w1", 2000, 2006),
        ("ens_w8_1", "ensemble", "w8", 2000, 2007),
        ("ens_w8_2", "ensemble", "w8", 2000, 2008),
        ("ens_w4_1", "ensemble", "w4", 2000, 2009),
        ("ens_w4_2", "ensemble", "w4", 2000, 2010),
    ]

    rules = ("max_pair", "min_idx", "max_idx")
    agg_counts = {r: [0] * 10 for r in rules}
    agg_bounces = {r: 0 for r in rules}
    ens_counts = {r: [0] * 10 for r in rules}
    ens_bounces = {r: 0 for r in rules}
    orbit_counts = {orb: {r: [0] * 10 for r in rules} for orb in orbits_map}
    orbit_bounces = {orb: {r: 0 for r in rules} for orb in orbits_map}

    interior_epochs_all = {r: [] for r in rules}
    all_epochs_all = {r: [] for r in rules}
    s10_swap_ln_ratios = {r: [] for r in rules}
    # Pair (ln(L_before/f_before), next_epoch_len) to test correlation
    swap_next_epoch_pairs = {r: [] for r in rules}

    walk_records = []
    cumulative_checkpoints = []
    epoch_trace_check = None

    for w_idx, (label, group, orb_name, length, seed) in enumerate(walk_specs):
        v0, m2, L0 = orbits_map[orb_name]
        v_init = random_outward_walk(C10, adj10, v0, length, seed)
        _, L_init, f_init = to_web(v_init)
        assert -pair10(C10, v_init, v_init) == m2
        ln_L_ratio = math.log(L_init) - math.log(L_0 := L0)
        lambda_bounce = ln_L_ratio / length

        if w_idx == 0:
            epoch_trace_check = {
                "max_pair": trace_epoch_Lf_sample(C10, adj10, v_init, "max_pair", max_swaps=6),
                "min_idx": trace_epoch_Lf_sample(C10, adj10, v_init, "min_idx", max_swaps=6),
            }

        rule_summaries = {}
        for rule in rules:
            res = billiard_reduce(C10, adj10, v_init, strategy=rule, max_steps=length + 100, track_swaps=True)
            # Matsumoto exact verification
            assert res["v0"] == v0, f"v0 mismatch on {label} under {rule}"
            assert res["bounces"] == length, f"bounce mismatch on {label} under {rule}: {res['bounces']} != {length}"

            counts = [0] * 10
            for s in res["seq"]:
                counts[s - 1] += 1
            for i in range(10):
                agg_counts[rule][i] += counts[i]
                orbit_counts[orb_name][rule][i] += counts[i]
                if group == "ensemble":
                    ens_counts[rule][i] += counts[i]
            agg_bounces[rule] += length
            orbit_bounces[orb_name][rule] += length
            if group == "ensemble":
                ens_bounces[rule] += length

            all_ep, int_ep = kasner_epochs(res["seq"])
            all_epochs_all[rule].extend(all_ep)
            interior_epochs_all[rule].extend(int_ep)

            sw_logs = res["swap_logs"]
            assert len(sw_logs) == res["s10_bounces"]
            for sw in sw_logs:
                s10_swap_ln_ratios[rule].append(sw["ln_L_over_f_before"])
            # all_ep has len == len(sw_logs) + 1; all_ep[k+1] is the E9 epoch immediately AFTER sw_logs[k]
            for k_sw, sw in enumerate(sw_logs):
                swap_next_epoch_pairs[rule].append((sw["ln_L_over_f_before"], all_ep[k_sw + 1]))

            wm = wall_metrics(counts, length)
            n_s10 = res["s10_bounces"]
            rule_summaries[rule] = {
                "s10_bounces": n_s10,
                "s10_pct": wm["wall_pcts_approx"][9],
                "s4_pct": wm["wall_pcts_approx"][3],
                "l1_cond_e9_vs_delta30": wm["l1_dist_cond_e9_vs_delta30_approx"],
                "lambda_epoch": round(ln_L_ratio / n_s10, 6) if n_s10 > 0 else None,
                "interior_epoch_mean": round(sum(int_ep) / len(int_ep), 3) if int_ep else None,
                "interior_epoch_max": max(int_ep) if int_ep else None,
                "wall_pcts_approx": wm["wall_pcts_approx"],
            }

        walk_records.append({
            "label": label,
            "group": group,
            "orbit": orb_name,
            "M2": m2,
            "L0": L0,
            "bounces": length,
            "ln_L_init_over_L0": round(ln_L_ratio, 6),
            "ln_L_init": round(math.log(L_init), 4),
            "ln_f_init": round(math.log(f_init), 4),
            "lambda_bounce": round(lambda_bounce, 8),
            "rules": rule_summaries,
        })

        # Record cumulative convergence at key bounce totals
        if w_idx in (0, 1, 2, 5, 8, 12):
            cumulative_checkpoints.append({
                "walks_included": w_idx + 1,
                "aggregate_bounces": agg_bounces["max_pair"],
                "max_pair": wall_metrics(agg_counts["max_pair"], agg_bounces["max_pair"]),
                "min_idx": wall_metrics(agg_counts["min_idx"], agg_bounces["min_idx"]),
                "max_idx": wall_metrics(agg_counts["max_idx"], agg_bounces["max_idx"]),
            })

    # Aggregate, ensemble, and per-orbit wall metrics
    aggregate_walls = {r: wall_metrics(agg_counts[r], agg_bounces[r]) for r in rules}
    ensemble_10x2000_walls = {r: wall_metrics(ens_counts[r], ens_bounces[r]) for r in rules}
    per_orbit_walls = {
        orb: {r: wall_metrics(orbit_counts[orb][r], orbit_bounces[orb][r]) for r in rules}
        for orb in orbits_map
    }

    # Lambda_bounce and lambda_epoch summary across the 13 outward walks
    walk_lb = [w["lambda_bounce"] for w in walk_records]
    per_orbit_lambda = {}
    for orb in orbits_map:
        sub = [w for w in walk_records if w["orbit"] == orb]
        lbs = [w["lambda_bounce"] for w in sub]
        les_mp = [w["rules"]["max_pair"]["lambda_epoch"] for w in sub]
        les_min = [w["rules"]["min_idx"]["lambda_epoch"] for w in sub]
        per_orbit_lambda[orb] = {
            "count": len(sub),
            "total_bounces": sum(w["bounces"] for w in sub),
            "lambda_bounce_mean": round(sum(lbs) / len(lbs), 8),
            "lambda_bounce_min": round(min(lbs), 8),
            "lambda_bounce_max": round(max(lbs), 8),
            "lambda_epoch_max_pair_mean": round(sum(les_mp) / len(les_mp), 6),
            "lambda_epoch_min_idx_mean": round(sum(les_min) / len(les_min), 6),
        }

    # ------------------------------------------------------------------
    # PART 2: Periodic generators (T10, D10, Fib_boost) & random web vectors
    # ------------------------------------------------------------------
    F9_idx = [2, 1, 4, 6, 8]
    G9_idx = [0, 3, 5, 7]
    M_F9 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for idx in F9_idx:
        M_F9 = mat_mul(mat_of_e10(lambda v, idx=idx: mirror_node10(C10, idx, v)), M_F9)
    M_G9 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    for idx in G9_idx:
        M_G9 = mat_mul(mat_of_e10(lambda v, idx=idx: mirror_node10(C10, idx, v)), M_G9)
    M_T9 = mat_mul(M_G9, M_F9)
    M_s10 = mat_of_e10(lambda v: mirror_node10(C10, 9, v))
    M_T10 = mat_mul(M_s10, M_T9)
    M_D10 = mat_mul(M_s10, mat_pow(M_T9, 30))

    r0 = e8.node(0)
    a1_vec = from_web(r0, 0, 1)
    a2_vec = from_web(e8.neg(r0), 1, 0)
    M_Fib = mat_of_e10(lambda v: mirror_root10(C10, a1_vec, mirror_root10(C10, a2_vec, v)))

    periodic_results = {}
    periodic_specs = [
        ("T10_on_w9", M_T10, "w9", [10, 20, 40, 80, 120, 200]),
        ("T10_on_w1", M_T10, "w1", [20, 60, 120]),
        ("T10_on_w4", M_T10, "w4", [20, 60, 120]),
        ("D10_on_w9", M_D10, "w9", [1, 2, 5, 10, 15, 20]),
        ("Fib_boost_on_w9", M_Fib, "w9", [1, 3, 6, 10, 15, 20]),
        ("Fib_boost_on_w1", M_Fib, "w1", [3, 6, 15]),
    ]

    for pname, M_op, orb_name, ns in periodic_specs:
        v0, m2, L0 = orbits_map[orb_name]
        entries = []
        for n in ns:
            Mn = mat_pow(M_op, n)
            vn = mat_vec(Mn, v0)
            _, Ln, fn = to_web(vn)
            res_mp = billiard_reduce(C10, adj10, vn, strategy="max_pair", max_steps=100000, track_swaps=False)
            res_min = billiard_reduce(C10, adj10, vn, strategy="min_idx", max_steps=100000, track_swaps=False)
            assert res_mp["v0"] == v0 and res_min["v0"] == v0
            assert res_mp["bounces"] == res_min["bounces"]
            B = res_mp["bounces"]
            ln_ratio = math.log(Ln) - math.log(L0)
            lb = ln_ratio / B if B > 0 else 0.0
            s10_mp = res_mp["s10_bounces"]
            s10_min = res_min["s10_bounces"]
            entries.append({
                "n": n,
                "bounces": B,
                "ln_L_over_L0": round(ln_ratio, 6),
                "lambda_bounce": round(lb, 8),
                "max_pair_s10": s10_mp,
                "min_idx_s10": s10_min,
                "lambda_epoch_max_pair": round(ln_ratio / s10_mp, 6) if s10_mp > 0 else None,
                "lambda_epoch_min_idx": round(ln_ratio / s10_min, 6) if s10_min > 0 else None,
            })
        periodic_results[pname] = entries

    # Theoretical asymptotic rates for T10, D10, Fib_boost
    # Fib_boost exact eigenvalue is phi^4 = ((1 + sqrt(5))/2)^4 = (7 + 3*sqrt(5))/2
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    fib_lambda_exact_approx = phi ** 4
    fib_lb_asymp = math.log(fib_lambda_exact_approx) / 118.0
    # For T10 and D10, obtain high-precision spectral radius from power ratio at high n
    v_t500 = mat_vec(mat_pow(M_T10, 500), v_w9)
    v_t501 = mat_vec(M_T10, v_t500)
    t10_lambda_approx = math.exp(math.log(to_web(v_t501)[1]) - math.log(to_web(v_t500)[1]))
    t10_lb_asymp = math.log(t10_lambda_approx) / 10.0

    v_d30 = mat_vec(mat_pow(M_D10, 30), v_w9)
    v_d31 = mat_vec(M_D10, v_d30)
    d10_lambda_approx = math.exp(math.log(to_web(v_d31)[1]) - math.log(to_web(v_d30)[1]))
    d10_lb_asymp = math.log(d10_lambda_approx) / 271.0

    # Random web vectors (x, L, f) at L, f in [10^4, 10^6] and M^2 in [2, 42]
    rng_web = random.Random(152899)
    web_vectors = []
    seen_web = set()
    for trial in range(5000):
        amp = rng_web.randint(15000, 90000)
        x = tuple(rng_web.randint(-amp, amp) for _ in range(8))
        hx = half_sq8(x)
        if hx < 10 ** 8:
            continue
        m_web = rng_web.randint(1, 21)
        tot = hx + m_web
        divs = divisors_in_range(tot, 10000, 1000000, rng_web)
        valid_Ls = [d for d in divs if 10000 <= tot // d <= 1000000]
        if not valid_Ls:
            continue
        L = rng_web.choice(valid_Ls)
        f = tot // L
        v_web = from_web(x, L, f)
        if v_web in seen_web:
            continue
        seen_web.add(v_web)
        res_mp = billiard_reduce(C10, adj10, v_web, strategy="max_pair", max_steps=100000, track_swaps=False)
        res_min = billiard_reduce(C10, adj10, v_web, strategy="min_idx", max_steps=100000, track_swaps=False)
        res_max = billiard_reduce(C10, adj10, v_web, strategy="max_idx", max_steps=100000, track_swaps=False)
        assert res_mp["v0"] == res_min["v0"] == res_max["v0"]
        assert res_mp["bounces"] == res_min["bounces"] == res_max["bounces"]
        v0_web = res_mp["v0"]
        L0_web = to_web(v0_web)[1]
        B = res_mp["bounces"]
        ln_ratio = math.log(L) - math.log(L0_web)
        web_vectors.append({
            "idx": len(web_vectors) + 1,
            "M2": 2 * m_web,
            "L": L,
            "f": f,
            "L0": L0_web,
            "bounces": B,
            "ln_L_over_L0": round(ln_ratio, 6),
            "lambda_bounce": round(ln_ratio / B, 8),
            "max_pair_s10": res_mp["s10_bounces"],
            "min_idx_s10": res_min["s10_bounces"],
            "lambda_epoch_max_pair": round(ln_ratio / res_mp["s10_bounces"], 6) if res_mp["s10_bounces"] > 0 else None,
            "lambda_epoch_min_idx": round(ln_ratio / res_min["s10_bounces"], 6) if res_min["s10_bounces"] > 0 else None,
        })
        if len(web_vectors) >= 10:
            break

    assert len(web_vectors) == 10, f"Only found {len(web_vectors)} random web vectors"

    # ------------------------------------------------------------------
    # PART 3: Epoch length distribution & Kasner swap L/f behavior
    # ------------------------------------------------------------------
    epoch_distributions = {}
    swap_distributions = {}
    for rule in rules:
        epoch_distributions[rule] = {
            "interior_epochs": dist_summary(interior_epochs_all[rule]),
            "all_epochs": dist_summary(all_epochs_all[rule]),
        }
        sw_vals = s10_swap_ln_ratios[rule]
        pairs = swap_next_epoch_pairs[rule]
        # Pearson correlation between ln(L/f)_before_s10 and next E9 epoch length
        n_p = len(pairs)
        mx = sum(a for a, _ in pairs) / n_p
        my = sum(b for _, b in pairs) / n_p
        cov = sum((a - mx) * (b - my) for a, b in pairs) / n_p
        sx = math.sqrt(sum((a - mx) ** 2 for a, _ in pairs) / n_p)
        sy = math.sqrt(sum((b - my) ** 2 for _, b in pairs) / n_p)
        corr = cov / (sx * sy) if sx > 0 and sy > 0 else 0.0

        # Also compare next epoch length for top quartile vs bottom quartile of ln(L/f)
        sorted_pairs = sorted(pairs, key=lambda t: t[0])
        q_sz = max(1, n_p // 4)
        low_q_mean = sum(b for _, b in sorted_pairs[:q_sz]) / q_sz
        high_q_mean = sum(b for _, b in sorted_pairs[-q_sz:]) / q_sz

        swap_distributions[rule] = {
            "ln_L_over_f_before_s10": dist_summary(sw_vals),
            "median_L_over_f_before_s10_approx": round(math.exp(quantile(sorted(sw_vals), 0.50)), 4),
            "mean_exp_p90_L_over_f_approx": round(math.exp(quantile(sorted(sw_vals), 0.90)), 4),
            "corr_ln_Lf_vs_next_epoch": round(corr, 4),
            "bottom_quartile_ln_Lf_next_epoch_mean": round(low_q_mean, 3),
            "top_quartile_ln_Lf_next_epoch_mean": round(high_q_mean, 3),
        }

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {
            "run": 1528,
            "elapsed_sec": elapsed,
            "total_outward_walk_bounces": agg_bounces["max_pair"],
            "num_walks": len(walk_records),
            "num_web_vectors": len(web_vectors),
        },
        "part1_wall_frequencies": {
            "delta_over_30_pcts": [round(100.0 * d / 30.0, 4) for d in stack.DELTA],
            "aggregate_34000_bounces": aggregate_walls,
            "ensemble_10x2000_bounces": ensemble_10x2000_walls,
            "per_orbit_walls": per_orbit_walls,
            "cumulative_checkpoints": cumulative_checkpoints,
            "walks": walk_records,
        },
        "part2_lyapunov_stretch_shape_not_result": {
            "periodic_asymptotic_rates": {
                "T10_lambda_approx": round(t10_lambda_approx, 9),
                "T10_lambda_bounce_asymp": round(t10_lb_asymp, 8),
                "D10_lambda_approx": round(d10_lambda_approx, 8),
                "D10_lambda_bounce_asymp": round(d10_lb_asymp, 8),
                "Fib_boost_lambda_approx": round(fib_lambda_exact_approx, 9),
                "Fib_boost_lambda_bounce_asymp": round(fib_lb_asymp, 8),
            },
            "periodic_trajectories": periodic_results,
            "outward_walks_lambda_bounce_summary": {
                "mean": round(sum(walk_lb) / len(walk_lb), 8),
                "std": round(math.sqrt(sum((x - sum(walk_lb) / len(walk_lb)) ** 2 for x in walk_lb) / len(walk_lb)), 8),
                "min": round(min(walk_lb), 8),
                "max": round(max(walk_lb), 8),
            },
            "outward_walks_per_orbit": per_orbit_lambda,
            "random_web_vectors_1e4_1e6": web_vectors,
            "random_web_lambda_bounce_mean": round(sum(w["lambda_bounce"] for w in web_vectors) / len(web_vectors), 8),
            "random_web_lambda_bounce_min": round(min(w["lambda_bounce"] for w in web_vectors), 8),
            "random_web_lambda_bounce_max": round(max(w["lambda_bounce"] for w in web_vectors), 8),
        },
        "part3_epochs_and_cusp_excursions_shape_not_result": {
            "epoch_distributions": epoch_distributions,
            "s10_swap_distributions": swap_distributions,
            "epoch_Lf_trace_verification": epoch_trace_check,
        },
    }

    with open("sims/run1528/results.json", "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)

    # Concise stdout verification report
    print(f"Run 1528 completed in {elapsed}s | total outward bounces = {agg_bounces['max_pair']}")
    print("\n--- PART 1: Aggregate wall frequencies (34,000 bounces) vs DELTA/30 ---")
    print("DELTA/30 (%):", results["part1_wall_frequencies"]["delta_over_30_pcts"])
    for rule in rules:
        wm = aggregate_walls[rule]
        print(
            f"{rule:8s}: pcts={wm['wall_pcts_approx']} | "
            f"L1(cond_E9, DELTA/30)={wm['l1_dist_cond_e9_vs_delta30_approx']} | "
            f"Linf={wm['linf_dist_cond_e9_vs_delta30_approx']}"
        )
    print("\nCumulative L1(cond_E9, DELTA/30) under max_pair:")
    for cp in cumulative_checkpoints:
        mp = cp["max_pair"]
        print(
            f"  B={cp['aggregate_bounces']:5d}: s4={mp['wall_pcts_approx'][3]:.3f}%, "
            f"s10={mp['wall_pcts_approx'][9]:.3f}%, L1={mp['l1_dist_cond_e9_vs_delta30_approx']:.5f}"
        )

    print("\n--- PART 2: Hyperbolic stretch rates (shape, not a result) ---")
    pa = results["part2_lyapunov_stretch_shape_not_result"]["periodic_asymptotic_rates"]
    print("Periodic asymptotics:", pa)
    print("Outward walks lambda_bounce:", results["part2_lyapunov_stretch_shape_not_result"]["outward_walks_lambda_bounce_summary"])
    for orb, info in per_orbit_lambda.items():
        print(
            f"  {orb}: lb_mean={info['lambda_bounce_mean']:.6f} [{info['lambda_bounce_min']:.6f}, {info['lambda_bounce_max']:.6f}] | "
            f"le_mp={info['lambda_epoch_max_pair_mean']:.4f}, le_min={info['lambda_epoch_min_idx_mean']:.4f}"
        )
    print(
        f"Random web (1e4..1e6, n=10): B={[w['bounces'] for w in web_vectors]}, "
        f"lb_mean={results['part2_lyapunov_stretch_shape_not_result']['random_web_lambda_bounce_mean']:.6f}"
    )

    print("\n--- PART 3: Interior E9 epoch lengths & s10 Kasner swap (shape, not a result) ---")
    for rule in ("max_pair", "min_idx", "max_idx"):
        ed = epoch_distributions[rule]["interior_epochs"]
        sd = swap_distributions[rule]
        print(
            f"{rule:8s}: n={ed['count']}, min={ed['min']}, p10={ed['p10']}, p25={ed['p25']}, "
            f"p50={ed['p50_median']}, p75={ed['p75']}, p90={ed['p90']}, p95={ed['p95']}, "
            f"p99={ed['p99']}, max={ed['max']}, mean={ed['mean']}, std={ed['std']}, "
            f"std/mean={ed['std_over_mean']}, >=100:{ed['count_ge_100']}, >=200:{ed['count_ge_200']}, >=500:{ed['count_ge_500']}"
        )
        print(
            f"          s10 swap ln(L/f): median={sd['ln_L_over_f_before_s10']['p50_median']} "
            f"(L/f~{sd['median_L_over_f_before_s10_approx']}), p90={sd['ln_L_over_f_before_s10']['p90']}, "
            f"corr(ln(L/f), next_ep)={sd['corr_ln_Lf_vs_next_epoch']}"
        )


if __name__ == "__main__":
    main()
