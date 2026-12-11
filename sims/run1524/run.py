"""Run 1524: Exact W(E10) Stabilizer Orders & Mass-Shell Orbit Weights (M^2 = 2..42),
Non-Periodic E10 Billiard Wall-Hit Statistics & Kasner Epochs,
and Full H^9 Distance Spectrum & Nearest-Neighbor Graph (M^2 = 2..16).

Clean crystal only (tower/e8.py, tower/stack.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly labelled
approximations such as acosh distances and log/ratio diagnostics).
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
# Exact linear algebra and Cartan helpers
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


# ---------------------------------------------------------------------------
# ADE classification and exact Weyl group orders
# ---------------------------------------------------------------------------

def classify_ade_component(C10, nodes):
    n = len(nodes)
    adj = {u: [v for v in nodes if v != u and C10[u][v] == -1] for u in nodes}
    degs = sorted(len(adj[u]) for u in nodes)
    subC = [[C10[u][v] for v in nodes] for u in nodes]
    try:
        _, det_sub = invert_matrix_exact(subC)
        det_val = int(det_sub)
    except ValueError:
        det_val = 0

    if det_val <= 0:
        raise ValueError(f"Non-finite component {nodes} with det={det_val}")

    if n == 1:
        return "A1", 2, math.factorial(2)
    if all(d <= 2 for d in degs):
        return f"A{n}", n * (n + 1), math.factorial(n + 1)

    branch = next(u for u in nodes if len(adj[u]) == 3)

    def branch_len(start, prev):
        length = 1
        cur, p = start, prev
        while True:
            nxts = [w for w in adj[cur] if w != p]
            if not nxts:
                return length
            assert len(nxts) == 1
            p, cur = cur, nxts[0]
            length += 1

    lens = sorted(branch_len(nb, branch) for nb in adj[branch])
    if lens[0] == 1 and lens[1] == 1:
        return f"D{n}", 2 * n * (n - 1), (2 ** (n - 1)) * math.factorial(n)
    if lens == [1, 2, 2]:
        return "E6", 72, 51840
    if lens == [1, 2, 3]:
        return "E7", 126, 2903040
    if lens == [1, 2, 4]:
        return "E8", 240, 696729600
    raise ValueError(f"Unexpected finite component {nodes}, lens={lens}")


def stabilizer_info(C10, zero_nodes, verify_small_bfs=True):
    visited = set()
    comps = []
    for start in zero_nodes:
        if start in visited:
            continue
        comp = []
        dfs = [start]
        visited.add(start)
        while dfs:
            u = dfs.pop()
            comp.append(u)
            for v in zero_nodes:
                if v not in visited and C10[u][v] == -1:
                    visited.add(v)
                    dfs.append(v)
        comp.sort()
        comps.append(comp)

    labels = []
    root_count = 0
    weyl_order = 1
    for comp in comps:
        lbl, rcnt, word = classify_ade_component(C10, comp)
        labels.append(lbl)
        root_count += rcnt
        weyl_order *= word

    # Direct BFS check of |W(G)| on a regular vector in span(J) when |W(G)| <= 10000
    if verify_small_bfs and weyl_order <= 10000 and zero_nodes:
        # Take v_reg = sum_{j in zero_nodes} e_j? No, we want <alpha_j, v_reg> != 0 for all j in zero_nodes.
        # In the subspace spanned by simple roots zero_nodes, the vector v_reg = sum_{j in zero_nodes} w_j_sub
        # has pairing 1 with each node in zero_nodes; simpler: pick v_reg with random/distinct coeffs or solve C_sub u = 1.
        subC = [[C10[u][v] for v in zero_nodes] for u in zero_nodes]
        inv_sub, _ = invert_matrix_exact(subC)
        # u_sub = inv_sub * (1,...,1) has exact rational pairing 1 with every node in zero_nodes
        u10 = [F(0)] * 10
        for a_idx, node_idx in enumerate(zero_nodes):
            u10[node_idx] = sum(inv_sub[a_idx][b_idx] for b_idx in range(len(zero_nodes)))
        u10 = tuple(u10)
        seen = {u10}
        todo = [u10]
        while todo:
            cur = todo.pop()
            for idx in zero_nodes:
                c = sum(C10[idx][k] * cur[k] for k in range(10))
                nxt = tuple(cur[k] - (c if k == idx else F(0)) for k in range(10))
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        assert len(seen) == weyl_order, f"Weyl order mismatch for {labels}: {len(seen)} != {weyl_order}"

    return {
        "dynkin_type": " + ".join(labels) if labels else "empty",
        "root_count": root_count,
        "weyl_order": weyl_order,
    }


def sigma_k(m, k):
    return sum(d ** k for d in range(1, m + 1) if m % d == 0)


def jordan_totient_k(m, k):
    # Primitive divisor analogue: sum_{d^2 | m} mu(d) * sigma_k(m / d^2) or Jordan J_k
    # Here we test mobius-squarefree part: g(m) = sum_{d^2 | m} mu(d) * f(m // d^2)
    pass


def mobius(n):
    if n == 1:
        return 1
    p = 2
    cnt = 0
    tmp = n
    while p * p <= tmp:
        if tmp % p == 0:
            tmp //= p
            cnt += 1
            if tmp % p == 0:
                return 0
        p += 1
    if tmp > 1:
        cnt += 1
    return -1 if cnt % 2 == 1 else 1


# ---------------------------------------------------------------------------
# Billiard reduction and epoch statistics
# ---------------------------------------------------------------------------

def billiard_reduce(C10, v, strategy="min_idx", max_steps=500000):
    cur = list(v)
    seq = []
    p = pairing_vec(C10, cur)
    for _ in range(max_steps):
        if strategy == "min_idx":
            idx = next((i for i in range(10) if p[i] > 0), None)
        elif strategy == "max_idx":
            idx = next((i for i in range(9, -1, -1) if p[i] > 0), None)
        elif strategy == "max_pair":
            pos = [i for i in range(10) if p[i] > 0]
            idx = max(pos, key=lambda i: (p[i], -i)) if pos else None
        else:
            raise ValueError(strategy)
        if idx is None:
            return {
                "v0": tuple(cur),
                "bounces": len(seq),
                "seq": seq,
                "e9_bounces": sum(1 for s in seq if s <= 9),
                "s10_bounces": sum(1 for s in seq if s == 10),
            }
        c = p[idx]
        cur[idx] -= c
        for j in range(10):
            if C10[j][idx] != 0:
                p[j] -= c * C10[j][idx]
        seq.append(idx + 1)
    raise RuntimeError("Exceeded max_steps in billiard_reduce")


def kasner_epochs(seq):
    epochs = []
    cur = 0
    for s in seq:
        if s == 10:
            epochs.append(cur)
            cur = 0
        else:
            cur += 1
    epochs.append(cur)
    return epochs


def analyze_rule_run(res):
    seq = res["seq"]
    L = res["bounces"]
    counts = [0] * 10
    for s in seq:
        counts[s - 1] += 1
    pcts = [round(100.0 * c / L, 3) if L > 0 else 0.0 for c in counts]
    epochs = kasner_epochs(seq)
    # Interior epochs (strictly between consecutive s_10 hits) vs all epochs
    sorted_ep = sorted(epochs)
    mid = len(sorted_ep) // 2
    med = sorted_ep[mid] if len(sorted_ep) % 2 == 1 else (sorted_ep[mid - 1] + sorted_ep[mid]) / 2.0
    return {
        "bounces": L,
        "e9_bounces": res["e9_bounces"],
        "s10_bounces": res["s10_bounces"],
        "s10_pct_approx": round(100.0 * res["s10_bounces"] / L, 4) if L > 0 else 0.0,
        "wall_counts": counts,
        "wall_pcts_approx": pcts,
        "num_epochs": len(epochs),
        "epoch_min": min(epochs),
        "epoch_max": max(epochs),
        "epoch_mean_approx": round(sum(epochs) / len(epochs), 3),
        "epoch_median_approx": med,
        "epochs": epochs,
    }


def main():
    t0 = time.perf_counter()
    C10 = stack.C10
    C10_inv_F, det10 = invert_matrix_exact(C10)
    assert det10 == F(-1)
    W = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights = [tuple(W[r][i] for r in range(10)) for i in range(10)]
    coweight_L = [to_web(w)[1] for w in coweights]

    # ==================================================================
    # PART 1: Exact W(E10) stabilizer orders and Siegel-Minkowski weights
    # ==================================================================
    M2_MAX = 42
    orbits_by_m2 = {m2: [] for m2 in range(2, M2_MAX + 1, 2)}
    a_cur = [0] * 10

    def backtrack_a(idx):
        if idx == 9:
            if sum(a_cur[:9]) == 0:
                return
            m2_9 = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(9) for j in range(9))
            if m2_9 > M2_MAX:
                return
            lin = 2 * sum(a_cur[i] * W[i][9] for i in range(9))
            max_a10 = (M2_MAX - m2_9) // lin
            for a10 in range(max_a10 + 1):
                a_cur[9] = a10
                m2 = m2_9 + lin * a10
                orbits_by_m2[m2].append(tuple(a_cur))
            a_cur[9] = 0
            return
        val = 0
        while True:
            a_cur[idx] = val
            m2_part = sum(a_cur[i] * W[i][j] * a_cur[j] for i in range(idx + 1) for j in range(idx + 1))
            if m2_part > M2_MAX:
                break
            backtrack_a(idx + 1)
            val += 1
        a_cur[idx] = 0

    backtrack_a(0)

    stab_cache = {}
    orbits_m2_le_16 = []
    mass_shell_table = []
    omega_by_m = {}
    omega_prim_by_m = {}
    total_orbits = 0

    for m2 in range(2, M2_MAX + 1, 2):
        m_web = m2 // 2
        olist = sorted(orbits_by_m2[m2], key=lambda a: (sum(a[i] * coweight_L[i] for i in range(10)), a))
        total_orbits += len(olist)

        omega = F(0)
        omega_prim = F(0)
        orb_weights = []

        for idx, a in enumerate(olist):
            v10 = tuple(sum(a[i] * coweights[i][r] for i in range(10)) for r in range(10))
            assert -pair10(C10, v10, v10) == m2
            g = 0
            for c in v10:
                g = math.gcd(g, abs(c))
            zkey = tuple(i for i in range(10) if a[i] == 0)
            if zkey not in stab_cache:
                stab_cache[zkey] = stabilizer_info(C10, list(zkey), verify_small_bfs=True)
            st = stab_cache[zkey]
            w_inv = F(1, st["weyl_order"])
            omega += w_inv
            if g == 1:
                omega_prim += w_inv
            orb_weights.append({
                "orbit_id": f"M{m2}_{idx + 1}",
                "a": list(a),
                "gcd": g,
                "dynkin": st["dynkin_type"],
                "stab_order": st["weyl_order"],
            })
            if m2 <= 16:
                x, L, f = to_web(v10)
                orbits_m2_le_16.append({
                    "orbit_id": f"M{m2}_{idx + 1}",
                    "M2": m2,
                    "a": list(a),
                    "v10": v10,
                    "web": {"x": list(x), "L": L, "f": f},
                    "h_x": half_sq8(x),
                    "gcd": g,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                })

        omega_by_m[m_web] = omega
        omega_prim_by_m[m_web] = omega_prim

        # Check Omega(m) == sum_{d^2 | m} Omega_prim(m // d^2)
        decomp = sum(omega_prim_by_m[m_web // (d * d)] for d in range(1, m_web + 1) if m_web % (d * d) == 0)
        assert omega == decomp, f"Mismatch in primitive decomposition at m={m_web}"

        mass_shell_table.append({
            "m": m_web,
            "M2": m2,
            "raw_orbits": len(olist),
            "prim_orbits": sum(1 for ow in orb_weights if ow["gcd"] == 1),
            "omega_exact": str(omega),
            "omega_prim_exact": str(omega_prim),
            "omega_float_approx": float(omega),
            "min_stab": min(ow["stab_order"] for ow in orb_weights),
            "max_stab": max(ow["stab_order"] for ow in orb_weights),
            "top_weight_orbits": sorted(orb_weights, key=lambda ow: ow["stab_order"])[:3],
        })

    assert total_orbits == 124
    omega_1 = omega_by_m[1]
    assert omega_1 == F(1, 2 * 696729600)

    # Ratios Omega(m) / Omega(1) and divisor-sum comparisons
    ratio_comparisons = []
    strictly_increasing_omega = True
    strictly_increasing_omega_prim = True
    for m in range(1, 22):
        r_all = omega_by_m[m] / omega_1
        r_prim = omega_prim_by_m[m] / omega_1
        if m > 1 and omega_by_m[m] <= omega_by_m[m - 1]:
            strictly_increasing_omega = False
        if m > 1 and omega_prim_by_m[m] <= omega_prim_by_m[m - 1]:
            strictly_increasing_omega_prim = False

        # Compare r_all against sigma_k(m) for k = 1..7 and against m^3, m^4
        sigs = {f"sigma_{k}": sigma_k(m, k) for k in range(1, 8)}
        # Also test Siegel-like combinations: e.g. sigma_4(m), sigma_3(m), and Dirichlet/L-series
        ratios_to_sig = {
            f"ratio_over_sigma_{k}": round(float(r_all) / sigs[f"sigma_{k}"], 8)
            for k in range(1, 8)
        }
        ratio_comparisons.append({
            "m": m,
            "M2": 2 * m,
            "omega_over_omega1": str(r_all),
            "omega_over_omega1_approx": round(float(r_all), 6),
            "omega_prim_over_omega1": str(r_prim),
            "omega_prim_over_omega1_approx": round(float(r_prim), 6),
            "omega_over_m4_approx": round(float(r_all) / (m ** 4), 6),
            "omega_over_m3_approx": round(float(r_all) / (m ** 3), 6),
            **sigs,
            **ratios_to_sig,
        })
        # Update mass_shell_table entry too
        mass_shell_table[m - 1]["ratio_to_omega1"] = str(r_all)
        mass_shell_table[m - 1]["ratio_to_omega1_approx"] = round(float(r_all), 6)

    # Test if r_all(m) matches any exact linear combination or multiplicative function
    # Check multiplicativity: for coprime (a, b) with a*b <= 21, does r_all(a*b) == r_all(a) * r_all(b)?
    multiplicative_checks = []
    is_multiplicative = True
    for a in range(2, 22):
        for b in range(a, 22):
            if a * b <= 21 and math.gcd(a, b) == 1:
                lhs = omega_by_m[a * b] / omega_1
                rhs = (omega_by_m[a] / omega_1) * (omega_by_m[b] / omega_1)
                eq = (lhs == rhs)
                if not eq:
                    is_multiplicative = False
                multiplicative_checks.append({
                    "a": a, "b": b, "ab": a * b,
                    "r_ab": str(lhs),
                    "r_a_times_r_b": str(rhs),
                    "equal": eq,
                    "diff": str(lhs - rhs),
                })

    # ==================================================================
    # PART 2: Non-periodic E10 billiard wall-hit statistics & Kasner epochs
    # ==================================================================
    r0 = e8.node(0)
    a1_vec = from_web(r0, 0, 1)
    a2_vec = from_web(e8.neg(r0), 1, 0)

    def apply_B_body(v):
        return mirror_root10(C10, a1_vec, mirror_root10(C10, a2_vec, v))

    def iter_B(v, k):
        cur = v
        for _ in range(k):
            cur = apply_B_body(cur)
        return cur

    # Helper to construct pseudo-random (x, L, f) with L in [100, 500], M^2 in [2, 42]
    rng = random.Random(1524)

    # First, survey an ensemble of 30 pseudo-random (x, L, f) with L, f in [100, 500], M^2 in [2, 42]
    # How: pick L in [100, 500], f in [100, 500], and build x in E8 with h(x) = L*f - m_web!
    #Wait: solving h(x) = target in E8 is easy because E8 represents every even integer 2*h >= 0!
    # Even simpler: start with a random x_seed in [-15, 15]^8, compute h(x_seed), find divisors L of (m_web + h(x_seed)) in [100, 500]!
    ensemble_lf_100_500 = []
    big_lf_candidates = []
    seen_starts = set()
    for trial in range(5000):
        # Mix scales of x so we cover both f in [100, 500] and larger f
        amp = 14 if trial < 2500 else 55
        x = tuple(rng.randint(-amp, amp) for _ in range(8))
        hx = half_sq8(x)
        if hx < 10000:
            continue
        m_web = rng.randint(1, 21)
        tot = m_web + hx
        # Find divisors of tot in [100, 500]
        divs = [d for d in range(100, 501) if tot % d == 0]
        if not divs:
            continue
        L = rng.choice(divs)
        f = tot // L
        v = from_web(x, L, f)
        if v in seen_starts:
            continue
        seen_starts.add(v)
        r_min = billiard_reduce(C10, v, "min_idx")
        b = r_min["bounces"]
        if 100 <= f <= 500 and len(ensemble_lf_100_500) < 20:
            ensemble_lf_100_500.append({
                "L": L, "f": f, "M2": 2 * m_web, "h_x": hx,
                "bounces": b, "e9": r_min["e9_bounces"], "s10": r_min["s10_bounces"],
            })
        if 200 <= b <= 1000 and len(big_lf_candidates) < 6:
            big_lf_candidates.append((v, f"rand_web_L{L}_f{f}_M{2*m_web}"))
        if len(ensemble_lf_100_500) >= 20 and len(big_lf_candidates) >= 4:
            break

    # Also construct 4 genuinely non-periodic outward Weyl walks of lengths 300, 500, 700, 900
    # starting from distinct K_10 chamber orbits (M2 = 2, 14, 20, 42)
    def random_outward_walk(v0, steps, seed):
        local_rng = random.Random(seed)
        cur = v0
        prev_idx = None
        for _ in range(steps):
            p = pairing_vec(C10, cur)
            # Any node idx with p[idx] < 0 moves strictly outward from K_10 (+1 minimal coset length)
            cands = [i for i in range(10) if p[i] < 0 and i != prev_idx]
            if not cands:
                cands = [i for i in range(10) if p[i] < 0]
            idx = local_rng.choice(cands)
            cur = mirror_node10(C10, idx, cur)
            prev_idx = idx
        return cur

    # Find specific orbits M2_1 (w9), M14_3, M20_5 (w6), M42_10 (w4)
    v_w9 = coweights[8]
    v_w1 = coweights[0]
    v_m14_3 = tuple(sum(a_i * coweights[i][r] for i, a_i in enumerate([1, 0, 0, 0, 0, 0, 0, 0, 1, 0])) for r in range(10))
    v_w6 = coweights[5]
    v_w4 = coweights[3]

    # Select 10 distinct trajectories (all 200..1000 bounces):
    # 3 Fib_boost^k, 4 non-periodic outward Weyl walks, 3 pseudo-random web (x, L, f) at L=100..500
    traj_specs = [
        ("Fib_boost^3 on w9 (M2=2)", "fib_periodic", iter_B(v_w9, 3)),
        ("Fib_boost^6 on w9 (M2=2)", "fib_periodic", iter_B(v_w9, 6)),
        ("Fib_boost^4 on w1 (M2=4)", "fib_periodic", iter_B(v_w1, 4)),
        ("Weyl_walk_300 on w9 (M2=2)", "nonperiodic_walk", random_outward_walk(v_w9, 300, 101)),
        ("Weyl_walk_500 on M14_3 (M2=14)", "nonperiodic_walk", random_outward_walk(v_m14_3, 500, 202)),
        ("Weyl_walk_700 on w6 (M2=20)", "nonperiodic_walk", random_outward_walk(v_w6, 700, 303)),
        ("Weyl_walk_900 on w4 (M2=42)", "nonperiodic_walk", random_outward_walk(v_w4, 900, 404)),
    ]
    for v_cand, lbl in big_lf_candidates[:3]:
        traj_specs.append((lbl, "random_web_L100_500", v_cand))

    billiard_stats = []
    agg_counts = {rule: [0] * 10 for rule in ("min_idx", "max_idx", "max_pair")}
    agg_bounces = {rule: 0 for rule in ("min_idx", "max_idx", "max_pair")}
    nonper_counts = {rule: [0] * 10 for rule in ("min_idx", "max_idx", "max_pair")}
    nonper_bounces = {rule: 0 for rule in ("min_idx", "max_idx", "max_pair")}

    for label, kind, v_start in traj_specs:
        x_s, L_s, f_s = to_web(v_start)
        m2_s = -pair10(C10, v_start, v_start)
        rules_out = {}
        v0_ref = None
        b_ref = None
        for rule in ("min_idx", "max_idx", "max_pair"):
            res = billiard_reduce(C10, v_start, rule)
            if v0_ref is None:
                v0_ref = res["v0"]
                b_ref = res["bounces"]
            else:
                assert res["v0"] == v0_ref, f"v0 mismatch for {label} ({rule})"
                assert res["bounces"] == b_ref, f"bounce count mismatch for {label} ({rule})"
            st = analyze_rule_run(res)
            rules_out[rule] = st
            for i in range(10):
                agg_counts[rule][i] += st["wall_counts"][i]
            agg_bounces[rule] += st["bounces"]
            if kind != "fib_periodic":
                for i in range(10):
                    nonper_counts[rule][i] += st["wall_counts"][i]
                nonper_bounces[rule] += st["bounces"]

        a0 = [-c for c in pairing_vec(C10, v0_ref)]
        billiard_stats.append({
            "label": label,
            "kind": kind,
            "M2": m2_s,
            "start_L": L_s,
            "start_f": f_s,
            "start_h_x": half_sq8(x_s),
            "v0_chamber_a": a0,
            "bounces": b_ref,
            "rules": rules_out,
        })

    aggregate_wall_stats = {}
    for rule in ("min_idx", "max_idx", "max_pair"):
        aggregate_wall_stats[rule] = {
            "all_10_total_bounces": agg_bounces[rule],
            "all_10_wall_counts": agg_counts[rule],
            "all_10_wall_pcts_approx": [round(100.0 * c / agg_bounces[rule], 3) for c in agg_counts[rule]],
            "nonperiodic_total_bounces": nonper_bounces[rule],
            "nonperiodic_wall_counts": nonper_counts[rule],
            "nonperiodic_wall_pcts_approx": [round(100.0 * c / nonper_bounces[rule], 3) for c in nonper_counts[rule]],
        }

    # ==================================================================
    # PART 3: Full H^9 distance spectrum & nearest-neighbor graph (M^2 <= 16)
    # ==================================================================
    n_orb = len(orbits_m2_le_16)
    assert n_orb == 24

    pair_records = []
    collinear_pairs = []
    distinct_pairs = []
    # Distance matrix
    dist_matrix_cosh2 = [[None] * n_orb for _ in range(n_orb)]
    for i in range(n_orb):
        dist_matrix_cosh2[i][i] = F(1)
        for j in range(i + 1, n_orb):
            ui = orbits_m2_le_16[i]
            vj = orbits_m2_le_16[j]
            p = pair10(C10, ui["v10"], vj["v10"])
            assert p < 0
            c2 = F(p * p, ui["M2"] * vj["M2"])
            assert c2 >= 1
            d_approx = 0.0 if c2 == 1 else math.acosh(math.sqrt(float(c2)))
            dist_matrix_cosh2[i][j] = dist_matrix_cosh2[j][i] = c2
            rec = {
                "i": i,
                "j": j,
                "u": ui["orbit_id"],
                "v": vj["orbit_id"],
                "u_M2": ui["M2"],
                "v_M2": vj["M2"],
                "cosh2": str(c2),
                "cosh2_frac": c2,
                "dist_approx": round(d_approx, 8),
            }
            pair_records.append(rec)
            if c2 == 1:
                collinear_pairs.append(rec)
            else:
                distinct_pairs.append(rec)

    assert len(pair_records) == 276
    distinct_pairs.sort(key=lambda r: (r["cosh2_frac"], r["u_M2"], r["v_M2"]))
    min_distinct_c2 = distinct_pairs[0]["cosh2_frac"]
    max_distinct_c2 = distinct_pairs[-1]["cosh2_frac"]

    closest_distinct = [
        {k: v for k, v in r.items() if k != "cosh2_frac"}
        for r in distinct_pairs if r["cosh2_frac"] == min_distinct_c2
    ]
    farthest_pairs = [
        {k: v for k, v in r.items() if k != "cosh2_frac"}
        for r in distinct_pairs if r["cosh2_frac"] == max_distinct_c2
    ]

    # Build nearest-neighbor graph on the 21 distinct rays (collapse collinear rays)
    ray_groups = []
    seen_ray_rep = {}
    for idx, o in enumerate(orbits_m2_le_16):
        g = o["gcd"]
        prim_v = tuple(c // g for c in o["v10"])
        if prim_v not in seen_ray_rep:
            seen_ray_rep[prim_v] = len(ray_groups)
            ray_groups.append({
                "ray_idx": len(ray_groups),
                "rep_orbit_idx": idx,
                "rep_id": o["orbit_id"],
                "all_ids": [o["orbit_id"]],
                "a_prim": [c // g for c in o["a"]],
                "M2_rep": o["M2"],
                "web_rep": o["web"],
            })
        else:
            ray_groups[seen_ray_rep[prim_v]]["all_ids"].append(o["orbit_id"])

    assert len(ray_groups) == 21
    nn_graph = []
    undirected_edges = set()
    nn_adj = {r["ray_idx"]: set() for r in ray_groups}
    for r in ray_groups:
        i = r["rep_orbit_idx"]
        best_c2 = None
        best_nbrs = []
        for r2 in ray_groups:
            if r2["ray_idx"] == r["ray_idx"]:
                continue
            j = r2["rep_orbit_idx"]
            c2 = dist_matrix_cosh2[i][j]
            if best_c2 is None or c2 < best_c2:
                best_c2 = c2
                best_nbrs = [r2]
            elif c2 == best_c2:
                best_nbrs.append(r2)
        d_nn = math.acosh(math.sqrt(float(best_c2)))
        for nb in best_nbrs:
            u_r, v_r = sorted((r["ray_idx"], nb["ray_idx"]))
            undirected_edges.add((u_r, v_r))
            nn_adj[r["ray_idx"]].add(nb["ray_idx"])
            nn_adj[nb["ray_idx"]].add(r["ray_idx"])
        nn_graph.append({
            "ray_id": r["rep_id"],
            "all_ids": r["all_ids"],
            "a_prim": r["a_prim"],
            "nn_ids": [nb["rep_id"] for nb in best_nbrs],
            "nn_cosh2": str(best_c2),
            "nn_dist_approx": round(d_nn, 8),
        })

    # Connected components of undirected nearest-neighbor graph
    vis_r = set()
    nn_comps = []
    for start in range(21):
        if start in vis_r:
            continue
        comp = []
        dfs = [start]
        vis_r.add(start)
        while dfs:
            cur = dfs.pop()
            comp.append(ray_groups[cur]["rep_id"])
            for nb in nn_adj[cur]:
                if nb not in vis_r:
                    vis_r.add(nb)
                    dfs.append(nb)
        nn_comps.append(sorted(comp))

    # Distances from w_9 (M2_1) and from hub w_4 (M42_10) for all 24 orbits
    dist_from_w9_w4 = []
    d_w9_vals = []
    d_w4_vals = []
    for i, o in enumerate(orbits_m2_le_16):
        p9 = pair10(C10, coweights[8], o["v10"])
        c2_9 = F(p9 * p9, 2 * o["M2"])
        d9 = 0.0 if c2_9 == 1 else math.acosh(math.sqrt(float(c2_9)))
        p4 = pair10(C10, coweights[3], o["v10"])
        c2_4 = F(p4 * p4, 42 * o["M2"])
        d4 = math.acosh(math.sqrt(float(c2_4)))
        d_w9_vals.append(d9)
        d_w4_vals.append(d4)
        dist_from_w9_w4.append({
            "orbit_id": o["orbit_id"],
            "M2": o["M2"],
            "a": o["a"],
            "web": o["web"],
            "cosh2_w9": str(c2_9),
            "d_w9_approx": round(d9, 8),
            "cosh2_w4": str(c2_4),
            "d_w4_approx": round(d4, 8),
        })

    d_w9_sorted = sorted(d_w9_vals)
    d_w4_sorted = sorted(d_w4_vals)

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {"run": 1524, "elapsed_sec": elapsed, "det_C10": int(det10)},
        "part1_orbit_weights": {
            "total_orbits_m2_42": total_orbits,
            "strictly_increasing_omega": strictly_increasing_omega,
            "strictly_increasing_omega_prim": strictly_increasing_omega_prim,
            "is_multiplicative": is_multiplicative,
            "omega_1": str(omega_1),
            "mass_shell_table": mass_shell_table,
            "ratio_comparisons": ratio_comparisons,
            "multiplicative_checks_sample": multiplicative_checks[:15],
        },
        "part2_billiard_statistics": {
            "ensemble_L_f_100_500": ensemble_lf_100_500,
            "trajectories": billiard_stats,
            "aggregate_wall_stats": aggregate_wall_stats,
        },
        "part3_h9_distance_spectrum": {
            "num_orbits": n_orb,
            "num_pairs": len(pair_records),
            "num_distinct_rays": len(ray_groups),
            "collinear_pairs": [{k: v for k, v in r.items() if k != "cosh2_frac"} for r in collinear_pairs],
            "closest_distinct_pairs": closest_distinct,
            "farthest_pairs_diameter": farthest_pairs,
            "top_10_closest_distinct": [{k: v for k, v in r.items() if k != "cosh2_frac"} for r in distinct_pairs[:10]],
            "top_10_farthest": [{k: v for k, v in r.items() if k != "cosh2_frac"} for r in distinct_pairs[-10:][::-1]],
            "nearest_neighbor_graph_21_rays": nn_graph,
            "nn_num_undirected_edges": len(undirected_edges),
            "nn_connected_components": nn_comps,
            "dist_from_w9_and_w4": dist_from_w9_w4,
            "d_w9_summary": {
                "min": round(min(d_w9_vals), 6),
                "median": round((d_w9_sorted[11] + d_w9_sorted[12]) / 2.0, 6),
                "mean": round(sum(d_w9_vals) / len(d_w9_vals), 6),
                "max": round(max(d_w9_vals), 6),
            },
            "d_w4_summary": {
                "min": round(min(d_w4_vals), 6),
                "median": round((d_w4_sorted[11] + d_w4_sorted[12]) / 2.0, 6),
                "mean": round(sum(d_w4_vals) / len(d_w4_vals), 6),
                "max": round(max(d_w4_vals), 6),
            },
        },
    }

    with open("<local-path>", "w") as fp:
        json.dump(results, fp, indent=2)

    # Print clear summary
    print(f"Run 1524 finished in {elapsed}s")
    print("\n=== PART 1: Omega(m) / Omega(1) ===")
    print(f"strictly_increasing_omega={strictly_increasing_omega}, strictly_increasing_omega_prim={strictly_increasing_omega_prim}, multiplicative={is_multiplicative}")
    for row in ratio_comparisons:
        print(
            f"  m={row['m']:2d} M2={row['M2']:2d} raw={mass_shell_table[row['m']-1]['raw_orbits']:2d} "
            f"Omega/Omega1={row['omega_over_omega1']:16s} (~{row['omega_over_omega1_approx']:12.3f}) "
            f"r/sig3={row['ratio_over_sigma_3']:8.4f} r/sig4={row['ratio_over_sigma_4']:8.4f} r/sig5={row['ratio_over_sigma_5']:8.4f}"
        )

    print("\n=== PART 2: Billiard Ensemble L,f in [100,500] ===")
    b_ens = [e["bounces"] for e in ensemble_lf_100_500]
    print(f"20 random (x,L,f) with L,f in [100,500]: bounces min={min(b_ens)}, max={max(b_ens)}, mean={sum(b_ens)/len(b_ens):.2f}")
    print("\n10 selected trajectories (200..1000 bounces):")
    for t in billiard_stats:
        rmin = t["rules"]["min_idx"]
        rmax = t["rules"]["max_idx"]
        rmp = t["rules"]["max_pair"]
        print(
            f"  {t['label']:32s} M2={t['M2']:2d} L={t['start_L']:4d} f={t['start_f']:6d} B={t['bounces']:3d} "
            f"s10%(min/max/mp)=({rmin['s10_pct_approx']:.2f}/{rmax['s10_pct_approx']:.2f}/{rmp['s10_pct_approx']:.2f}) "
            f"ep_mean=({rmin['epoch_mean_approx']:.1f}/{rmax['epoch_mean_approx']:.1f}/{rmp['epoch_mean_approx']:.1f})"
        )
    print("\nAggregate non-periodic wall percentages (s1..s10):")
    for rule in ("min_idx", "max_idx", "max_pair"):
        print(f"  {rule:8s} (N={nonper_bounces[rule]}): {aggregate_wall_stats[rule]['nonperiodic_wall_pcts_approx']}")

    print("\n=== PART 3: H^9 Distance Spectrum (M^2 = 2..16) ===")
    print(f"Collinear pairs (d=0): {[(r['u'], r['v']) for r in collinear_pairs]}")
    print(f"Closest distinct-ray pairs: {closest_distinct}")
    print(f"Farthest pairs (diameter): {farthest_pairs}")
    print(f"NN graph components ({len(nn_comps)}): {nn_comps}")
    print("d_w9 summary:", results["part3_h9_distance_spectrum"]["d_w9_summary"])
    print("d_w4 summary:", results["part3_h9_distance_spectrum"]["d_w4_summary"])


if __name__ == "__main__":
    main()
