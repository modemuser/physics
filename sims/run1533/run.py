"""Run 1533: Extreme Cusp-Edge Transients in the E10 Billiard,
E10 Orbit Census / sigma_4(m) / s_11 Descent Obstruction to M^2 = 80 (m = 40),
and Sharp M^2 Threshold for |Stab(v)| = 1 (Interior K_10 Orbits).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1525/run.py, sims/run1528/run.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled log/ratio diagnostics).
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
from sims.run1525.run import (  # noqa: E402
    adj_list_N,
    cartan_N,
    enumerate_K10_orbits,
    invert_matrix_exact,
    is_real_root_fast,
    lift_to_EN,
    pair_N,
    partitions_for_qA,
    sigma_k,
    stabilizer_info_N,
    trace_real_root_descent,
)
from sims.run1528.run import (  # noqa: E402
    billiard_reduce,
    build_adj10,
    from_web,
    half_sq8,
    is_probable_prime,
    kasner_epochs,
    pairing_vec,
    to_web,
)


# ---------------------------------------------------------------------------
# Pure-Python exact four-square decomposition and E8 / E9 cusp builders
# ---------------------------------------------------------------------------

def two_squares_prime_1mod4(p):
    """Find (a, b) with a^2 + b^2 = p for prime p == 1 (mod 4) via Cornacchia."""
    if p == 2:
        return (1, 1)
    assert p % 4 == 1
    g = 2
    while pow(g, (p - 1) // 2, p) != p - 1:
        g += 1
    r = pow(g, (p - 1) // 4, p)
    assert (r * r) % p == p - 1
    a, b = p, r
    while b * b > p:
        a, b = b, a % b
    c2 = p - b * b
    c = math.isqrt(c2)
    assert c * c == c2 and b * b + c * c == p
    return (b, c)


def four_squares(n):
    """Exact decomposition n = c1^2 + c2^2 + c3^2 + c4^2 in pure Python."""
    assert n >= 0
    if n == 0:
        return (0, 0, 0, 0)
    shift = 0
    m = n
    while m % 4 == 0:
        m //= 4
        shift += 1
    scale = 1 << shift

    if m <= 2000:
        r0 = math.isqrt(m)
        for c1 in range(r0, -1, -1):
            rem1 = m - c1 * c1
            r1 = math.isqrt(rem1)
            for c2 in range(r1, -1, -1):
                rem2 = rem1 - c2 * c2
                r2 = math.isqrt(rem2)
                for c3 in range(r2, -1, -1):
                    rem3 = rem2 - c3 * c3
                    c4 = math.isqrt(rem3)
                    if c4 * c4 == rem3:
                        res = (c1 * scale, c2 * scale, c3 * scale, c4 * scale)
                        assert sum(x * x for x in res) == n
                        return res

    # Choose parity of (c1, c2) so m - c1^2 - c2^2 == 1 (mod 4)
    mod4 = m % 4
    if mod4 == 1:
        p1, p2 = 0, 0
    elif mod4 == 2:
        p1, p2 = 1, 0
    else:  # mod4 == 3
        p1, p2 = 1, 1

    r0 = math.isqrt(m)
    c1 = r0 if (r0 % 2 == p1) else r0 - 1
    while c1 >= 0:
        rem1 = m - c1 * c1
        r1 = math.isqrt(rem1)
        c2 = r1 if (r1 % 2 == p2) else r1 - 1
        while c2 >= 0:
            rem2 = rem1 - c2 * c2
            if rem2 == 1:
                res = (c1 * scale, c2 * scale, 1 * scale, 0)
                assert sum(x * x for x in res) == n
                return res
            if rem2 > 1 and rem2 % 4 == 1 and is_probable_prime(rem2):
                c3, c4 = two_squares_prime_1mod4(rem2)
                res = (c1 * scale, c2 * scale, c3 * scale, c4 * scale)
                assert sum(x * x for x in res) == n
                return res
            c2 -= 2
        c1 -= 2
    raise RuntimeError(f"four_squares failed for n={n}")


# Four mutually orthogonal simple roots in E8: nodes 1, 2, 5, 7 (0-indexed: 0, 1, 4, 6)
ORTH_NODES = (0, 1, 4, 6)
for _i in range(4):
    for _j in range(4):
        _p = e8.pair(e8.node(ORTH_NODES[_i]), e8.node(ORTH_NODES[_j]))
        assert _p == (2 if _i == _j else 0)


def build_e8_vec_with_half_sq(target_hx, seed, scramble_steps=30):
    """Construct x in Z^8 with (x, x)/2 == target_hx, scrambled by W(E8)."""
    c1, c2, c3, c4 = four_squares(target_hx)
    x = [0] * 8
    x[ORTH_NODES[0]] = c1
    x[ORTH_NODES[1]] = c2
    x[ORTH_NODES[2]] = c3
    x[ORTH_NODES[3]] = c4
    x = tuple(x)
    assert half_sq8(x) == target_hx
    rng = random.Random(seed)
    prev = None
    for _ in range(scramble_steps):
        choices = [j for j in range(8) if j != prev]
        j = rng.choice(choices)
        x = e8.mirror_node(j, x)
        prev = j
    assert half_sq8(x) == target_hx
    return x


def e9_outward_walk(C10, adj10, v0, steps, seed):
    """Random outward walk restricted strictly to E9 nodes 0..8 (preserving L)."""
    rng = random.Random(seed)
    cur = list(v0)
    p = pairing_vec(C10, cur)
    prev = None
    for _ in range(steps):
        cands = [i for i in range(9) if p[i] < 0 and i != prev]
        if not cands:
            cands = [i for i in range(9) if p[i] < 0]
        assert cands, "Stuck in E9 outward walk"
        idx = rng.choice(cands)
        c = p[idx]
        cur[idx] -= c
        for j in adj10[idx]:
            p[j] -= c * C10[j][idx]
        prev = idx
    return tuple(cur)


def e9_shift(v10, u):
    """Apply E9 root-lattice translation T_u: (x, L, f) -> (x + L*u, L, f + (x,u) + L*h_u)."""
    x, L, f = to_web(v10)
    x_new = e8.add(x, e8.scale(L, u))
    f_new = f + e8.pair(x, u) + L * half_sq8(u)
    return from_web(x_new, L, f_new)


def summarize_cusp_run(C10, adj10, label, kind, v_init, expected_m2):
    """Reduce v_init under all three rules and record exact epoch & L/f trajectories."""
    x_init, L_init, f_init = to_web(v_init)
    assert -pair_N(C10, v_init, v_init) == expected_m2
    rules = ("min_idx", "max_pair", "max_idx")
    out_rules = {}
    ref_v0 = None
    ref_B = None

    for rule in rules:
        res = billiard_reduce(C10, adj10, v_init, strategy=rule, max_steps=500000, track_swaps=True)
        if ref_v0 is None:
            ref_v0 = res["v0"]
            ref_B = res["bounces"]
        else:
            assert res["v0"] == ref_v0, f"Matsumoto v0 mismatch on {label}"
            assert res["bounces"] == ref_B, f"Matsumoto bounce mismatch on {label}"

        all_ep, int_ep = kasner_epochs(res["seq"])
        sw_logs = res["swap_logs"]
        assert len(all_ep) == len(sw_logs) + 1
        lf_at_swaps = [round(math.exp(sw["ln_L_over_f_before"]), 4) for sw in sw_logs]

        long_epochs_ge_100 = [(idx + 1, ep) for idx, ep in enumerate(all_ep) if ep >= 100]
        # Consecutive long epochs?
        consec_ge_100 = any(all_ep[i] >= 100 and all_ep[i + 1] >= 100 for i in range(len(all_ep) - 1))

        # Relaxation diagnostic: after initial transient (first epoch >= 100, or first flip)
        # Check max epoch strictly after the first s10 flip (for f >> L) and strictly after the second s10 flip (for L >> f)
        post_e1_max = max(all_ep[1:]) if len(all_ep) > 1 else None
        post_e2_max = max(all_ep[2:]) if len(all_ep) > 2 else None
        post_first_flip_max_Lf = max(lf_at_swaps[1:]) if len(lf_at_swaps) > 1 else None
        post_second_flip_max_Lf = max(lf_at_swaps[2:]) if len(lf_at_swaps) > 2 else None

        out_rules[rule] = {
            "s10_flips": res["s10_bounces"],
            "num_epochs": len(all_ep),
            "epochs_head_15": all_ep[:15],
            "epochs_tail_5": all_ep[-5:] if len(all_ep) > 15 else [],
            "e1": all_ep[0],
            "e2": all_ep[1] if len(all_ep) > 1 else None,
            "e3": all_ep[2] if len(all_ep) > 2 else None,
            "max_epoch_all": max(all_ep),
            "post_e1_max": post_e1_max,
            "post_e2_max": post_e2_max,
            "long_epochs_ge_100": long_epochs_ge_100,
            "consecutive_ge_100": consec_ge_100,
            "lf_at_swaps_head_10": lf_at_swaps[:10],
            "max_Lf_all_swaps": max(lf_at_swaps) if lf_at_swaps else None,
            "post_first_flip_max_Lf": post_first_flip_max_Lf,
            "post_second_flip_max_Lf": post_second_flip_max_Lf,
        }

    x0, L0, f0 = to_web(ref_v0)
    return {
        "label": label,
        "kind": kind,
        "M2": expected_m2,
        "L_init": L_init,
        "f_init": f_init,
        "log10_L_over_f_init": round(math.log10(L_init) - math.log10(f_init), 4),
        "h_x_init": half_sq8(x_init),
        "bounces_exact": ref_B,
        "v0": list(ref_v0),
        "L0": L0,
        "f0": f0,
        "matsumoto_exact_match": True,
        "rules": out_rules,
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
    W10 = [[int(-C10_inv_F[i][j]) for j in range(10)] for i in range(10)]
    coweights10 = [tuple(W10[r][i] for r in range(10)) for i in range(10)]

    # ==================================================================
    # PART 1: Extreme cusp-edge transients in the E10 billiard
    # ==================================================================
    print("[Part 1] Running extreme cusp-edge billiard transients...")
    t_p1 = time.perf_counter()

    # 1A. Quick exact check of s_10(w_9 + K*w_10) = (0, K+1, 1) -> 1 bounce
    w9 = coweights10[8]
    w10 = coweights10[9]
    s10_trivial_checks = []
    for K in (10, 50, 200, 1000):
        v_K = tuple(w9[r] + K * w10[r] for r in range(10))
        assert to_web(v_K) == ((0,) * 8, 1, K + 1)
        p = pairing_vec(C10, v_K)
        v_swap = tuple(v_K[r] - (p[9] if r == 9 else 0) for r in range(10))
        assert to_web(v_swap) == ((0,) * 8, K + 1, 1)
        r_mp = billiard_reduce(C10, adj10, v_swap, strategy="max_pair")
        r_mi = billiard_reduce(C10, adj10, v_swap, strategy="min_idx")
        assert r_mp["bounces"] == 1 and r_mi["bounces"] == 1
        assert r_mp["v0"] == v_K and r_mi["v0"] == v_K
        s10_trivial_checks.append({"K": K, "M2": 2 * (K + 1), "bounces": 1, "seq": r_mp["seq"]})

    # 1B. Direct extreme web starts (x, L, f) covering f >> L and L >> f
    direct_specs = [
        ("dir_f_10_1e4_m1", "direct_f_gt_L", 10, 10**4, 1, 153301),
        ("dir_L_1e4_10_m1", "direct_L_gt_f", 10**4, 10, 1, 153301),
        ("dir_f_10_1e6_m1", "direct_f_gt_L", 10, 10**6, 1, 153302),
        ("dir_L_1e6_10_m1", "direct_L_gt_f", 10**6, 10, 1, 153302),
        ("dir_f_100_1e8_m1", "direct_f_gt_L", 100, 10**8, 1, 153303),
        ("dir_L_1e8_100_m1", "direct_L_gt_f", 10**8, 100, 1, 153303),
        ("dir_f_1e3_1e7_m21", "direct_f_gt_L", 10**3, 10**7, 21, 153304),
        ("dir_L_1e7_1e3_m21", "direct_L_gt_f", 10**7, 10**3, 21, 153304),
        ("dir_f_1e4_1e8_m1", "direct_f_gt_L", 10**4, 10**8, 1, 153305),
        ("dir_L_1e8_1e4_m1", "direct_L_gt_f", 10**8, 10**4, 1, 153305),
        ("dir_f_1e5_1e9_m7", "direct_f_gt_L", 10**5, 10**9, 7, 153306),
        ("dir_L_1e9_1e5_m7", "direct_L_gt_f", 10**9, 10**5, 7, 153306),
    ]

    cusp_runs = []
    # Cache x for symmetric (L, f) and (f, L) pairs
    x_cache = {}
    for label, kind, L, f, mw, seed in direct_specs:
        hx = L * f - mw
        if (hx, seed) not in x_cache:
            x_cache[(hx, seed)] = build_e8_vec_with_half_sq(hx, seed, scramble_steps=30)
        x = x_cache[(hx, seed)]
        v_init = from_web(x, L, f)
        cusp_runs.append(summarize_cusp_run(C10, adj10, label, kind, v_init, 2 * mw))

    # 1C. Perturbed s_10(w_E9(w_9 + K*w_10)) (20-step E9 outward walk) & s_10(T_u(w_9 + K*w_10))
    for K, seed in [(10, 153311), (50, 153312), (200, 153313), (1000, 153314)]:
        v_K = tuple(w9[r] + K * w10[r] for r in range(10))
        v_e9 = e9_outward_walk(C10, adj10, v_K, 20, seed)
        p = pairing_vec(C10, v_e9)
        assert p[9] < 0  # L=1 < f
        v_sw = tuple(v_e9[r] - (p[9] if r == 9 else 0) for r in range(10))
        rec = summarize_cusp_run(C10, adj10, f"walk20_s10_K{K}", "e9_walk20_s10", v_sw, 2 * (K + 1))
        assert tuple(rec["v0"]) == v_K
        cusp_runs.append(rec)

    for K, hu, seed in [(10, 10**4, 153321), (200, 10**5, 153322), (1000, 10**6, 153323)]:
        v_K = tuple(w9[r] + K * w10[r] for r in range(10))
        u = build_e8_vec_with_half_sq(hu, seed, scramble_steps=30)
        v_shift = e9_shift(v_K, u)
        p = pairing_vec(C10, v_shift)
        assert p[9] < 0
        v_sw = tuple(v_shift[r] - (p[9] if r == 9 else 0) for r in range(10))
        rec = summarize_cusp_run(C10, adj10, f"Tu_s10_K{K}_hu{hu}", "e9_shift_s10", v_sw, 2 * (K + 1))
        assert tuple(rec["v0"]) == v_K
        cusp_runs.append(rec)

    any_consec_ge_100 = any(
        r["rules"][rule]["consecutive_ge_100"]
        for r in cusp_runs
        for rule in ("min_idx", "max_pair", "max_idx")
    )
    print(f"  Part 1 done in {time.perf_counter() - t_p1:.3f}s. Cusp starts: {len(cusp_runs)}, "
          f"any_consecutive_ge_100={any_consec_ge_100}")

    # ==================================================================
    # PART 2: K_10 orbit census, sigma_4(m), & descent test to M^2 = 80 (m = 40)
    # ==================================================================
    print("[Part 2] Enumerating K_10 orbits & classifying M^2 = 2..80 (m = 1..40)...")
    t_p2 = time.perf_counter()

    orbits_by_m2 = enumerate_K10_orbits(W10, coweights10, 80)
    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    strictly_inc_omega = True
    strictly_inc_omega_prim = True
    census_table_1_40 = []
    raw_drops = []
    v10_to_orbit_id = {}

    for m2 in range(2, 81, 2):
        mw = m2 // 2
        olist = orbits_by_m2[m2]
        omega = F(0)
        omega_prim = F(0)
        min_stab = None
        min_stab_id = None
        min_stab_ade = None
        for e in olist:
            assert -pair_N(C10, e["v10"], e["v10"]) == m2
            v10_to_orbit_id[e["v10"]] = e["orbit_id"]
            zkey = tuple(i for i in range(10) if e["a"][i] == 0)
            if zkey not in stab_cache_10:
                stab_cache_10[zkey] = stabilizer_info_N(C10, list(zkey), verify_small_bfs=True)
            st = stab_cache_10[zkey]
            assert st["is_finite"]
            w_inv = F(1, st["weyl_order"])
            omega += w_inv
            if e["gcd"] == 1:
                omega_prim += w_inv
            if min_stab is None or st["weyl_order"] < min_stab:
                min_stab = st["weyl_order"]
                min_stab_id = e["orbit_id"]
                min_stab_ade = st["dynkin_type"]
            e["stab_order"] = st["weyl_order"]
            e["ade"] = st["dynkin_type"]

        omega_by_m[mw] = omega
        omega_prim_by_m[mw] = omega_prim

        decomp = sum(omega_prim_by_m[mw // (d * d)] for d in range(1, mw + 1) if mw % (d * d) == 0)
        assert omega == decomp

        if mw > 1:
            if omega <= omega_by_m[mw - 1]:
                strictly_inc_omega = False
            if omega_prim <= omega_prim_by_m[mw - 1]:
                strictly_inc_omega_prim = False
            if len(olist) < len(orbits_by_m2[m2 - 2]):
                raw_drops.append({"m": mw, "M2": m2, "prev": len(orbits_by_m2[m2 - 2]), "cur": len(olist)})

        ratio = omega / omega_by_m[1]
        s4 = sigma_k(mw, 4)
        if ratio != s4:
            sigma4_all_match = False

        census_table_1_40.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(olist),
            "prim_orbits": sum(1 for e in olist if e["gcd"] == 1),
            "omega_exact": str(omega),
            "omega_over_omega1": str(ratio),
            "sigma_4": s4,
            "matches_sigma_4": (ratio == s4),
            "omega_prim_over_omega1": str(omega_prim / omega_by_m[1]),
            "min_stab": min_stab,
            "min_stab_orbit": min_stab_id,
            "min_stab_ade": min_stab_ade,
        })

    assert sigma4_all_match

    # Partition Cutoff real-root test for ALL m = 1..40 (M^2 = 2..80, max qA = 82 => s <= 8, E11..E18)
    C_ext = {N: cartan_N(N) for N in range(11, 19)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 19)}
    parts_82 = partitions_for_qA(82)

    taxonomy_1_40 = Counter()
    taxonomy_31_40 = Counter()
    m_web_class_31_40 = []
    entering_62_80 = []
    exceptional_1_40 = []
    orbit_status = {}

    for m2 in range(2, 81, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_82.get(q_target, [])
        min_k1 = min((k[0] for _, k in ptails), default=None)
        ent_cnt = 0
        for e in orbits_by_m2[m2]:
            v10 = e["v10"]
            umin = e["u_min"]
            witnesses = []
            for d_part, k_tail in ptails:
                if k_tail[0] > umin:
                    continue
                N = 10 + len(k_tail)
                cN = lift_to_EN(v10, k_tail)
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=True):
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
                    })
            enters = len(witnesses) > 0
            if enters:
                ent_cnt += 1
                cause = "enters"
                if m2 >= 62:
                    entering_62_80.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "gcd": e["gcd"],
                        "N_min": witnesses[0]["N"],
                        "witnesses": witnesses,
                    })
            elif not ptails:
                cause = "no_partition"
            elif e["L"] < min_k1:
                cause = "L_lt_min_k1"
            else:
                cause = "exceptional_descent_fail"
                exceptional_1_40.append({
                    "orbit_id": e["orbit_id"],
                    "M2": m2,
                    "m_web": mw,
                    "a": list(e["a"]),
                    "v10": list(v10),
                    "L": e["L"],
                    "f": e["f"],
                    "h_x": e["h_x"],
                    "gcd": e["gcd"],
                    "u_min": umin,
                    "min_k1": min_k1,
                    "ptails_count": len(ptails),
                })

            orbit_status[e["orbit_id"]] = cause
            taxonomy_1_40[cause] += 1
            if m2 >= 62:
                taxonomy_31_40[cause] += 1

        if m2 >= 62:
            m_web_class_31_40.append({
                "m_web": mw,
                "M2": m2,
                "total": len(orbits_by_m2[m2]),
                "entering": ent_cnt,
                "locked": len(orbits_by_m2[m2]) - ent_cnt,
                "min_k1": min_k1,
                "partition_count": len(ptails),
            })

    # Trace EVERY valid tail of EVERY exceptional orbit in M^2 = 2..80 and classify failure mechanism
    orbit_lookup = {e["orbit_id"]: e for m2 in range(2, 81, 2) for e in orbits_by_m2[m2]}
    exceptional_traces = []
    mechanism_counts = Counter()

    for ex in exceptional_1_40:
        oid = ex["orbit_id"]
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = ex["M2"]
        ptails = parts_82.get(m2 + 2, [])
        tail_records = []
        for d_part, k_tail in ptails:
            if k_tail[0] > e["u_min"]:
                tail_records.append({
                    "d": list(d_part),
                    "k": list(k_tail),
                    "skipped_u_min": True,
                })
                continue
            N = 10 + len(k_tail)
            cN = lift_to_EN(v10, k_tail)
            tr = trace_real_root_descent(C_ext[N], cN, max_steps=200)
            st1 = tr["steps"][0] if tr["steps"] else None
            assert st1 is not None and st1["node"] == 11
            y10_step1 = tuple(st1["y10"])
            nrm1 = st1["nrm_y10"]
            if nrm1 == 0:
                g1 = 0
                for c in y10_step1:
                    g1 = math.gcd(g1, abs(c))
                # Reduce y10_step1 in E10 to see g * DELTA10
                r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                v0_y1 = r_e10["v0"]
                mech = f"null_wall_gcd_{g1}" if g1 >= 2 else "null_wall_gcd_1_SURPRISE"
                target_id = f"{g1}*DELTA10"
            else:
                assert nrm1 < 0
                r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                v0_y1 = r_e10["v0"]
                target_id = v10_to_orbit_id.get(v0_y1, f"unknown_m2={-nrm1}")
                target_cause = orbit_status.get(target_id, "unknown")
                if target_cause in ("no_partition", "L_lt_min_k1", "exceptional_descent_fail"):
                    mech = "drops_to_locked_orbit"
                else:
                    mech = f"other_{target_cause}"
            mechanism_counts[mech] += 1
            tail_records.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "p11_init": st1["pair"],
                "nrm_y10_step1": nrm1,
                "gcd_y10_step1": math.gcd(*[abs(c) for c in y10_step1]) if nrm1 == 0 else None,
                "y10_step1_K10_orbit": target_id,
                "y10_step1_orbit_status": orbit_status.get(target_id),
                "fail_status": tr["status"],
                "fail_node": tr.get("fail_node"),
                "num_steps": len(tr["steps"]),
                "mechanism": mech,
            })
        exceptional_traces.append({
            "orbit_id": oid,
            "M2": m2,
            "m_web": m2 // 2,
            "a": list(e["a"]),
            "L": e["L"],
            "f": e["f"],
            "gcd": e["gcd"],
            "u_min": e["u_min"],
            "tails": tail_records,
        })

    print(f"  Part 2 done in {time.perf_counter() - t_p2:.3f}s. Total orbits (M^2<=80): {len(orbit_status)}, "
          f"sigma4_all_match={sigma4_all_match}, drops={len(raw_drops)}, "
          f"exceptional_count={len(exceptional_1_40)}, mechanisms={dict(mechanism_counts)}")

    # ==================================================================
    # PART 3: Sharp M^2 threshold for |Stab(v)| = 1 & minimal stabilizer thresholds
    # ==================================================================
    print("[Part 3] Computing |Stab| = 1 and minimal stabilizer M^2 thresholds...")
    t_p3 = time.perf_counter()

    omega_1 = omega_by_m[1]
    assert omega_1 == F(1, 2 * 696729600)

    def eval_a(a):
        v10 = tuple(sum(a[i] * coweights10[i][r] for i in range(10)) for r in range(10))
        m2 = sum(a[i] * W10[i][j] * a[j] for i in range(10) for j in range(10))
        assert -pair_N(C10, v10, v10) == m2
        x, L, f = to_web(v10)
        zkey = tuple(i for i in range(10) if a[i] == 0)
        if zkey not in stab_cache_10:
            stab_cache_10[zkey] = stabilizer_info_N(C10, list(zkey), verify_small_bfs=False)
        st = stab_cache_10[zkey]
        contrib_over_omega1 = F(1, st["weyl_order"]) / omega_1
        assert contrib_over_omega1.denominator == 1
        mw = m2 // 2
        s4 = sigma_k(mw, 4) if mw >= 1 else None
        return {
            "a": list(a),
            "v10": list(v10),
            "M2": m2,
            "m_web": mw,
            "L": L,
            "f": f,
            "h_x": half_sq8(x),
            "zero_nodes": [i + 1 for i in zkey],
            "num_zeros": len(zkey),
            "ade": st["dynkin_type"],
            "stab_order": st["weyl_order"],
            "weight_over_omega1": int(contrib_over_omega1),
            "sigma_4_at_m": s4,
            "share_of_sigma4_approx": round(int(contrib_over_omega1) / s4, 6) if s4 else None,
        }

    v_int_info = eval_a((1,) * 10)
    single_zero_records = [eval_a(tuple(0 if i == j else 1 for i in range(10))) for j in range(10)]
    single_zero_sorted = sorted(single_zero_records, key=lambda r: r["M2"])

    # Exhaustive check of all 2^10 - 1 nonzero binary a in {0, 1}^{10}
    min_by_num_zeros = {}
    for mask in range(1, 1 << 10):
        a = tuple((mask >> i) & 1 for i in range(10))
        rec = eval_a(a)
        nz = rec["num_zeros"]
        if nz not in min_by_num_zeros or rec["M2"] < min_by_num_zeros[nz]["M2"]:
            min_by_num_zeros[nz] = rec
    min_by_num_zeros_list = [min_by_num_zeros[k] for k in sorted(min_by_num_zeros)]

    print(f"  Part 3 done in {time.perf_counter() - t_p3:.3f}s. v_int M2={v_int_info['M2']}, "
          f"min(|Stab|=2) M2={single_zero_sorted[0]['M2']} (zero node {single_zero_sorted[0]['zero_nodes']}), "
          f"a10=0 M2={single_zero_records[9]['M2']}")

    elapsed = round(time.perf_counter() - t0, 4)

    results = {
        "meta": {
            "run": 1533,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "clean_crystal_only": True,
        },
        "part1_cusp_transients": {
            "s10_trivial_checks": s10_trivial_checks,
            "any_consecutive_ge_100": any_consec_ge_100,
            "cusp_runs": cusp_runs,
        },
        "part2_e10_to_m80": {
            "total_orbits_m2_2_to_80": len(orbit_status),
            "sigma4_exact_for_all_m_1_to_40": sigma4_all_match,
            "strictly_increasing_omega": strictly_inc_omega,
            "strictly_increasing_omega_prim": strictly_inc_omega_prim,
            "raw_count_drops_m_1_to_40": raw_drops,
            "omega_1": str(omega_1),
            "census_m_1_to_40": census_table_1_40,
            "taxonomy_m2_2_to_80": dict(taxonomy_1_40),
            "taxonomy_m2_62_to_80": dict(taxonomy_31_40),
            "m_web_classification_31_to_40": m_web_class_31_40,
            "entering_orbits_M2_62_to_80": entering_62_80,
            "exceptional_orbits_M2_2_to_80": exceptional_1_40,
            "exceptional_mechanism_counts": dict(mechanism_counts),
            "exceptional_traces_M2_2_to_80": exceptional_traces,
        },
        "part3_stab_thresholds": {
            "omega_1": str(omega_1),
            "inv_omega_1": int(F(1) / omega_1),
            "v_int_all_ones": v_int_info,
            "single_zero_all_10": single_zero_records,
            "single_zero_sorted_by_M2": single_zero_sorted,
            "min_M2_by_num_zeros": min_by_num_zeros_list,
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== Run 1533 Complete ({elapsed:.3f}s) ===")


if __name__ == "__main__":
    main()
