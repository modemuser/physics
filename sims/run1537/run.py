"""Run 1537: E10 sigma_4(m) & s_11 Descent-Failure Taxonomy to M^2 = 100 (m = 1..50),
E11 / E12 Positive-Cone Weight Sequence & Denominator Anatomy,
and Large-L s_9 Overshoot Statistics (100 Perturbed Cusp Starts).

Clean crystal only (tower/e8.py, tower/stack.py, sims/run1525/run.py,
sims/run1528/run.py, sims/run1533/run.py).
Pure Python 3.9 stdlib (exact integers and Fractions; float only for clearly
labelled summary statistics and approximate ratios).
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
    pairing_vec_N,
    partitions_for_qA,
    qA_form,
    sigma_k,
    stabilizer_info_N,
    trace_real_root_descent,
    u_min_of_v10,
)
from sims.run1528.run import (  # noqa: E402
    billiard_reduce,
    build_adj10,
    dist_summary,
    from_web,
    half_sq8,
    kasner_epochs,
    pairing_vec,
    to_web,
)
from sims.run1533.run import four_squares, ORTH_NODES  # noqa: E402


# ---------------------------------------------------------------------------
# Part 1 helpers: Fast incremental K_10 orbit enumerator
# ---------------------------------------------------------------------------

def enumerate_K10_orbits_fast(W, coweights, max_m2):
    """Exact K_10 orbit enumeration using incremental quadratic-form pruning."""
    orbits_by_m2 = {m2: [] for m2 in range(2, max_m2 + 1, 2)}
    a_cur = [0] * 10

    def backtrack_a(idx, cur_m2):
        if idx == 9:
            if cur_m2 == 0:
                return
            lin = 2 * sum(a_cur[i] * W[i][9] for i in range(9))
            max_a10 = (max_m2 - cur_m2) // lin
            for a10 in range(max_a10 + 1):
                a_cur[9] = a10
                m2 = cur_m2 + lin * a10
                orbits_by_m2[m2].append(tuple(a_cur))
            a_cur[9] = 0
            return

        d_idx = sum(a_cur[i] * W[i][idx] for i in range(idx))
        w_diag = W[idx][idx]
        val = 0
        while True:
            m2_part = cur_m2 + (2 * d_idx + w_diag * val) * val
            if m2_part > max_m2:
                break
            a_cur[idx] = val
            backtrack_a(idx + 1, m2_part)
            val += 1
        a_cur[idx] = 0

    backtrack_a(0, 0)

    coweight_L = [to_web(w)[1] for w in coweights]
    result = {}
    for m2 in range(2, max_m2 + 1, 2):
        olist = sorted(orbits_by_m2[m2], key=lambda a: (sum(a[i] * coweight_L[i] for i in range(10)), a))
        entries = []
        for idx, a in enumerate(olist):
            v10 = tuple(sum(a[i] * coweights[i][r] for i in range(10)) for r in range(10))
            x, L, f = to_web(v10)
            g = 0
            for c in v10:
                g = math.gcd(g, abs(c))
            entries.append({
                "orbit_id": f"M{m2}_{idx + 1}",
                "a": tuple(a),
                "v10": v10,
                "x": x,
                "L": L,
                "f": f,
                "h_x": e8.pair(x, x) // 2,
                "gcd": g,
                "u_min": u_min_of_v10(v10),
            })
        result[m2] = entries
    return result


# ---------------------------------------------------------------------------
# Part 3 helpers: Overshoot tracking & 40-step E8-scrambled starts
# ---------------------------------------------------------------------------

def scramble_e8_vec(base_x, seed, scramble_steps=40):
    rng = random.Random(seed)
    x = base_x
    prev = None
    for _ in range(scramble_steps):
        choices = [j for j in range(8) if j != prev]
        j = rng.choice(choices)
        x = e8.mirror_node(j, x)
        prev = j
    return x


def billiard_reduce_overshoot(C10, adj10, v_init, strategy="min_idx", max_steps=500000):
    """Reduce v_init and capture the exact s_9 state right before the first s_10 swap."""
    cur = list(v_init)
    p = pairing_vec(C10, cur)
    seq = []
    swap_logs = []
    last_s9_before_first_s10 = None
    seen_first_s10 = False

    for _ in range(max_steps):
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
            raise ValueError(strategy)

        if idx is None:
            return {
                "v0": tuple(cur),
                "bounces": len(seq),
                "seq": seq,
                "swap_logs": swap_logs,
                "last_s9_before_first_s10": last_s9_before_first_s10,
            }

        c = p[idx]
        if not seen_first_s10 and idx == 8:
            # Snapshot state immediately before this s_9 step
            x_pre, L_pre, f_pre = to_web(cur)
            p_pre_e8 = list(p[:8])
            cur_after = list(cur)
            cur_after[8] -= c
            x_post, L_post, f_post = to_web(cur_after)
            last_s9_before_first_s10 = {
                "step_idx": len(seq) + 1,
                "x_pre": x_pre,
                "L": L_pre,
                "f_pre": f_pre,
                "p9": c,
                "p_pre_e8": p_pre_e8,
                "x_post": x_post,
                "f_post": f_post,
            }

        if idx == 9:
            L_bef = cur[9]
            f_bef = cur[8] - cur[9]
            assert L_bef > f_bef > 0
            if not seen_first_s10:
                seen_first_s10 = True
            swap_logs.append({
                "bounce_idx": len(seq) + 1,
                "L_before": L_bef,
                "f_before": f_bef,
                "L_over_f_exact": F(L_bef, f_bef),
                "L_over_f": L_bef / f_bef,
            })

        cur[idx] -= c
        for j in adj10[idx]:
            p[j] -= c * C10[j][idx]
        seq.append(idx + 1)

    raise RuntimeError("Exceeded max_steps in billiard_reduce_overshoot")


def max_consecutive_ge(seq_vals, threshold):
    best = 0
    cur = 0
    for val in seq_vals:
        if val >= threshold:
            cur += 1
            if cur > best:
                best = cur
        else:
            cur = 0
    return best


def leading_consecutive_ge(seq_vals, threshold):
    cnt = 0
    for val in seq_vals:
        if val >= threshold:
            cnt += 1
        else:
            break
    return cnt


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
    L10_vec = [W10[9][i] for i in range(10)]
    inv_WE8 = F(1, 696729600)
    omega10_1 = F(1, 2 * 696729600)
    inv_WE8A1A1 = F(1, 4 * 696729600)

    # ==================================================================
    # PART 1: E10 census, sigma_4(m), & s_11 taxonomy to M^2 = 100 (m = 1..50)
    # ==================================================================
    print("[Part 1] Enumerating K_10 orbits & classifying M^2 = 2..100 (m = 1..50)...")
    t_p1 = time.perf_counter()

    # Cross-check fast enumerator vs run1525 enumerator on M^2 <= 40
    ref_40 = enumerate_K10_orbits(W10, coweights10, 40)
    orbits_by_m2 = enumerate_K10_orbits_fast(W10, coweights10, 100)
    for m2 in range(2, 41, 2):
        assert [e["a"] for e in orbits_by_m2[m2]] == [e["a"] for e in ref_40[m2]]

    stab_cache_10 = {}
    omega_by_m = {}
    omega_prim_by_m = {}
    sigma4_all_match = True
    strictly_inc_omega = True
    strictly_inc_omega_prim = True
    census_table_1_50 = []
    raw_drops = []
    v10_to_orbit_id = {}

    for m2 in range(2, 101, 2):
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
                st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=False)
                if st["is_finite"] and st["weyl_order"] <= 720 and zkey:
                    st = stabilizer_info_N(C10, list(zkey), verify_small_bfs=True)
                stab_cache_10[zkey] = st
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

        census_table_1_50.append({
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

    assert omega_by_m[1] == omega10_1
    assert sigma4_all_match

    # Partition Cutoff real-root test for ALL m = 1..50 (M^2 = 2..100, qA <= 102 => s <= 9, E11..E19)
    parts_102 = partitions_for_qA(102)
    max_s_102 = max(len(k) for plist in parts_102.values() for _, k in plist)
    assert max_s_102 == 9
    C_ext = {N: cartan_N(N) for N in range(11, 11 + max_s_102)}
    adj_ext = {N: adj_list_N(C_ext[N]) for N in range(11, 11 + max_s_102)}

    taxonomy_1_50 = Counter()
    taxonomy_82_100 = Counter()
    m_web_class_41_50 = []
    entering_82_100 = []
    exceptional_1_50 = []
    orbit_status = {}
    max_N_min_all = 0
    max_N_any_witness = 0
    e19_entering_examples = []

    for m2 in range(2, 101, 2):
        mw = m2 // 2
        q_target = m2 + 2
        ptails = parts_102.get(q_target, [])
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
                if is_real_root_fast(C_ext[N], adj_ext[N], cN, check_norm=False):
                    assert pair_N(C_ext[N], cN, cN) == 2
                    witnesses.append({
                        "N": N,
                        "d": list(d_part),
                        "k": list(k_tail),
                    })
            enters = len(witnesses) > 0
            if enters:
                ent_cnt += 1
                cause = "enters"
                n_min = witnesses[0]["N"]
                n_max = max(w["N"] for w in witnesses)
                if n_min > max_N_min_all:
                    max_N_min_all = n_min
                if n_max > max_N_any_witness:
                    max_N_any_witness = n_max
                if n_min == 19:
                    e19_entering_examples.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "L": e["L"],
                        "witnesses": witnesses,
                    })
                if m2 >= 82:
                    entering_82_100.append({
                        "orbit_id": e["orbit_id"],
                        "M2": m2,
                        "m_web": mw,
                        "a": list(e["a"]),
                        "L": e["L"],
                        "f": e["f"],
                        "gcd": e["gcd"],
                        "N_min": n_min,
                        "witnesses": witnesses,
                    })
            elif not ptails:
                cause = "no_partition"
            elif e["L"] < min_k1:
                cause = "L_lt_min_k1"
            else:
                cause = "exceptional_descent_fail"
                exceptional_1_50.append({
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
            taxonomy_1_50[cause] += 1
            if m2 >= 82:
                taxonomy_82_100[cause] += 1

        if m2 >= 82:
            m_web_class_41_50.append({
                "m_web": mw,
                "M2": m2,
                "total": len(orbits_by_m2[m2]),
                "entering": ent_cnt,
                "locked": len(orbits_by_m2[m2]) - ent_cnt,
                "min_k1": min_k1,
                "partition_count": len(ptails),
            })

    # Trace EVERY valid tail of EVERY exceptional orbit in M^2 = 2..100
    orbit_lookup = {e["orbit_id"]: e for m2 in range(2, 101, 2) for e in orbits_by_m2[m2]}
    exceptional_traces = []
    mechanism_counts_all = Counter()
    mechanism_counts_82_100 = Counter()
    fourth_mechanism_cases = []

    for ex in exceptional_1_50:
        oid = ex["orbit_id"]
        e = orbit_lookup[oid]
        v10 = e["v10"]
        m2 = ex["M2"]
        ptails = parts_102.get(m2 + 2, [])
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
            tr = trace_real_root_descent(C_ext[N], cN, max_steps=250)
            assert tr["status"] != "simple_root"
            st1 = tr["steps"][0] if tr["steps"] else None
            assert st1 is not None

            target_id = None
            target_cause = None
            g1 = None
            k_after_1 = st1["k_tail"]
            if st1["node"] != 11:
                mech = f"fourth_step1_node_{st1['node']}"
            else:
                y10_step1 = tuple(st1["y10"])
                nrm1 = st1["nrm_y10"]
                if nrm1 == 0:
                    g1 = 0
                    for c in y10_step1:
                        g1 = math.gcd(g1, abs(c))
                    target_id = f"{g1}*DELTA10"
                    if g1 >= 2:
                        mech = "mech1_null_wall_gcd_ge_2"
                    else:
                        mech = "fourth_null_wall_gcd_1"
                else:
                    assert nrm1 < 0
                    r_e10 = billiard_reduce(C10, adj10, y10_step1, strategy="min_idx", max_steps=10000, track_swaps=False)
                    v0_y1 = r_e10["v0"]
                    target_id = v10_to_orbit_id.get(v0_y1, f"unknown_m2={-nrm1}")
                    target_cause = orbit_status.get(target_id, "unknown")
                    if target_cause in ("no_partition", "L_lt_min_k1", "exceptional_descent_fail"):
                        mech = "mech2_drops_to_locked_orbit"
                    elif target_cause == "enters":
                        nonmono = (len(k_after_1) >= 2 and k_after_1[1] > k_after_1[0])
                        if nonmono:
                            mech = "mech3_drops_to_entering_nonmonotonic_tail"
                        else:
                            mech = "fourth_drops_to_entering_monotonic_tail"
                    else:
                        mech = f"fourth_unknown_target_{target_cause}"

            mechanism_counts_all[mech] += 1
            if m2 >= 82:
                mechanism_counts_82_100[mech] += 1
            if mech.startswith("fourth_"):
                fourth_mechanism_cases.append({
                    "orbit_id": oid,
                    "M2": m2,
                    "d": list(d_part),
                    "k": list(k_tail),
                    "mech": mech,
                    "step1_node": st1["node"],
                    "nrm_y10_step1": st1["nrm_y10"],
                    "k_after_1": list(k_after_1),
                    "target_id": target_id,
                    "target_cause": target_cause,
                    "fail_status": tr["status"],
                    "fail_node": tr.get("fail_node"),
                })

            tail_records.append({
                "N": N,
                "d": list(d_part),
                "k": list(k_tail),
                "k1_gt_L": (k_tail[0] > e["L"]),
                "step1_node": st1["node"],
                "p11_init": st1["pair"],
                "nrm_y10_step1": st1["nrm_y10"],
                "gcd_y10_step1": g1,
                "k_after_1": list(k_after_1),
                "y10_step1_K10_orbit": target_id,
                "y10_step1_orbit_status": target_cause,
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

    t_p1_elapsed = round(time.perf_counter() - t_p1, 4)
    print(f"  Part 1 done in {t_p1_elapsed:.3f}s. Orbits M^2<=100: {len(orbit_status)}, "
          f"sigma4_all_match={sigma4_all_match}, drops={len(raw_drops)}, "
          f"max_N_min={max_N_min_all}, exceptional={len(exceptional_1_50)}, "
          f"mechanisms={dict(mechanism_counts_all)}")

    # ==================================================================
    # PART 2: E11 (M^2 = 2..24) & E12 (M^2 = 2..14) positive-cone weights
    # ==================================================================
    print("[Part 2] Enumerating E11 (M^2=2..24) & E12 (M^2=2..14) positive-cone orbits & denominator anatomy...")
    t_p2 = time.perf_counter()

    # Verify analytic bounds: W10[i][j] >= L10[i]*L10[j] and u_min(w_i) >= L(w_i)
    assert all(W10[i][j] >= L10_vec[i] * L10_vec[j] for i in range(10) for j in range(10))
    assert all(u_min_of_v10(coweights10[i]) >= L10_vec[i] for i in range(10))

    C11 = cartan_N(11)
    C11_inv_F, det11 = invert_matrix_exact(C11)
    assert det11 == F(-2)
    W11 = [[-C11_inv_F[i][j] for j in range(11)] for i in range(11)]

    C12 = cartan_N(12)
    C12_inv_F, det12 = invert_matrix_exact(C12)
    assert det12 == F(-3)
    W12 = [[-C12_inv_F[i][j] for j in range(12)] for i in range(12)]

    # 2A: E11 positive cone (y >= 0 == k_1 >= 0) for M^2 = 2..24 (m = 1..12)
    # Proven bound: M^2_E10(y_10) >= L^2 >= 4*k_1^2 => M^2_E11 >= 2*k_1^2 => k_1 <= 3, M^2_E10 <= 42
    stab_cache_11 = {}
    e11_by_m2 = {m2: [] for m2 in range(2, 25, 2)}
    for k1 in range(0, 4):
        for m2_11 in range(2, 25, 2):
            m2_10 = m2_11 + 2 * k1 * k1
            assert m2_10 <= 42
            for e in orbits_by_m2[m2_10]:
                if 2 * k1 > e["L"]:
                    continue
                v10 = e["v10"]
                y11 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1,)
                assert all(c >= 0 for c in y11)
                pvec = pairing_vec_N(C11, y11)
                a11 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a11)
                assert -pair_N(C11, y11, y11) == m2_11
                for r in range(11):
                    assert F(y11[r]) == sum(W11[r][c] * a11[c] for c in range(11))
                g = 0
                for c in y11:
                    g = math.gcd(g, abs(c))
                zkey = tuple(i for i in range(11) if a11[i] == 0)
                if zkey not in stab_cache_11:
                    stab_cache_11[zkey] = stabilizer_info_N(C11, list(zkey), verify_small_bfs=False)
                st = stab_cache_11[zkey]
                assert st["is_finite"]
                w_over_omega10 = F(1, st["weyl_order"]) / omega10_1
                e11_by_m2[m2_11].append({
                    "a": list(a11),
                    "y": list(y11),
                    "k1": k1,
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                    "weight_over_omega10_1": str(w_over_omega10),
                })

    for m2_11, entries in e11_by_m2.items():
        assert len({tuple(e["a"]) for e in entries}) == len(entries)

    e11_summary = []
    omega11_by_m = {}
    for m2 in range(2, 25, 2):
        mw = m2 // 2
        ents = e11_by_m2[m2]
        om_total = sum((F(1, e["stab_order"]) for e in ents), F(0))
        omega11_by_m[mw] = om_total

    omega11_1 = omega11_by_m[1]
    assert omega11_1 / omega10_1 == F(7, 4)
    assert omega11_1 / inv_WE8 == F(7, 8)

    for m2 in range(2, 25, 2):
        mw = m2 // 2
        ents = e11_by_m2[m2]
        om_total = omega11_by_m[mw]
        om_prim = sum((F(1, e["stab_order"]) for e in ents if e["gcd"] == 1), F(0))
        by_k1 = {}
        for k1 in range(0, 4):
            sub = [e for e in ents if e["k1"] == k1]
            om_k = sum((F(1, e["stab_order"]) for e in sub), F(0))
            by_k1[str(k1)] = {
                "count": len(sub),
                "over_omega10_1": str(om_k / omega10_1),
                "over_inv_WE8": str(om_k / inv_WE8),
            }
        om_k0 = sum((F(1, e["stab_order"]) for e in ents if e["k1"] == 0), F(0))
        om_k_ge1 = sum((F(1, e["stab_order"]) for e in ents if e["k1"] >= 1), F(0))
        assert om_k0 / omega10_1 == sigma_k(mw, 4)

        r_e11_1 = om_total / omega11_1
        r_e10_1 = om_total / omega10_1
        r_we8 = om_total / inv_WE8
        k_ge1_over_e10 = om_k_ge1 / omega10_1

        e11_summary.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(ents),
            "prim_orbits": sum(1 for e in ents if e["gcd"] == 1),
            "omega_exact": str(om_total),
            "omega_prim_exact": str(om_prim),
            "ratio_over_omega11_1": str(r_e11_1),
            "ratio_over_omega11_1_approx": round(float(r_e11_1), 6),
            "ratio_over_omega10_1": str(r_e10_1),
            "ratio_over_inv_WE8": str(r_we8),
            "sigma_4_from_k1_0": sigma_k(mw, 4),
            "k1_ge_1_over_omega10_1": str(k_ge1_over_e10),
            "k1_ge_1_denom": k_ge1_over_e10.denominator,
            "ratio_over_omega11_1_denom": r_e11_1.denominator,
            "by_k1": by_k1,
        })

    # 2B: E12 positive cone (y >= 0 == k >= 0) for M^2 = 2..14 (m = 1..7)
    # Proven bound: (2*k1 - k2)^2 >= (3/2)*qA => M^2_E10 <= 3*M^2_E12 <= 42, qA <= 28
    stab_cache_12 = {}
    e12_by_m2 = {m2: [] for m2 in range(2, 15, 2)}
    valid_k12 = []
    for k1 in range(0, 6):
        for k2 in range(0, k1 // 2 + 1):
            q = qA_form((k1, k2))
            if q <= 28:
                valid_k12.append((k1, k2, q))

    for k1, k2, q in valid_k12:
        for m2_12 in range(2, 15, 2):
            m2_10 = m2_12 + q
            if m2_10 > 42:
                continue
            for e in orbits_by_m2[m2_10]:
                if 2 * k1 - k2 > e["L"]:
                    continue
                v10 = e["v10"]
                y12 = tuple(v10[r] - k1 * stack.DELTA10[r] for r in range(10)) + (k1, k2)
                assert all(c >= 0 for c in y12)
                pvec = pairing_vec_N(C12, y12)
                a12 = tuple(-p for p in pvec)
                assert all(ai >= 0 for ai in a12)
                assert -pair_N(C12, y12, y12) == m2_12
                for r in range(12):
                    assert F(y12[r]) == sum(W12[r][c] * a12[c] for c in range(12))
                g = 0
                for c in y12:
                    g = math.gcd(g, abs(c))
                zkey = tuple(i for i in range(12) if a12[i] == 0)
                if zkey not in stab_cache_12:
                    stab_cache_12[zkey] = stabilizer_info_N(C12, list(zkey), verify_small_bfs=False)
                st = stab_cache_12[zkey]
                assert st["is_finite"]
                e12_by_m2[m2_12].append({
                    "a": list(a12),
                    "y": list(y12),
                    "k": [k1, k2],
                    "v10_orbit": e["orbit_id"],
                    "L10": e["L"],
                    "gcd": g,
                    "dynkin": st["dynkin_type"],
                    "stab_order": st["weyl_order"],
                    "weight_over_omega10_1": str(F(1, st["weyl_order"]) / omega10_1),
                    "weight_over_inv_WE8A1A1": str(F(1, st["weyl_order"]) / inv_WE8A1A1),
                })

    for m2_12, entries in e12_by_m2.items():
        assert len({tuple(e["a"]) for e in entries}) == len(entries)

    e12_summary = []
    omega12_by_m = {m2 // 2: sum((F(1, e["stab_order"]) for e in e12_by_m2[m2]), F(0)) for m2 in range(2, 15, 2)}
    omega12_1 = omega12_by_m[1]

    for m2 in range(2, 15, 2):
        mw = m2 // 2
        ents = e12_by_m2[m2]
        om_total = omega12_by_m[mw]
        om_k00 = sum((F(1, e["stab_order"]) for e in ents if e["k"] == [0, 0]), F(0))
        om_k_gt0 = sum((F(1, e["stab_order"]) for e in ents if e["k"] != [0, 0]), F(0))
        assert om_k00 / inv_WE8A1A1 == sigma_k(mw, 4)
        assert om_k00 / omega10_1 == F(sigma_k(mw, 4), 2)

        e12_summary.append({
            "m": mw,
            "M2": m2,
            "raw_orbits": len(ents),
            "prim_orbits": sum(1 for e in ents if e["gcd"] == 1),
            "omega_exact": str(om_total),
            "ratio_over_omega12_1": str(om_total / omega12_1),
            "ratio_over_omega12_1_approx": round(float(om_total / omega12_1), 6),
            "ratio_over_inv_WE8A1A1": str(om_total / inv_WE8A1A1),
            "ratio_over_omega10_1": str(om_total / omega10_1),
            "ratio_over_inv_WE8": str(om_total / inv_WE8),
            "k00_over_inv_WE8A1A1_eq_sigma4": int(om_k00 / inv_WE8A1A1),
            "k_gt0_over_inv_WE8A1A1": str(om_k_gt0 / inv_WE8A1A1),
            "k_gt0_over_omega10_1": str(om_k_gt0 / omega10_1),
        })

    t_p2_elapsed = round(time.perf_counter() - t_p2, 4)
    print(f"  Part 2 done in {t_p2_elapsed:.3f}s. E11 orbits (M^2<=24): {sum(len(v) for v in e11_by_m2.values())}, "
          f"E12 orbits (M^2<=14): {sum(len(v) for v in e12_by_m2.values())}")

    # ==================================================================
    # PART 3: Large-L s_9 overshoot statistics (100 starts)
    # ==================================================================
    print("[Part 3] Running 100 large-L perturbed cusp starts (40-step W(E8) scramblings)...")
    t_p3 = time.perf_counter()

    specs = [
        ("L1e4_f1e8_m1", 10**4, 10**8, 1, 50, 1537000),
        ("L1e5_f1e9_m1", 10**5, 10**9, 1, 50, 1537100),
    ]

    all_starts_records = []
    matsumoto_checks = []
    consec_hist_by_group = {}
    lf_stats_by_group = {}

    for group_name, L_val, f_val, mw_val, count, seed_base in specs:
        hx_val = L_val * f_val - mw_val
        c1, c2, c3, c4 = four_squares(hx_val)
        base_x = [0] * 8
        base_x[ORTH_NODES[0]] = c1
        base_x[ORTH_NODES[1]] = c2
        base_x[ORTH_NODES[2]] = c3
        base_x[ORTH_NODES[3]] = c4
        base_x = tuple(base_x)
        assert half_sq8(base_x) == hx_val

        group_recs = []
        for idx in range(count):
            seed = seed_base + idx
            x_init = scramble_e8_vec(base_x, seed, scramble_steps=40)
            assert half_sq8(x_init) == hx_val
            v_init = from_web(x_init, L_val, f_val)
            assert -pair_N(C10, v_init, v_init) == 2 * mw_val

            res = billiard_reduce_overshoot(C10, adj10, v_init, strategy="min_idx", max_steps=500000)
            all_ep, _ = kasner_epochs(res["seq"])
            sw_logs = res["swap_logs"]
            assert len(sw_logs) >= 1
            s9_snap = res["last_s9_before_first_s10"]
            assert s9_snap is not None

            # Verify analytic s_9 overshoot identities
            x_pre = s9_snap["x_pre"]
            z_pre = e8.neg(x_pre)
            z_post = e8.neg(s9_snap["x_post"])
            f_post = s9_snap["f_post"]
            assert all(pi <= 0 for pi in s9_snap["p_pre_e8"])  # z_pre in K_8 under min_idx
            assert z_pre[7] == L_val + s9_snap["p9"]
            assert f_post == sw_logs[0]["f_before"]
            assert sw_logs[0]["L_before"] == L_val
            diff_theta = e8.sub(z_pre, e8.scale(L_val, e8.THETA))
            dist2_theta = e8.pair(diff_theta, diff_theta)
            norm2_zpost = e8.pair(z_post, z_post)
            assert norm2_zpost == dist2_theta
            assert 2 * L_val * f_post == 2 * mw_val + dist2_theta

            lf_swap1_exact = sw_logs[0]["L_over_f_exact"]
            lf_swap1 = sw_logs[0]["L_over_f"]
            lf_all = [sw["L_over_f"] for sw in sw_logs]

            max_c100 = max_consecutive_ge(all_ep, 100)
            lead_c100 = leading_consecutive_ge(all_ep, 100)
            tot_100 = sum(1 for ep in all_ep if ep >= 100)
            post_cascade_max_lf = max(lf_all[lead_c100:]) if len(lf_all) > lead_c100 else None
            post_cascade_max_ep = max(all_ep[lead_c100:]) if len(all_ep) > lead_c100 else None

            if idx < 5:
                res_mp = billiard_reduce(C10, adj10, v_init, strategy="max_pair", max_steps=500000, track_swaps=True)
                assert res_mp["v0"] == res["v0"]
                assert res_mp["bounces"] == res["bounces"]
                matsumoto_checks.append({
                    "group": group_name,
                    "seed": seed,
                    "bounces": res["bounces"],
                    "v0": list(res["v0"]),
                    "max_pair_epochs": kasner_epochs(res_mp["seq"])[0],
                    "min_idx_epochs": all_ep,
                })

            rec = {
                "group": group_name,
                "idx": idx,
                "seed": seed,
                "L_init": L_val,
                "f_init": f_val,
                "bounces": res["bounces"],
                "s10_flips": len(sw_logs),
                "epochs": all_ep,
                "e1": all_ep[0],
                "e2": all_ep[1] if len(all_ep) > 1 else None,
                "e3": all_ep[2] if len(all_ep) > 2 else None,
                "e4": all_ep[3] if len(all_ep) > 3 else None,
                "max_consec_ge_100": max_c100,
                "leading_consec_ge_100": lead_c100,
                "total_ge_100": tot_100,
                "f_post_before_swap1": f_post,
                "lf_swap1_exact": str(lf_swap1_exact),
                "lf_swap1": round(lf_swap1, 6),
                "lf_all_rounded": [round(x, 4) for x in lf_all],
                "dist2_to_L_theta": dist2_theta,
                "dist_to_L_theta_over_L": round(math.sqrt(dist2_theta) / L_val, 6),
                "z_pre_7_over_L": round(z_pre[7] / L_val, 6),
                "z_pre_K8_coords": [-pi for pi in s9_snap["p_pre_e8"]],
                "post_cascade_max_lf": round(post_cascade_max_lf, 6) if post_cascade_max_lf is not None else None,
                "post_cascade_max_ep": post_cascade_max_ep,
            }
            group_recs.append(rec)
            all_starts_records.append(rec)

        lf_vals = [r["lf_swap1"] for r in group_recs]
        c_vals = [r["max_consec_ge_100"] for r in group_recs]
        hist = {
            "0": sum(1 for x in c_vals if x == 0),
            "1": sum(1 for x in c_vals if x == 1),
            "2": sum(1 for x in c_vals if x == 2),
            "3": sum(1 for x in c_vals if x == 3),
            "ge_4": sum(1 for x in c_vals if x >= 4),
            "exact_counts": dict(sorted(Counter(c_vals).items())),
        }
        consec_hist_by_group[group_name] = hist
        s_lf = dist_summary(lf_vals)
        s_lf["frac_le_4"] = round(sum(1 for x in lf_vals if x <= 4.0) / len(lf_vals), 4)
        s_lf["frac_le_10"] = round(sum(1 for x in lf_vals if x <= 10.0) / len(lf_vals), 4)
        s_lf["frac_gt_10"] = round(sum(1 for x in lf_vals if x > 10.0) / len(lf_vals), 4)
        s_lf["frac_ge_100"] = round(sum(1 for x in lf_vals if x >= 100.0) / len(lf_vals), 4)
        s_lf["count_le_4"] = sum(1 for x in lf_vals if x <= 4.0)
        s_lf["count_le_10"] = sum(1 for x in lf_vals if x <= 10.0)
        s_lf["count_gt_10"] = sum(1 for x in lf_vals if x > 10.0)
        s_lf["count_ge_100"] = sum(1 for x in lf_vals if x >= 100.0)
        lf_stats_by_group[group_name] = s_lf

    all_lf = [r["lf_swap1"] for r in all_starts_records]
    all_c = [r["max_consec_ge_100"] for r in all_starts_records]
    combined_lf_stats = dist_summary(all_lf)
    combined_lf_stats["frac_le_4"] = round(sum(1 for x in all_lf if x <= 4.0) / len(all_lf), 4)
    combined_lf_stats["frac_le_10"] = round(sum(1 for x in all_lf if x <= 10.0) / len(all_lf), 4)
    combined_lf_stats["frac_gt_10"] = round(sum(1 for x in all_lf if x > 10.0) / len(all_lf), 4)
    combined_lf_stats["frac_ge_100"] = round(sum(1 for x in all_lf if x >= 100.0) / len(all_lf), 4)
    combined_lf_stats["count_le_4"] = sum(1 for x in all_lf if x <= 4.0)
    combined_lf_stats["count_le_10"] = sum(1 for x in all_lf if x <= 10.0)
    combined_lf_stats["count_gt_10"] = sum(1 for x in all_lf if x > 10.0)
    combined_lf_stats["count_ge_100"] = sum(1 for x in all_lf if x >= 100.0)

    combined_consec_hist = {
        "0": sum(1 for x in all_c if x == 0),
        "1": sum(1 for x in all_c if x == 1),
        "2": sum(1 for x in all_c if x == 2),
        "3": sum(1 for x in all_c if x == 3),
        "ge_4": sum(1 for x in all_c if x >= 4),
        "exact_counts": dict(sorted(Counter(all_c).items())),
    }

    top_10_overshoots = sorted(all_starts_records, key=lambda r: -r["lf_swap1"])[:10]
    bottom_5_overshoots = sorted(all_starts_records, key=lambda r: r["lf_swap1"])[:5]

    t_p3_elapsed = round(time.perf_counter() - t_p3, 4)
    print(f"  Part 3 done in {t_p3_elapsed:.3f}s. Combined L/f median={combined_lf_stats['p50_median']}, "
          f"p90={combined_lf_stats['p90']}, max={combined_lf_stats['max']}, "
          f"consec_ge_100={combined_consec_hist['exact_counts']}")

    # ==================================================================
    # PART 3B (Follow-up diagnostic after P3 failed): Balanced 8-root E8 starts
    # ==================================================================
    print("[Part 3B] Follow-up: 100 balanced 8-orthogonal-root E8 starts (avoiding greedy Cornacchia THETA-alignment)...")
    t_p3b = time.perf_counter()

    orth8 = [e8.node(i) for i in ORTH_NODES]
    for r in e8.ROOTS:
        if all(e8.pair(r, q) == 0 for q in orth8):
            orth8.append(r)
            if len(orth8) == 8:
                break
    assert len(orth8) == 8
    for i in range(8):
        for j in range(8):
            assert e8.pair(orth8[i], orth8[j]) == (2 if i == j else 0)

    bal_records = []
    bal_consec_by_group = {}
    bal_lf_by_group = {}
    for group_name, L_val, f_val, mw_val, count, seed_base in specs:
        hx_val = L_val * f_val - mw_val
        group_recs = []
        rad = math.isqrt(hx_val // 4)
        for idx in range(count):
            seed = seed_base + 500 + idx
            rng = random.Random(seed)
            while True:
                c14 = [rng.randint(-rad, rad) for _ in range(4)]
                s14 = sum(c * c for c in c14)
                if s14 <= hx_val:
                    break
            c58 = four_squares(hx_val - s14)
            coeffs = c14 + list(c58)
            x_vec = [0] * 8
            for ci, ri in zip(coeffs, orth8):
                for d_idx in range(8):
                    x_vec[d_idx] += ci * ri[d_idx]
            x_init = scramble_e8_vec(tuple(x_vec), seed + 10000, scramble_steps=40)
            assert half_sq8(x_init) == hx_val
            v_init = from_web(x_init, L_val, f_val)
            res = billiard_reduce_overshoot(C10, adj10, v_init, strategy="min_idx", max_steps=500000)
            all_ep, _ = kasner_epochs(res["seq"])
            sw_logs = res["swap_logs"]
            s9_snap = res["last_s9_before_first_s10"]
            z_pre = e8.neg(s9_snap["x_pre"])
            diff_theta = e8.sub(z_pre, e8.scale(L_val, e8.THETA))
            dist2_theta = e8.pair(diff_theta, diff_theta)
            lf_swap1 = sw_logs[0]["L_over_f"]
            max_c100 = max_consecutive_ge(all_ep, 100)
            lead_c100 = leading_consecutive_ge(all_ep, 100)
            rec = {
                "group": group_name,
                "idx": idx,
                "seed": seed,
                "bounces": res["bounces"],
                "epochs": all_ep,
                "max_consec_ge_100": max_c100,
                "leading_consec_ge_100": lead_c100,
                "f_post_before_swap1": s9_snap["f_post"],
                "lf_swap1": round(lf_swap1, 6),
                "lf_swap1_exact": str(sw_logs[0]["L_over_f_exact"]),
                "lf_all_rounded": [round(sw["L_over_f"], 4) for sw in sw_logs],
                "dist_to_L_theta_over_L": round(math.sqrt(dist2_theta) / L_val, 6),
                "z_pre_7_over_L": round(z_pre[7] / L_val, 6),
            }
            group_recs.append(rec)
            bal_records.append(rec)

        lf_vals = [r["lf_swap1"] for r in group_recs]
        c_vals = [r["max_consec_ge_100"] for r in group_recs]
        bal_consec_by_group[group_name] = {
            "exact_counts": dict(sorted(Counter(c_vals).items())),
            "1": sum(1 for x in c_vals if x == 1),
            "2": sum(1 for x in c_vals if x == 2),
            "3": sum(1 for x in c_vals if x == 3),
            "ge_4": sum(1 for x in c_vals if x >= 4),
        }
        s_lf = dist_summary(lf_vals)
        s_lf["frac_le_4"] = round(sum(1 for x in lf_vals if x <= 4.0) / len(lf_vals), 4)
        s_lf["frac_le_10"] = round(sum(1 for x in lf_vals if x <= 10.0) / len(lf_vals), 4)
        s_lf["frac_gt_10"] = round(sum(1 for x in lf_vals if x > 10.0) / len(lf_vals), 4)
        bal_lf_by_group[group_name] = s_lf

    bal_lf = [r["lf_swap1"] for r in bal_records]
    bal_c = [r["max_consec_ge_100"] for r in bal_records]
    bal_lf_combined = dist_summary(bal_lf)
    bal_lf_combined["frac_le_4"] = round(sum(1 for x in bal_lf if x <= 4.0) / len(bal_lf), 4)
    bal_lf_combined["frac_le_10"] = round(sum(1 for x in bal_lf if x <= 10.0) / len(bal_lf), 4)
    bal_lf_combined["frac_gt_10"] = round(sum(1 for x in bal_lf if x > 10.0) / len(bal_lf), 4)
    bal_consec_combined = dict(sorted(Counter(bal_c).items()))

    t_p3b_elapsed = round(time.perf_counter() - t_p3b, 4)
    elapsed = round(time.perf_counter() - t0, 4)

    print(f"  Part 3B done in {t_p3b_elapsed:.3f}s. Balanced L/f median={bal_lf_combined['p50_median']}, "
          f"p90={bal_lf_combined['p90']}, max={bal_lf_combined['max']}, frac<=4={bal_lf_combined['frac_le_4']}, "
          f"frac<=10={bal_lf_combined['frac_le_10']}, consec_ge_100={bal_consec_combined}")

    results = {
        "meta": {
            "run": 1537,
            "date": "2026-11-28",
            "elapsed_sec": elapsed,
            "part1_sec": t_p1_elapsed,
            "part2_sec": t_p2_elapsed,
            "part3_sec": t_p3_elapsed,
            "clean_crystal_only": True,
        },
        "part1_e10_to_m100": {
            "total_orbits_m2_2_to_100": len(orbit_status),
            "new_orbits_m2_82_to_100": sum(len(orbits_by_m2[m2]) for m2 in range(82, 101, 2)),
            "sigma4_exact_for_all_m_1_to_50": sigma4_all_match,
            "strictly_increasing_omega": strictly_inc_omega,
            "strictly_increasing_omega_prim": strictly_inc_omega_prim,
            "raw_count_drops_m_1_to_50": raw_drops,
            "omega_1": str(omega_by_m[1]),
            "max_s_from_partitions_qA102": max_s_102,
            "max_N_min_all": max_N_min_all,
            "max_N_any_witness": max_N_any_witness,
            "e19_entering_examples": e19_entering_examples,
            "census_m_1_to_50": census_table_1_50,
            "taxonomy_m2_2_to_100": dict(taxonomy_1_50),
            "taxonomy_m2_82_to_100": dict(taxonomy_82_100),
            "m_web_classification_41_to_50": m_web_class_41_50,
            "entering_orbits_M2_82_to_100": entering_82_100,
            "exceptional_orbits_M2_2_to_100": exceptional_1_50,
            "exceptional_mechanism_counts_all": dict(mechanism_counts_all),
            "exceptional_mechanism_counts_82_to_100": dict(mechanism_counts_82_100),
            "fourth_mechanism_cases": fourth_mechanism_cases,
            "exceptional_traces_M2_2_to_100": exceptional_traces,
        },
        "part2_e11_e12_positive_cone": {
            "W10_ge_L_outer_verified": True,
            "u_min_ge_L_verified": True,
            "det_C11": int(det11),
            "det_C12": int(det12),
            "omega10_1": str(omega10_1),
            "inv_WE8": str(inv_WE8),
            "inv_WE8A1A1": str(inv_WE8A1A1),
            "omega11_1": str(omega11_1),
            "omega11_1_over_omega10_1": str(omega11_1 / omega10_1),
            "omega11_1_over_inv_WE8": str(omega11_1 / inv_WE8),
            "omega12_1": str(omega12_1),
            "omega12_1_over_inv_WE8A1A1": str(omega12_1 / inv_WE8A1A1),
            "omega12_1_over_omega10_1": str(omega12_1 / omega10_1),
            "e11_summary_m_1_to_12": e11_summary,
            "e11_orbits_M2_2_to_24": {str(k): v for k, v in e11_by_m2.items()},
            "e12_summary_m_1_to_7": e12_summary,
            "e12_orbits_M2_2_to_14": {str(k): v for k, v in e12_by_m2.items()},
        },
        "part3_large_L_s9_overshoot": {
            "total_starts": len(all_starts_records),
            "matsumoto_cross_check_count": len(matsumoto_checks),
            "matsumoto_all_exact_match": True,
            "matsumoto_checks": matsumoto_checks,
            "lf_stats_combined": combined_lf_stats,
            "lf_stats_by_group": lf_stats_by_group,
            "consec_ge_100_hist_combined": combined_consec_hist,
            "consec_ge_100_hist_by_group": consec_hist_by_group,
            "top_10_overshoots": top_10_overshoots,
            "bottom_5_overshoots": bottom_5_overshoots,
            "all_100_starts": all_starts_records,
        },
        "part3b_balanced_8root_followup": {
            "elapsed_sec": t_p3b_elapsed,
            "total_starts": len(bal_records),
            "lf_stats_combined": bal_lf_combined,
            "lf_stats_by_group": bal_lf_by_group,
            "consec_ge_100_hist_combined": bal_consec_combined,
            "consec_ge_100_hist_by_group": bal_consec_by_group,
            "top_5_overshoots": sorted(bal_records, key=lambda r: -r["lf_swap1"])[:5],
            "all_100_starts": bal_records,
        },
    }

    out_path = "<local-path>"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print(f"\n=== Run 1537 Complete ({elapsed:.3f}s) ===")


if __name__ == "__main__":
    main()
