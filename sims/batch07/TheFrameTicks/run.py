"""A4 TheFrameTicks: affine E8 turn T (30 ticks a day), root orbits, conserved quantities,
and comparison with the E12 spatial walk step."""
import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
e8 = lh.e8
stack = lh.stack
ip = lh.ip


def apply_affine_turn(order, v9):
    """Apply reflections in `order` (first element applied first) on 9-dim affine E8 vector."""
    cur = tuple(v9)
    for idx in order:
        cur = stack.mirror(stack.C9, idx, cur)
    return cur


def analyze_order(name, order):
    # Check W^30 == I and find b such that T^30(alpha + n delta) = alpha + (n + <alpha, b>) delta
    W_ok = True
    f_map = {}
    for alpha in lh.ROOTS:
        v = stack.of_pair(alpha, 0)
        for _ in range(30):
            v = apply_affine_turn(order, v)
        if stack.w_of(v) != alpha:
            W_ok = False
        f_map[alpha] = stack.frame_of(v)
    # Solve <node_i, b> = f_map[node_i] => b in simple-root coords via solve_cartan
    b_vec = lh.solve_cartan([f_map[e8.node(i)] for i in range(8)])
    b_sq = ip(b_vec, b_vec)
    b_check = all(ip(a, b_vec) == f_map[a] for a in lh.ROOTS)
    f_hist = dict(sorted(Counter(f_map.values()).items()))

    # Follow key roots through 30 ticks
    probes = [
        ("e_L[1]", lh.copy_member("e", 1)),
        ("-e_L[1]", lh.copy_member("e", 1, neg=True)),
        ("e^c[1]", lh.copy_member("e^c", 1)),
        ("-e^c[1]", lh.copy_member("e^c", 1, neg=True)),
        ("nu_L[1]", lh.copy_member("nu", 1)),
        ("u_L[1]", lh.copy_member("u", 1)[0]),
    ]
    orbits = {}
    for pname, r0 in probes:
        v = stack.of_pair(r0, 0)
        ticks = []
        for t in range(31):
            alpha = stack.w_of(v)
            n_frame = stack.frame_of(v)
            ticks.append({
                "t": t,
                "alpha": list(alpha),
                "frame": n_frame,
                "kind": lh.classify_root(alpha),
                "Q": str(lh.charges.electric(alpha)),
                "twoT3": int(ip(alpha, lh.N2)),
                "Y": str(lh.charges.hyper_A(alpha)),
                "BL": str(ip(alpha, lh.BLv)),
                "colour": [int(ip(alpha, lh.N1)), int(ip(alpha, lh.N3))],
            })
            v = apply_affine_turn(order, v)

        # Return time to same E8 projection alpha == r0
        first_proj_return = next(t for t in range(1, 31) if tuple(ticks[t]["alpha"]) == r0)
        f_val = f_map[r0]
        expected_period = 30 // math.gcd(30, abs(f_val)) if f_val != 0 else first_proj_return
        frames_at_return = ticks[first_proj_return]["frame"]

        # Check which labels are kept tick-by-tick
        kept_Q = len({tk["Q"] for tk in ticks[:-1]}) == 1
        kept_col = len({tuple(tk["colour"]) for tk in ticks[:-1]}) == 1
        kept_BL = len({tk["BL"] for tk in ticks[:-1]}) == 1
        kept_f = len({f_map[tuple(tk["alpha"])] for tk in ticks[:-1]}) == 1

        # 30-tick orbit average of alpha: (1/30) sum_{t=0..29} W^t alpha
        avg_alpha = tuple(F(sum(ticks[t]["alpha"][i] for t in range(30)), 30) for i in range(8))
        expected_avg = tuple(F(f_val, 30) * x for x in b_vec)
        avg_matches_fb = (avg_alpha == expected_avg)
        avg_Q = ip(avg_alpha, lh.Qv)
        avg_BL = ip(avg_alpha, lh.BLv)

        orbits[pname] = {
            "f_day": f_val,
            "proj_return_ticks": first_proj_return,
            "expected_coil_period": expected_period,
            "frames_at_return": frames_at_return,
            "kept_tick_by_tick": {"Q": kept_Q, "colour": kept_col, "BL": kept_BL, "f(alpha)": kept_f},
            "day_return_identical_projection": tuple(ticks[30]["alpha"]) == r0 and ticks[30]["frame"] == f_val,
            "orbit_avg_eq_f_over_30_b": avg_matches_fb,
            "orbit_avg_Q": str(avg_Q),
            "initial_Q": ticks[0]["Q"],
            "orbit_avg_BL": str(avg_BL),
            "initial_BL": ticks[0]["BL"],
            "ticks": ticks,
        }

    # Check parity of f(alpha) across 240 roots (CRY-831 comparison)
    odd_f_count = sum(1 for a in lh.ROOTS if f_map[a] % 2 != 0)
    even_f_count = sum(1 for a in lh.ROOTS if f_map[a] % 2 == 0)

    return {
        "order_indices": order,
        "W30_eq_I": W_ok,
        "b_vector": [str(x) for x in b_vec],
        "b_sq": str(b_sq),
        "f_eq_pair_b": b_check,
        "f_histogram": f_hist,
        "odd_f_roots": odd_f_count,
        "even_f_roots": even_f_count,
        "orbits": orbits,
    }


def main():
    # 1. Reverse order [8,7,6,5,4,3,2,1,0] (s_8 first, "out from the hub" / CRY-252)
    # 2. Bipartite order [8, 0,3,5,7, 1,2,4,6]
    res = {
        "reverse_order": analyze_order("reverse", [8, 7, 6, 5, 4, 3, 2, 1, 0]),
        "bipartite_order": analyze_order("bipartite", [8, 0, 3, 5, 7, 1, 2, 4, 6]),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)

    # Compact console summary (skip full 31-tick arrays in stdout)
    for key in ("reverse_order", "bipartite_order"):
        d = res[key]
        print(f"=== {key}: W^30=I: {d['W30_eq_I']}, |b|^2={d['b_sq']}, odd_f={d['odd_f_roots']}, even_f={d['even_f_roots']} ===")
        print("  f_hist:", d["f_histogram"])
        for pname, orb in d["orbits"].items():
            print(f"  {pname:8s}: f={orb['f_day']:2d}, period={orb['proj_return_ticks']:2d}, frames_on={orb['frames_at_return']:2d}, "
                  f"kept={orb['kept_tick_by_tick']}, avg==fb/30:{orb['orbit_avg_eq_f_over_30_b']}, "
                  f"Q0={orb['initial_Q']}->avgQ={orb['orbit_avg_Q']}")


if __name__ == "__main__":
    main()
