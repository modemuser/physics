#!/usr/bin/env python3
"""
Batch 22 — T2: TheCrowdTemperatureOnTheHinge
Exact evaluation of the crowd temperature T_c on Hinge:
  1/T_c = ln(alpha/omega) = -2 phi = -2 artanh(u) = -ln(tan^2 lambda) = 2 ln tan(pi/4 - theta/2)
  S_c = -alpha ln alpha - omega ln omega, dS_c/domega = 1/T_c
Special points (+0, +-inf, negative population inversion, -0) AND all 23 E8 W-rings
(plain share omega_plain and mean-square share omega_ms from Batch 21 M6).
"""
import json
import math
from pathlib import Path
import sys
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "TheChiGap"))
from run import E8, W, THETA, SEEDS23, pair


def crowd_entry(label, alpha, omega):
    if alpha <= 0.0:
        return {"label": label, "alpha": 0.0, "omega": 1.0, "phi": float("inf"),
                "beta_c": float("-inf"), "T_c": -0.0, "S_c": 0.0, "kind": "limit (-0, hottest)"}
    if omega <= 0.0:
        return {"label": label, "alpha": 1.0, "omega": 0.0, "phi": float("-inf"),
                "beta_c": float("inf"), "T_c": +0.0, "S_c": 0.0, "kind": "empty start (+0, coldest)"}
    phi = 0.5 * math.log(omega / alpha)
    beta_c = math.log(alpha / omega)
    if abs(beta_c) < 1e-14:
        T_c = float("inf")
        kind = "equator (infinite)"
    elif beta_c > 0:
        T_c = 1.0 / beta_c
        kind = "cold (alpha > omega, T_c > 0)"
    else:
        T_c = 1.0 / beta_c
        kind = "hot/inverted (omega > alpha, T_c < 0)"
    S_c = -alpha * math.log(alpha) - omega * math.log(omega)
    return {"label": label, "alpha": alpha, "omega": omega, "phi": phi,
            "beta_c": beta_c, "T_c": T_c, "S_c": S_c, "kind": kind}


def main():
    lines = ["=== T2: TheCrowdTemperatureOnTheHinge ==="]
    specials = [
        crowd_entry("Empty start (alpha=1)", 1.0, 0.0),
        crowd_entry("Cold (alpha=0.75)", 0.75, 0.25),
        crowd_entry("Empty space / Equator (alpha=0.5)", 0.5, 0.5),
        crowd_entry("Mass side (alpha=1/3, omega=2/3)", 1.0 / 3.0, 2.0 / 3.0),
        crowd_entry("Near horizon (alpha=0.05)", 0.05, 0.95),
        crowd_entry("Limit / Black sphere (alpha=0)", 0.0, 1.0),
    ]
    lines.append("\n--- Special Hinge Points ---")
    for s in specials:
        lines.append(f"{s['label']:36s} | phi={s['phi']:+8.4f} | beta_c={s['beta_c']:+8.4f} | T_c={s['T_c']:+9.4f} | S_c={s['S_c']:.5f} | {s['kind']}")

    lines.append("\n--- Whole Frame (240 roots) & All 23 E8 W-Rings ---")
    ring_rows = []
    # Whole frame plain & ms from Batch 21 M6
    wf_plain = crowd_entry("WholeFrame_plain (19/40)", 21.0 / 40.0, 19.0 / 40.0)
    wf_ms = crowd_entry("WholeFrame_ms (1/2)", 0.5, 0.5)
    ring_rows.extend([wf_plain, wf_ms])

    counts_plain = {"cold": 0, "equator": 0, "hot": 0, "limit": 0}
    counts_ms = {"cold": 0, "equator": 0, "hot": 0, "limit": 0}

    for idx, (seed_l, L) in enumerate(SEEDS23):
        s = np.array(seed_l, dtype=np.int64)
        cur = s.copy()
        gs = []
        for _ in range(L):
            gs.append(pair(W @ cur, THETA))
            cur = W @ cur
        g_arr = np.array(gs, dtype=np.float64)
        omega_p = float(np.mean(g_arr != 0))
        omega_m = float(np.mean(g_arr ** 2))
        ep = crowd_entry(f"Ring_{idx:02d}_L{L:02d}_plain", 1.0 - omega_p, omega_p)
        em = crowd_entry(f"Ring_{idx:02d}_L{L:02d}_ms", 1.0 - omega_m, omega_m)
        for tag, e, cdict in [("plain", ep, counts_plain), ("ms", em, counts_ms)]:
            if "limit" in e["kind"]:
                cdict["limit"] += 1
            elif "equator" in e["kind"]:
                cdict["equator"] += 1
            elif "cold" in e["kind"]:
                cdict["cold"] += 1
            else:
                cdict["hot"] += 1
        ring_rows.append({"idx": idx, "L": L, "plain": ep, "ms": em})
        lines.append(f"Ring {idx:2d} (L={L:2d}): plain T_c={ep['T_c']:+8.4f} ({ep['kind']:30s}) | "
                     f"ms T_c={em['T_c']:+8.4f} ({em['kind']})")

    lines.append(f"\nCounts (plain, 23 rings): {counts_plain}")
    lines.append(f"Counts (ms, 23 rings):    {counts_ms}")
    print("\n".join(lines))
    out = {"specials": specials, "whole_frame": [wf_plain, wf_ms], "rings": ring_rows,
           "counts_plain": counts_plain, "counts_ms": counts_ms}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
