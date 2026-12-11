#!/usr/bin/env python3
"""
Batch 22 — K2: IsTheRateLawForced
Test three candidate origins of d omega / dt = c * alpha * omega:
  (a) BOT-126 applied to the whole: d theta / dt = c * alpha * omega (compare ODE against d omega/dt = c alpha omega)
  (b) Mass-action marking rule: mark rate proportional to alpha * omega -> d omega/dt = c * alpha * omega (c free)
  (c) E9 stack day shift (CRY-080 / Batch 21 M3): exact count of climbing, falling, staying roots on 240 E8 roots!
"""
import json
import math
from pathlib import Path
import sys
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "TheChiGap"))
from run import E8, W, SEEDS23, pair


def main():
    lines = ["=== K2: IsTheRateLawForced ==="]

    # (a) BOT-126 applied to the whole: d theta / dt = c * alpha * omega
    # Since sin(theta) = omega - alpha = 2*omega - 1 and cos(theta) = 2*sqrt(alpha*omega):
    #   d theta / d omega = 2 / cos(theta) = 1 / sqrt(alpha * omega)
    # Therefore d theta / dt = c * alpha * omega  <==>  d omega / dt = c * (alpha * omega)^{3/2} != c * alpha * omega!
    # Compare ODE solutions starting from omega(0) = 1/2, c = 1 over t in [0, 5]:
    dt = 0.001
    ts = np.arange(0.0, 5.0 + dt, dt)
    om_k1 = 1.0 / (1.0 + np.exp(-ts))
    om_bot = np.empty_like(ts)
    om_bot[0] = 0.5
    for i in range(len(ts) - 1):
        w = om_bot[i]
        a = 1.0 - w
        k1 = (a * w) ** 1.5
        w_mid = w + 0.5 * dt * k1
        a_mid = 1.0 - w_mid
        om_bot[i + 1] = w + dt * ((a_mid * w_mid) ** 1.5)
    max_diff_a = float(np.max(np.abs(om_k1 - om_bot)))
    diff_at_2 = float(abs(om_k1[2000] - om_bot[2000]))
    lines.append(f"(a) BOT-126 d theta/dt = c*alpha*omega => d omega/dt = c*(alpha*omega)^(3/2) != c*alpha*omega!")
    lines.append(f"    At t=2 (c=1): omega_K1={om_k1[2000]:.5f} vs omega_BOT126={om_bot[2000]:.5f} (diff={diff_at_2:.5f}, max={max_diff_a:.5f}).")
    lines.append("    Only d phi / dt = c/2 (constant height rate) gives d omega / dt = c * alpha * omega!")

    # (b) Mass-action marking rule:
    lines.append("\n(b) Mass-action marking rule: bit meets empty tick -> rate = c * alpha * omega.")
    lines.append("    Yields exact logistic ODE d omega/dt = c alpha omega, WITH c free (no fixed tick rate) and t=0 free.")

    # (c) E9 stack day shift on all 240 E8 roots (CRY-080):
    Tvec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
    f_vals = []
    for seed_l, L in SEEDS23:
        cur = np.array(seed_l, dtype=np.int64)
        for _ in range(L):
            f_vals.append(pair(cur, Tvec))
            cur = W @ cur
    f_arr = np.array(f_vals, dtype=int)
    n_climb = int(np.sum(f_arr > 0))
    n_fall = int(np.sum(f_arr < 0))
    n_stay = int(np.sum(f_arr == 0))
    net_sum = int(np.sum(f_arr))
    lines.append(f"\n(c) E9 stack day shift on 240 roots: climb={n_climb}, fall={n_fall}, stay={n_stay}, net_drift={net_sum}.")
    assert (n_climb, n_fall, n_stay, net_sum) == (106, 106, 28, 0)

    print("\n".join(lines))
    out = {
        "a_bot126": {"forced": False, "ode": "c*(alpha*omega)^(3/2)", "diff_at_t2": diff_at_2, "max_diff": max_diff_a},
        "b_marking": {"forced_form": True, "c_fixed": False, "t0_fixed": False},
        "c_e9_stack": {"climb": n_climb, "fall": n_fall, "stay": n_stay, "net_drift": net_sum},
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
