#!/usr/bin/env python3
"""
Batch 22 — K5: TheEndAndTheSphere
Compare the cosmic end (alpha -> 0 everywhere) and a black sphere's horizon (alpha -> 0 on a sphere):
  1) Same Hinge pole: alpha = 0, omega = 1, u = 1, phi -> +inf, theta -> pi/2, T_c -> -0, N -> 0.
  2) Continuous K1 vs whole-count capacity B:
     - Continuous K1: own time left from t=0 to end is finite (1/c), global tick count left is infinite (t -> +inf).
     - Discrete whole-count K1 (B ticks per place, k empty ticks left, alpha = k/B):
       step Delta k = -c * k * (B - k) / B (or stochastic/integer floor): reaches k = 0 in FINITE global ticks
       t_end ~ (1/c) * ln(B), and finite own time tau_end!
     - Duality with black sphere: for an infalling body outside a black sphere (Schwarzschild),
       proper time tau to reach r = 2M is FINITE while far coordinate time t is INFINITE!
       In K1, own time tau to reach alpha = 0 is FINITE (1/c) while global tick count t is INFINITE:
       the black sphere's 'finite own time, infinite far time' turned inside out!
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def main():
    c = 0.01
    lines = ["=== K5: TheEndAndTheSphere ==="]
    lines.append("Hinge pole comparison: cosmic end and black-sphere surface both sit at alpha=0, omega=1, phi=+inf, N=0, T_c=-0.")

    # Whole-count discrete logistic trajectories for B in [16, 64, 256, 1024, 4096]
    # Start at midpoint k_0 = B // 2, step deterministically with round/prob or exact integer mark rate:
    # Continuous approx time from k = B/2 to k = 1: (1/c) ln((B-1)/1) ~ (1/c) ln B
    rows = []
    for B in [16, 64, 256, 1024, 4096]:
        # Deterministic whole-count accumulator: accumulate fractional bit additions delta = c * alpha * omega * B
        k = B // 2
        acc = 0.0
        t_ticks = 0
        tau_own = 0.0
        while k > 0 and t_ticks < 200000:
            al = k / float(B)
            om = 1.0 - al
            N = al / om
            tau_own += N
            acc += c * al * om * B
            if acc >= 1.0:
                drop = int(acc)
                k = max(0, k - drop)
                acc -= drop
            t_ticks += 1
        # Wait: when k = 1, acc rate is c*(1/B)*(1-1/B)*B ~ c, so last empty tick takes ~1/c ticks!
        pred_t = (1.0 / c) * math.log(B - 1) + (1.0 / c)
        rows.append({
            "B": B, "t_ticks_to_zero": t_ticks, "pred_ln_B_over_c": pred_t,
            "tau_own_left": tau_own, "continuum_tau_left": 1.0 / c,
        })
        lines.append(f"B={B:4d} | finite ticks to k=0: {t_ticks:5d} (asymp ~ ln(B)/c + 1/c = {pred_t:7.1f}) | "
                     f"own time tau={tau_own:6.2f} (cont 1/c={1/c:.2f})")

    out = {"c": c, "rows": rows}
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
