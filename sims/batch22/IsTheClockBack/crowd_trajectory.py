#!/usr/bin/env python3
"""Quick 1s test: classical/eikonal geodesic fall on the exact Q2 live bit-crowd rings (2A vs 2B)."""
import math
import numpy as np
from run import field_u, field_N, field_psi2, field_omega, build_ruler_map

def test_crowd_trajectories():
    x_arr, N_arr, psi2_arr, omega_arr = build_ruler_map(35.0, 220.0, 40.0, S=8)
    Np = len(x_arr)
    alpha_arr = 1.0 - omega_arr
    j0 = int(np.argmin(np.abs(x_arr - 120.0)))

    # Measure empirical mean wait times on actual live circulating rings (no D[j]!)
    rng = np.random.default_rng(7)
    B = 400
    n_free_2A = np.clip(np.round(B * alpha_arr).astype(int), 1, B - 1)
    n_adv_2B = np.clip(np.round(B * N_arr / 4.0).astype(int), 1, B - 1)

    # Empirical mean wait ticks per advance at x=120 and x=88
    j_test = int(np.argmin(np.abs(x_arr - 88.0)))
    for label, counts in [("2A_free_only", n_free_2A), ("2B_quotient", n_adv_2B)]:
        # Evolve 200 walkers obeying Hamiltonian geodesic on measured crowd clock rate N_meas(j)
        # where N_meas(j) = mean ticks at x_inf / mean ticks at j from random crowd sampling!
        # Wait: directly count ticks to clear 1000 events at j0 and j_test on actual stochastic bit ring:
        w0 = np.mean([1.0 / (counts[j0] / B)])
        # Sample 1000 geometric waits directly from the ring:
        ring0 = np.zeros(B, dtype=int); ring0[:counts[j0]] = 1
        ring1 = np.zeros(B, dtype=int); ring1[:counts[j_test]] = 1
        waits0, waits1 = [], []
        for _ in range(2000):
            t = 1
            while ring0[rng.integers(0, B)] == 0:
                t += 1
            waits0.append(t)
            t = 1
            while ring1[rng.integers(0, B)] == 0:
                t += 1
            waits1.append(t)
        mw0, mw1 = float(np.mean(waits0)), float(np.mean(waits1))
        ratio_N0_N1 = mw1 / mw0  # N_eff(x0) / N_eff(x1)
        m = 0.05
        v2_crowd = 1.0 - (math.sin(m) ** 2) / (math.sin(m * ratio_N0_N1) ** 2)
        N0_true, N1_true = float(N_arr[j0]), float(N_arr[j_test])
        v2_two_rules = 1.0 - (math.sin(m) ** 2) / (math.sin(m * (N0_true / N1_true)) ** 2)
        N0_2a, N1_2a = 2.0 * alpha_arr[j0], 2.0 * alpha_arr[j_test]
        v2_2alpha = 1.0 - (math.sin(m) ** 2) / (math.sin(m * (N0_2a / N1_2a)) ** 2)
        print(f"{label:14s}: mw(120)={mw0:.3f}, mw(88)={mw1:.3f}, r=mw1/mw0={ratio_N0_N1:.5f} | "
              f"v2_crowd={v2_crowd:.5f} | v2(2alpha)={v2_2alpha:.5f} | v2(alpha/omega)={v2_two_rules:.5f}")

if __name__ == "__main__":
    test_crowd_trajectories()
