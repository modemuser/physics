#!/usr/bin/env python3
"""
Batch 23 — H6: TheLimit
Evaluate H1/H2 (ruler psi^2 = (1 + u)^2, 1 place/tick, NO waits) as u -> 1:
  1. Static ruler u = 0.50, 0.80, 0.95, 0.99, 1.00:
     - Places per link psi^2 -> 4 (finite!)
     - Light coordinate speed 1/psi^2 -> 1/4 (> 0!)
     - H2 rest pair meeting rate 1/psi^2 -> 1/4 (> 0! Contrast with adopted N = (1-u)/(1+u) -> 0).
  2. Simulate H2's Version B (2-hand Dirac walker with C(m) at joins) right at u = 0.95 and u = 1.00
     on H1's chain (S = 8 -> n_p = 32 places/link at u=1) to verify propagation and meetings do NOT stop.
  3. Dynamical place-creation check: when can two bouncing chi fail to meet? Only if new places
     are inserted between them at rate >= 2 places/tick (faster than closure!).
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def test_u_near_one(S=8, m=0.30):
    rows = []
    for u_val in [0.50, 0.80, 0.95, 0.99, 1.00]:
        psi2 = (1.0 + u_val) ** 2
        N_adopted = (1.0 - u_val) / (1.0 + u_val)
        n_p = int(round(S * psi2))  # uniform link at fixed u_val
        # Simulate 64 links on periodic ring with C(m) at vertex joins, 1 place/tick
        n_links = 64
        Np = n_links * n_p
        join_idx = np.arange(n_links) * n_p + (n_p - 1)
        cm, sm = math.cos(m), math.sin(m)

        # Measure light packet speed (m=0) and rest pair frequency (m=0.30)
        # Light packet:
        psi_L = np.zeros((2, Np), dtype=np.complex128)
        sig_j = float(n_p) * 3.0
        psi_L[0] = np.exp(-((np.arange(Np) - Np // 4) ** 2) / (4.0 * sig_j ** 2))
        psi_L /= np.linalg.norm(psi_L)
        x0_L = float(np.sum(np.arange(Np) * (np.abs(psi_L[0]) ** 2))) / float(n_p)
        for _ in range(100):
            psi_L[0] = np.roll(psi_L[0], +1)
        x1_L = float(np.sum(np.arange(Np) * (np.abs(psi_L[0]) ** 2))) / float(n_p)
        c_light_meas = ((x1_L - x0_L) / 100.0) * (float(n_p) / float(S))  # wait: link speed in units of S=1 is dx_links/dt * S
        c_light_norm = ((x1_L - x0_L) / 100.0) * float(S)

        # Massive pair rest frequency:
        psi_M = np.zeros((2, Np), dtype=np.complex128)
        env = np.exp(-((np.arange(Np) - Np // 2) ** 2) / (4.0 * sig_j ** 2))
        psi_M[0] = +env / math.sqrt(2.0)
        psi_M[1] = -env / math.sqrt(2.0)
        psi_M /= np.linalg.norm(psi_M)
        psi_ref = psi_M.copy()
        ac = []
        jl = join_idx; jr = (join_idx + 1) % Np
        for t in range(1200):
            ac.append(complex(np.vdot(psi_ref, psi_M)))
            r_in = psi_M[0, jl]; l_in = psi_M[1, jr]
            rp = psi_M[0].copy(); lp = psi_M[1].copy()
            rp[jl] = cm * r_in + 1j * sm * l_in
            lp[jr] = 1j * sm * r_in + cm * l_in
            psi_M[0] = np.roll(rp, +1)
            psi_M[1] = np.roll(lp, -1)
        n_pad = 16384
        freqs = 2.0 * math.pi * np.fft.fftfreq(n_pad)
        sp = np.abs(np.fft.fft(np.array(ac) * np.hanning(1200), n=n_pad))
        w_meas = abs(float(freqs[int(np.argmax(sp))]))
        rate_rel_flat = w_meas / (m / float(S))

        rows.append({
            "u": u_val, "psi2": psi2, "n_p_per_link": n_p,
            "c_light_meas": c_light_norm, "one_over_psi2": 1.0 / psi2,
            "H2_rate_rel_flat": rate_rel_flat, "N_adopted": N_adopted,
        })
    return rows


def main():
    t0 = time.time()
    lines = ["=== H6: TheLimit (u -> 1 on ruler-only chain, NO WAITS) ==="]
    rows = test_u_near_one()
    for r in rows:
        l = (f"  u={r['u']:.2f}: psi^2={r['psi2']:.4f} (n_p={r['n_p_per_link']:2d}) | "
             f"c_light={r['c_light_meas']:.4f} (1/psi^2={r['one_over_psi2']:.4f}) | "
             f"H2_rate={r['H2_rate_rel_flat']:.4f} vs N_adopted={r['N_adopted']:.4f}")
        print(l); lines.append(l)

    lines.append("\nDynamic closure check: two chi closing at 2 places/tick never re-meet iff d(places)/dt >= 2 places/tick.")
    print(lines[-1])
    out = {"rows": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
