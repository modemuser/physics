#!/usr/bin/env python3
"""
Batch 22 — Q6: TheLimitOnTheQueue
Approach the horizon limit alpha -> 0 (D[j] -> infinity) with whole-count capacity B = 32:
  - For k(j) >= 1 empty ticks out of B, D[j] = round(B * omega / alpha) = round(B * (B-k)/k) (or B/k).
  - At the horizon wall j <= j_H where k = 0 (alpha = 0, zero free ticks left), the queue NEVER empties!
    How do we represent 'a place whose queue never empties' unitarily?
    An infinite/absorbing semi-infinite delay line (or very deep FIFO sink D[j_H] = 10000 slots) so light
    entering j_H keeps advancing down wait slots forever without ever exiting!
Test BOTH:
  1) Massless light (m = 0) moving inward toward j_H: stalls/freezes asymptotically at alpha -> 0
     ('light stalls', Batch 18), and never exits j_H!
  2) Massive particle (m = 0.30) falling from rest (N0 = 0.80, E = m*N0 = 0.24) toward j_H:
     hits the walk's Bragg band-edge w_loc = E / N_loc = pi - m at N_turn = m*N0 / (pi - m) = 0.08446,
     well BEFORE reaching alpha = 0 (N = 0)! Measure actual turn-back N_min_walk vs N_turn and bounce!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def run_limit_test(m, B=32, n_ticks=8000):
    # Gentle linear ramp so adiabatic Bragg turn-back occurs cleanly without Zener tunneling:
    # Np = 320, j_H = 40, N(j) = 0.003 * (j - 40), N0 at j0=240 is 0.60
    Np = 320
    j_H = 40
    N_arr = np.clip((np.arange(Np) - j_H) * 0.003, 0.0, 0.90)
    scale = 4
    D = np.empty(Np, dtype=int)
    for j in range(Np):
        if N_arr[j] <= 0.0:
            D[j] = 20000
        else:
            D[j] = max(1, int(round(scale / N_arr[j])))
    D[:j_H] = 1

    offsets = np.zeros(Np + 1, dtype=int)
    offsets[1:] = np.cumsum(D)
    n_half = int(offsets[-1])
    exit_idx = offsets[1:] - 1
    entry_idx = offsets[:-1]
    is_exit = np.zeros(n_half, dtype=bool)
    is_exit[exit_idx] = True
    int_src = np.where(~is_exit)[0]
    int_dst = int_src + 1
    hop_R_dst = np.roll(entry_idx, -1)
    hop_L_dst = np.roll(entry_idx, +1)

    cm, sm = math.cos(m), math.sin(m)

    j0 = 240
    sig_j = 12.0
    state = np.zeros((2, n_half), dtype=np.complex128)
    if m == 0.0:
        for j in range(j_H + 1, Np):
            env = math.exp(-((j - j0) ** 2) / (4.0 * sig_j ** 2))
            if env < 1e-10:
                continue
            d = D[j]; s0 = offsets[j]
            state[1, s0:s0 + d] = env / math.sqrt(d)
    else:
        w0 = m
        E0 = w0 / float(D[j0])
        v0 = np.array([1.0, 1.0]) / math.sqrt(2.0)
        for j in range(j_H + 1, Np):
            env = math.exp(-((j - j0) ** 2) / (4.0 * sig_j ** 2))
            if env < 1e-10:
                continue
            d = D[j]; s0 = offsets[j]
            ph = np.exp(-1j * E0 * np.arange(d))
            state[0, s0:s0 + d] = env * v0[0] * ph / math.sqrt(d)
            state[1, s0:s0 + d] = env * v0[1] * ph / math.sqrt(d)
    state /= np.linalg.norm(state)

    site_id = np.repeat(np.arange(Np), D)
    js = np.arange(Np, dtype=float)
    ts, j_mean, N_mean, p_horizon, p_reflected, norms = [], [], [], [], [], []

    for t in range(n_ticks + 1):
        if t % 250 == 0:
            w = np.abs(state[0]) ** 2 + np.abs(state[1]) ** 2
            P = np.bincount(site_id, weights=w, minlength=Np)
            norms.append(float(np.sum(P)))
            ts.append(t)
            j_mean.append(float(np.sum(js * P)))
            N_mean.append(float(np.sum(N_arr * P)))
            p_horizon.append(float(P[j_H]))
            p_reflected.append(float(np.sum(np.abs(state[0]) ** 2)))
        if t < n_ticks:
            nxt = np.empty_like(state)
            if len(int_src) > 0:
                nxt[0, int_dst] = state[0, int_src]
                nxt[1, int_dst] = state[1, int_src]
            r_ex = state[0, exit_idx]
            l_ex = state[1, exit_idx]
            nxt[0, hop_R_dst] = cm * r_ex + 1j * sm * l_ex
            nxt[1, hop_L_dst] = 1j * sm * r_ex + cm * l_ex
            state = nxt

    j_arr = np.array(j_mean)
    N_m = np.array(N_mean)
    idx_min = int(np.argmin(j_arr))
    return {
        "m": m,
        "n_ticks": n_ticks,
        "norm_drift": float(np.max(np.abs(np.array(norms) - 1.0))),
        "j0": j0,
        "N0": float(N_arr[j0]),
        "j_min_reached": float(j_arr[idx_min]),
        "N_min_reached": float(N_m[idx_min]),
        "t_at_min": int(ts[idx_min]),
        "j_final": float(j_arr[-1]),
        "p_in_horizon_queue_final": float(p_horizon[-1]),
        "p_R_final": float(p_reflected[-1]),
        "turned_back": bool(j_arr[-1] > j_arr[idx_min] + 3.0),
    }


def main():
    t0 = time.time()
    lines = ["=== Q6: TheLimitOnTheQueue (alpha -> 0 stalling vs Bragg turn-back) ==="]

    r_light = run_limit_test(m=0.0, n_ticks=12000)
    lines.append(f"Light (m=0): norm_drift={r_light['norm_drift']:.1e}, j_min={r_light['j_min_reached']:.2f}, "
                 f"j_final={r_light['j_final']:.2f}, p_in_horizon_queue(j=40)={r_light['p_in_horizon_queue_final']:.4f}, "
                 f"p_reflected(R)={r_light['p_R_final']:.2e}, turned_back={r_light['turned_back']}")

    m_mass = 0.70
    r_mass = run_limit_test(m=m_mass, n_ticks=22000)
    N_turn_pred = 0.60 * m_mass / (math.pi - m_mass)
    j_turn_pred = 40.0 + N_turn_pred / 0.003
    lines.append(f"Massive (m={m_mass}): norm_drift={r_mass['norm_drift']:.1e}, "
                 f"j_min={r_mass['j_min_reached']:.2f} (pred j_turn={j_turn_pred:.2f}), "
                 f"N_min={r_mass['N_min_reached']:.4f} (pred N_turn={N_turn_pred:.4f}), "
                 f"j_final={r_mass['j_final']:.2f} at t=22000, p_in_horizon_queue={r_mass['p_in_horizon_queue_final']:.4e}, "
                 f"turned_back={r_mass['turned_back']}")

    out = {"light": r_light, "massive": r_mass, "N_turn_pred": N_turn_pred, "j_turn_pred": j_turn_pred, "elapsed_s": time.time() - t0}
    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
