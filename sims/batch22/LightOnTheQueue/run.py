#!/usr/bin/env python3
"""
Batch 22 — Q5: LightOnTheQueue
Launch a massless (m = 0) right-moving wavepacket with carrier wavevector k0 on Q1's decomposed
queue chain (S_ruler ~ S * psi^2, W_wait ~ scale / N) propagating outward from x_1 = 60 to x_2 = 180.
Measure DIRECTLY from the evolving walk (no formula injected):
  1) Local coordinate speed dx/dt against N(x)/psi^2(x),
  2) Local proper frequency w_loc (radians per local exit event) at probes x_1 and x_2 via
     time-series FFT of exit-slot amplitude, checking w_1 / w_2 = N_2 / N_1 = exp(2(phi_1 - phi_2))!
  3) Coordinate travel delay against integral (psi^2/N - 1) dx.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def field_u(x, M):
    return M / (2.0 * np.abs(x))


def field_N(x, M):
    u = field_u(x, M)
    return (1.0 - u) / (1.0 + u)


def field_psi2(x, M):
    u = field_u(x, M)
    return (1.0 + u) ** 2


def field_phi(x, M):
    return np.arctanh(field_u(x, M))


def build_chain(x_min, x_max, M, S=8, scale=8):
    xs_list = []
    x_edges = np.arange(x_min, x_max, 1.0)
    cum = 0.0
    prev_int = 0
    for x in x_edges:
        xc = x + 0.5
        cum += float(S * field_psi2(xc, M))
        cur_int = int(round(cum))
        cnt = max(1, cur_int - prev_int)
        prev_int = cur_int
        for s in range(cnt):
            xs_list.append(x + (s + 0.5) / cnt)
    x_arr = np.array(xs_list, dtype=float)
    N_arr = field_N(x_arr, M)
    psi2_arr = field_psi2(x_arr, M)
    phi_arr = field_phi(x_arr, M)
    target_D = scale / N_arr
    cum_d = np.cumsum(target_D)
    rnd = np.round(cum_d).astype(int)
    D = np.empty(len(x_arr), dtype=int)
    D[0] = max(1, int(rnd[0]))
    D[1:] = np.maximum(1, np.diff(rnd))
    return x_arr, N_arr, psi2_arr, phi_arr, D


def main():
    t0 = time.time()
    M = 25.0
    S = 8
    scale = 16
    x_min, x_max = 35.0, 260.0
    x_arr, N_arr, psi2_arr, phi_arr, D = build_chain(x_min, x_max, M, S=S, scale=scale)
    Np = len(x_arr)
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

    x_launch = 55.0
    sig_x = 8.0
    Omega_0 = 0.0175
    psi_R = np.zeros(n_half, dtype=np.complex128)
    cum_phase = np.cumsum(Omega_0 * D)
    for j in range(Np):
        env = math.exp(-((x_arr[j] - x_launch) ** 2) / (4.0 * sig_x ** 2))
        if env < 1e-12:
            continue
        d = D[j]
        s0 = offsets[j]
        for s in range(d):
            ph = -cum_phase[j] + Omega_0 * (s - (d - 1))
            psi_R[s0 + s] = env * np.exp(1j * ph) / math.sqrt(d)
    psi_R /= np.linalg.norm(psi_R)

    j1 = int(np.argmin(np.abs(x_arr - 75.0)))
    j2 = int(np.argmin(np.abs(x_arr - 185.0)))
    rec1_amp, rec2_amp = [], []

    site_id = np.repeat(np.arange(Np), D)
    n_ticks = 30000
    ts_pos, xs_pos, N_pos, psi2_pos = [], [], [], []

    for t in range(n_ticks + 1):
        rec1_amp.append(psi_R[exit_idx[j1]])
        rec2_amp.append(psi_R[exit_idx[j2]])

        if t % 400 == 0:
            w = np.abs(psi_R) ** 2
            P = np.bincount(site_id, weights=w, minlength=Np)
            xm = float(np.sum(x_arr * P))
            ts_pos.append(t)
            xs_pos.append(xm)
            N_pos.append(float(np.sum(N_arr * P)))
            psi2_pos.append(float(np.sum(psi2_arr * P)))

        if t < n_ticks:
            nxt = np.empty_like(psi_R)
            if len(int_src) > 0:
                nxt[int_dst] = psi_R[int_src]
            nxt[hop_R_dst] = psi_R[exit_idx]
            psi_R = nxt

    norm_err = float(abs(np.linalg.norm(psi_R) - 1.0))

    ts_pos = np.array(ts_pos, dtype=float)
    xs_pos = np.array(xs_pos, dtype=float)
    vx = np.gradient(xs_pos, ts_pos)
    v_pred = np.array(N_pos) / (float(S * scale) * np.array(psi2_pos))
    sl = slice(4, -8)
    speed_ratios = vx[sl] / v_pred[sl]
    mean_speed_ratio = float(np.mean(speed_ratios))
    max_speed_err = float(np.max(np.abs(speed_ratios - 1.0)))

    rec1_amp = np.array(rec1_amp)
    rec2_amp = np.array(rec2_amp)
    env1 = np.abs(rec1_amp)
    env2 = np.abs(rec2_amp)
    t_arr1 = float(np.sum(np.arange(len(env1)) * (env1 ** 2)) / np.sum(env1 ** 2))
    t_arr2 = float(np.sum(np.arange(len(env2)) * (env2 ** 2)) / np.sum(env2 ** 2))

    def peak_freq(amp):
        ph_diff = np.angle(amp[1:] * np.conj(amp[:-1]))
        w = 0.5 * (np.abs(amp[1:]) ** 2 + np.abs(amp[:-1]) ** 2)
        return float(-np.sum(w * ph_diff) / np.sum(w))

    Omega_meas_1 = peak_freq(rec1_amp)
    Omega_meas_2 = peak_freq(rec2_amp)
    # Local proper frequency per local place-event (mean Sturmian ticks per place in probe window):
    D_loc1 = float(np.mean(D[j1-4:j1+5]))
    D_loc2 = float(np.mean(D[j2-4:j2+5]))
    w_loc_1 = Omega_meas_1 * D_loc1
    w_loc_2 = Omega_meas_2 * D_loc2

    N1, N2 = float(N_arr[j1]), float(N_arr[j2])
    phi1, phi2 = float(phi_arr[j1]), float(phi_arr[j2])
    z_plus_1_walk = w_loc_1 / w_loc_2
    z_plus_1_lean = math.exp(2.0 * (phi1 - phi2))
    z_err = abs(z_plus_1_walk / z_plus_1_lean - 1.0)

    # 3. Travel time & delay between x1=75 and x2=185 directly from probe arrival times
    dt_walk = t_arr2 - t_arr1
    xs_int = np.linspace(float(x_arr[j1]), float(x_arr[j2]), 2000)
    dt_pred = float(S * scale * np.trapezoid(field_psi2(xs_int, M) / field_N(xs_int, M), xs_int))
    dt_flat = float(S * scale * (x_arr[j2] - x_arr[j1]))
    delay_walk = dt_walk - dt_flat
    delay_pred = dt_pred - dt_flat
    delay_err = abs(delay_walk / delay_pred - 1.0)

    lines = [
        "=== Q5: LightOnTheQueue ===",
        f"norm_err = {norm_err:.2e}",
        f"Coordinate speed dx/dt vs N/(S*scale*psi^2): mean_ratio = {mean_speed_ratio:.6f}, max_rel_err = {max_speed_err:.2e}",
        f"Global freq conserved: Omega_1 = {Omega_meas_1:.6f}, Omega_2 = {Omega_meas_2:.6f} (injected {Omega_0:.6f})",
        f"Probe 1 (x={x_arr[j1]:.2f}, phi1={phi1:.5f}, N1={N1:.5f}, D1={D[j1]}): w_loc_1 = {w_loc_1:.6f} rad/local_tick",
        f"Probe 2 (x={x_arr[j2]:.2f}, phi2={phi2:.5f}, N2={N2:.5f}, D2={D[j2]}): w_loc_2 = {w_loc_2:.6f} rad/local_tick",
        f"Redshift 1+z = w_loc_1 / w_loc_2 = {z_plus_1_walk:.6f} vs exp(2*(phi1-phi2)) = {z_plus_1_lean:.6f} (rel_err={z_err:.3e})",
        f"Travel time t_arr2 - t_arr1 = {dt_walk:.2f} ticks vs integral = {dt_pred:.2f} ticks",
        f"Gravitational delay = {delay_walk:.2f} ticks vs pred = {delay_pred:.2f} ticks (rel_err={delay_err:.3e})",
    ]
    print("\n".join(lines))
    out = {
        "norm_err": norm_err,
        "mean_speed_ratio": mean_speed_ratio, "max_speed_err": max_speed_err,
        "Omega_meas_1": Omega_meas_1, "Omega_meas_2": Omega_meas_2,
        "w_loc_1": w_loc_1, "w_loc_2": w_loc_2,
        "one_plus_z_walk": z_plus_1_walk, "one_plus_z_lean": z_plus_1_lean, "redshift_rel_err": z_err,
        "dt_walk": dt_walk, "dt_pred": dt_pred,
        "delay_walk": delay_walk, "delay_pred": delay_pred, "delay_rel_err": delay_err,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
