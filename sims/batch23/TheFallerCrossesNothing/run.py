#!/usr/bin/env python3
"""
Batch 23 — E5: TheFallerCrossesNothing ([two-rule comparison])
Queue chain with FINITE whole-number tick budget B = 100 at each place:
  Q[j] = round(B * omega(x_j)), alpha[j] = (B - Q[j]) / B, N[j] = (B - Q[j]) / Q[j].
At a finite last active place j_last (where Q[j] >= B, alpha[j] = 0), ticks stop:
no inside exists beyond j_last (hard reflecting/halting boundary at j_last).
1. Packet test: release a massive packet (m = 0.15) falling inward toward j_last:
   track <x(t)>, reflection/stalling at j_last, and zero leakage beyond j_last.
2. Falling detector test in |0_flat> and |0_queue> right up to j_last:
   measure excitation ratio W_up / W_dn along the fall BEFORE j_last vs AT/AFTER bouncing at j_last!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_flat_projectors(L, m=0.004):
    ks = 2.0 * math.pi * np.fft.fftfreq(L)
    cm, sm = math.cos(m), math.sin(m)
    u_neg = np.zeros((L, 2), dtype=np.complex128)
    u_pos = np.zeros((L, 2), dtype=np.complex128)
    w_k = np.arccos(np.clip(cm * np.cos(ks), -1.0, 1.0))
    for idx, k in enumerate(ks):
        Uk = np.array([[np.exp(-1j * k) * cm, np.exp(-1j * k) * 1j * sm],
                       [np.exp(+1j * k) * 1j * sm, np.exp(+1j * k) * cm]], dtype=np.complex128)
        ev, vec = np.linalg.eig(Uk)
        ang = -np.angle(ev)
        i_pos = int(np.argmax(ang))
        i_neg = 1 - i_pos
        u_pos[idx] = vec[:, i_pos] / np.linalg.norm(vec[:, i_pos])
        u_neg[idx] = vec[:, i_neg] / np.linalg.norm(vec[:, i_neg])
    return ks, w_k, u_neg, u_pos


def simulate_finite_B_packet(L=400, B=100, M=16.0, scale=4, m_pkt=0.15, x_start=32.0):
    """
    Whole-count profile on x > 0: u(x) = M / (2 x), omega(x) = (1 + u)/2,
    Q[j] = min(B, round(B * omega(x_j))), alpha[j] = (B - Q[j])/B.
    Last active place j_last is the smallest j with alpha[j] > 0 (Q[j] <= B - 1).
    Sites j < j_last have alpha = 0 (tick stops: reflecting wall at j_last!).
    """
    xs = np.arange(1, L + 1, dtype=float) * 0.5  # x = 0.5, 1.0, ..., 200.0
    u = M / (2.0 * xs)
    omega = 0.5 * (1.0 + u)
    Q = np.clip(np.round(B * omega).astype(int), 1, B)
    alpha_int = B - Q
    active_sites = np.where(alpha_int > 0)[0]
    j_last = int(active_sites[0])
    x_last = float(xs[j_last])
    x_horizon_cont = M / 2.0  # where u = 1

    # Build open-boundary queue chain ONLY on j >= j_last (reflecting at j_last and L-1)
    xs_act = xs[j_last:]
    N_act = alpha_int[j_last:].astype(float) / Q[j_last:].astype(float)
    D = np.maximum(1, np.round(scale / N_act).astype(int))
    n_act = len(xs_act)
    offsets = np.zeros(n_act + 1, dtype=int)
    offsets[1:] = np.cumsum(D)
    n_slots = int(offsets[-1])
    exit_idx = offsets[1:] - 1
    entry_idx = offsets[:-1]
    is_exit = np.zeros(n_slots, dtype=bool)
    is_exit[exit_idx] = True
    int_src = np.where(~is_exit)[0]
    int_dst = int_src + 1
    cm, sm = math.cos(m_pkt), math.sin(m_pkt)

    def step_wall(state):
        nxt = np.empty_like(state)
        if len(int_src) > 0:
            nxt[0, int_dst] = state[0, int_src]
            nxt[1, int_dst] = state[1, int_src]
        r_ex = state[0, exit_idx]
        l_ex = state[1, exit_idx]
        r_out = cm * r_ex + 1j * sm * l_ex
        l_out = 1j * sm * r_ex + cm * l_ex
        # R moves right (+1); at right end bounces to L
        nxt[0, entry_idx[1:]] = r_out[:-1]
        nxt[1, entry_idx[:-1]] = l_out[1:]
        # Wall at j_last (index 0): incoming L bounces back as R into index 0!
        nxt[0, entry_idx[0]] = l_out[0]
        # Far right boundary: incoming R bounces back as L
        nxt[1, entry_idx[-1]] = r_out[-1]
        return nxt

    j0 = int(np.argmin(np.abs(xs_act - x_start)))
    sig_j = 8.0
    env = np.exp(-((np.arange(n_act) - j0) ** 2) / (4.0 * sig_j ** 2))
    psi = np.zeros((2, n_slots), dtype=np.complex128)
    for j in range(n_act):
        if env[j] > 1e-8:
            d = int(D[j]); s0 = int(offsets[j])
            ph = np.exp(-1j * m_pkt * np.arange(d) / float(d)) / math.sqrt(d)
            psi[0, s0:s0 + d] = env[j] * ph / math.sqrt(2.0)
            psi[1, s0:s0 + d] = env[j] * ph / math.sqrt(2.0)
    psi /= np.linalg.norm(psi)

    ts, x_means, p_near_wall = [], [], []
    for t in range(1801):
        if t % 150 == 0:
            p_slot = np.abs(psi[0]) ** 2 + np.abs(psi[1]) ** 2
            p_site = np.array([float(np.sum(p_slot[offsets[j]:offsets[j + 1]])) for j in range(n_act)])
            ts.append(t)
            x_means.append(float(np.sum(xs_act * p_site)))
            p_near_wall.append(float(np.sum(p_site[:10])))
        if t < 1800:
            psi = step_wall(psi)

    return {
        "B": B, "M": M, "x_horizon_cont": x_horizon_cont, "x_last_active": x_last,
        "N_at_last": float(N_act[0]), "D_at_last": int(D[0]),
        "ts": ts, "x_means": x_means, "p_near_wall": p_near_wall,
    }


def falling_detector_up_to_wall(L=280, B=100, kappa=0.02, m=0.004):
    """
    Compare a falling detector on H_queue (with finite-B cutoff alpha >= 1/B -> N_min = 1/(B-1))
    probing |0_flat> during two segments:
      (A) Strictly before hitting the wall j_last (s in [60, 12], smooth fall, NO wall hit),
      (B) Reflecting off j_last (bouncing worldline reversing at x_last).
    """
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_min = 1.0 / float(B - 1)
    # Softly bounded at x_last where kappa * |x| hits N_min
    N_arr = np.clip(kappa * np.abs(x_coords), N_min, 1.0)
    x_last = N_min / kappa

    dim_p = 2 * L
    H_walk = np.zeros((dim_p, dim_p), dtype=np.complex128)
    j_idx = np.arange(L, dtype=float)
    V_f_neg = np.zeros((dim_p, L), dtype=np.complex128)
    V_f_pos = np.zeros((dim_p, L), dtype=np.complex128)
    low_mask = np.abs(ks) <= 0.60
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L)
        vp = np.zeros(dim_p, dtype=np.complex128); vn = np.zeros(dim_p, dtype=np.complex128)
        vp[0::2] = u_pos[ik, 0] * plane; vp[1::2] = u_pos[ik, 1] * plane
        vn[0::2] = u_neg[ik, 0] * plane; vn[1::2] = u_neg[ik, 1] * plane
        H_walk += w_k[ik] * np.outer(vp, vp.conj()) - w_k[ik] * np.outer(vn, vn.conj())
        V_f_neg[:, ik] = vn
        V_f_pos[:, ik] = vp

    Nd = np.repeat(N_arr, 2)
    Hq = 0.5 * (Nd[:, None] * H_walk + H_walk * Nd[None, :])
    Hq = 0.5 * (Hq + Hq.conj().T)
    evals_q, evecs_q = np.linalg.eigh(Hq)

    Es = np.linspace(0.10, 0.25, 4)
    # Case A: Free-fall from s_init = 80 over tau in [-70, +70] -> s_min = sqrt(80^2 - 70^2) = 38.7 >> x_last=0.5 (smooth, no wall)
    # Wait: test close to x_last! At kappa = 0.02, N_min = 0.01 -> x_last = 0.5.
    # Start at s_init = 80 and integrate up to tau = 79.2 -> s(79.2) = sqrt(80^2 - 79.2^2) = 11.3,
    # centered at tau_c = 35, sig_tau = 20 (all outside wall!).
    # Case B: Bounce / kink at x_last (reversing velocity at tau=0: s(tau) = x_last + |tau|): sharp reflection!
    def probe_trajectory(taus_arr, s_arr, etas_arr, sig_tau):
        dtau = float(taus_arr[1] - taus_arr[0])
        win = np.exp(-((taus_arr - np.mean(taus_arr)) ** 2) / (2.0 * sig_tau ** 2))
        win /= np.sqrt(np.sum(win ** 2) * dtau)
        chi = np.zeros((len(Es), dim_p), dtype=np.complex128)
        for it, tau_v in enumerate(taus_arr):
            xp = L / 2.0 + s_arr[it]
            j0 = int(math.floor(xp)); frac = xp - j0
            ev = np.zeros(dim_p, dtype=np.complex128)
            c0, c1 = math.exp(+0.5 * etas_arr[it]), math.exp(-0.5 * etas_arr[it])
            ev[2 * j0] += (1.0 - frac) * c0; ev[2 * j0 + 1] += (1.0 - frac) * c1
            ev[2 * (j0 + 1)] += frac * c0; ev[2 * (j0 + 1) + 1] += frac * c1
            tg = etas_arr[it] / kappa
            et = evecs_q @ (np.exp(1j * evals_q * tg) * (evecs_q.conj().T @ ev))
            for iE, E in enumerate(Es):
                chi[iE] += (win[it] * dtau * np.exp(-1j * E * tau_v)) * et
        wu = [float(np.sum(np.abs((V_f_neg.conj().T @ chi[iE])[low_mask]) ** 2)) for iE in range(len(Es))]
        wd = [float(np.sum(np.abs((V_f_pos.conj().T @ chi[iE])[low_mask]) ** 2)) for iE in range(len(Es))]
        return wu, wd, [wu[i] / max(1e-30, wd[i]) for i in range(len(Es))]

    # Smooth fall right up to near-wall (tau in [-78, 78], s_init=80 -> s_min=17.8, sig_tau=26)
    taus_A = np.linspace(-78.0, 78.0, 313)
    etas_A = np.arctanh(taus_A / 80.0)
    s_A = 80.0 / np.cosh(etas_A)
    wuA, wdA, rA = probe_trajectory(taus_A, s_A, etas_A, sig_tau=26.0)

    # Hard wall bounce at x_last = 2.0 (v = +-0.8, reversing at tau = 0)
    taus_B = np.linspace(-78.0, 78.0, 313)
    s_B = 2.0 + 0.8 * np.abs(taus_B)
    etas_B = np.where(taus_B >= 0, +math.atanh(0.8), -math.atanh(0.8))
    wuB, wdB, rB = probe_trajectory(taus_B, s_B, etas_B, sig_tau=26.0)

    return {"x_last": x_last, "Es": [float(e) for e in Es],
            "smooth_before_wall": {"W_up": wuA, "W_dn": wdA, "r": rA},
            "hard_wall_bounce": {"W_up": wuB, "W_dn": wdB, "r": rB}}


def main():
    t0 = time.time()
    lines = ["=== E5: TheFallerCrossesNothing ([two-rule comparison]) ==="]
    pkt = simulate_finite_B_packet()
    lines.append(f"\n--- 1. Finite-B={pkt['B']} Packet Fall Toward Last Active Site (x_last={pkt['x_last_active']:.2f}, x_cont={pkt['x_horizon_cont']:.2f}, N_last={pkt['N_at_last']:.4f}, D_last={pkt['D_at_last']}) ---")
    print(lines[-1])
    for t, xm, pw in zip(pkt["ts"], pkt["x_means"], pkt["p_near_wall"]):
        l = f"  t={t:4d}: <x>={xm:.4f}, P(within 10 sites of wall)={pw:.4f}"
        print(l); lines.append(l)

    det = falling_detector_up_to_wall()
    lines.append("\n--- 2. Falling Detector Before Wall vs Hard Wall Bounce (|0_flat>, sig_tau=26) ---")
    print(lines[-1])
    for iE, E in enumerate(det["Es"]):
        sa = det["smooth_before_wall"]; sb = det["hard_wall_bounce"]
        l = (f"  E={E:.3f}: BeforeWall(W_up={sa['W_up'][iE]:.3e}, r={sa['r'][iE]:.3e}) | "
             f"WallBounce(W_up={sb['W_up'][iE]:.3e}, r={sb['r'][iE]:.3e})")
        print(l); lines.append(l)

    out = {"packet": pkt, "detector": det, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
