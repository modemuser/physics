#!/usr/bin/env python3
"""
Batch 23 — E1: StandingIsAccelerating
Equivalence principle as a statement about two runs:
  Run A (1C): Uniformly accelerated UDW detector on plain uniform walk U_e in |0_flat>
              at s_obs = 10, 20 (kappa = 0.02, a = 1/s_obs, N_loc = kappa * s_obs = 0.20, 0.40)
              across L = 800, 1600, 3200.
  Run B (Static on Queue): Static detector at fixed place x = s_obs on the queue chain U_queue
              with linear wait profile N(x) = clip(kappa * |x|, 0.02, 1.0), D[j] = round(scale / N_j),
              probing the SAME state |0_flat> carried from t=0 onto the queue chain's places.

Reports BOTH full Brillouin zone (all k) and low-momentum Dirac band (|k| <= 0.60),
rate-by-rate W_up(E) and W_dn(E), uncalibrated T_obs, KMS thermal control T_ctrl,
and size/scale convergence.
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


class QueueChain:
    def __init__(self, L, N_arr, m=0.004, scale=4):
        self.L = L
        self.N_arr = N_arr
        self.m = m
        self.scale = scale
        self.D = np.maximum(1, np.round(scale / N_arr).astype(int))
        self.offsets = np.zeros(L + 1, dtype=int)
        self.offsets[1:] = np.cumsum(self.D)
        self.n_slots = int(self.offsets[-1])
        self.exit_idx = self.offsets[1:] - 1
        self.entry_idx = self.offsets[:-1]
        is_exit = np.zeros(self.n_slots, dtype=bool)
        is_exit[self.exit_idx] = True
        self.int_src = np.where(~is_exit)[0]
        self.int_dst = self.int_src + 1
        self.hop_R_dst = np.roll(self.entry_idx, -1)
        self.hop_L_dst = np.roll(self.entry_idx, +1)
        self.cm = math.cos(m)
        self.sm = math.sin(m)

    def step_fwd(self, state):
        nxt = np.empty_like(state)
        if len(self.int_src) > 0:
            nxt[0, self.int_dst] = state[0, self.int_src]
            nxt[1, self.int_dst] = state[1, self.int_src]
        r_ex = state[0, self.exit_idx]
        l_ex = state[1, self.exit_idx]
        nxt[0, self.hop_R_dst] = self.cm * r_ex + 1j * self.sm * l_ex
        nxt[1, self.hop_L_dst] = 1j * self.sm * r_ex + self.cm * l_ex
        return nxt

    def step_adj(self, state):
        prev = np.empty_like(state)
        if len(self.int_src) > 0:
            prev[0, self.int_src] = state[0, self.int_dst]
            prev[1, self.int_src] = state[1, self.int_dst]
        r_hop = state[0, self.hop_R_dst]
        l_hop = state[1, self.hop_L_dst]
        prev[0, self.exit_idx] = self.cm * r_hop - 1j * self.sm * l_hop
        prev[1, self.exit_idx] = -1j * self.sm * r_hop + self.cm * l_hop
        return prev


def fit_temp(Es, wu, wd):
    r = wu / np.maximum(1e-30, wd)
    sl = float(np.dot(Es, -np.log(r)) / np.dot(Es, Es))
    return (1.0 / sl if sl > 1e-8 else float("nan")), r


def run_comparison(L, kappa=0.02, m=0.004, scale=4, s_obs_list=(10.0, 20.0)):
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.02, 1.0)
    qc = QueueChain(L, N_arr, m=m, scale=scale)

    rng = np.random.default_rng(1)
    v_test = rng.standard_normal((2, qc.n_slots)) + 1j * rng.standard_normal((2, qc.n_slots))
    unitarity_err = float(np.linalg.norm(qc.step_adj(qc.step_fwd(v_test)) - v_test) / np.linalg.norm(v_test))

    low_mask = np.abs(ks) <= 0.60
    all_mask = np.ones(L, dtype=bool)
    unique_D = np.unique(qc.D)

    res = {"unitarity_err": unitarity_err, "n_slots": qc.n_slots, "sites": {}}
    for s_obs in s_obs_list:
        j_probe = int(L // 2 + round(s_obs))
        s_actual = float(x_coords[j_probe])
        D_loc = int(qc.D[j_probe])
        N_eff = float(scale / D_loc)
        a_loc = kappa / N_eff
        T_loc_exact = a_loc / (2.0 * math.pi)
        tau_max = min(5.0 / a_loc, (1.0 / a_loc) * math.acosh(max(1.5, 0.45 * L / s_actual)))
        sig_tau = 2.2 / a_loc
        n_loc_max = int(math.ceil(tau_max))
        Es = np.linspace(0.6 * a_loc, 1.5 * a_loc, 6)

        # 1. Run A: 1C accelerated on plain U_e
        taus_1c = np.linspace(-tau_max, tau_max, 2400)
        dtau = float(taus_1c[1] - taus_1c[0])
        win_1c = np.exp(-(taus_1c ** 2) / (2.0 * sig_tau ** 2))
        win_1c /= np.sqrt(np.sum(win_1c ** 2) * dtau)
        t_w = s_actual * np.sinh(a_loc * taus_1c)
        x_w = s_actual * np.cosh(a_loc * taus_1c)
        c0 = np.exp(-0.5 * a_loc * taus_1c)
        c1 = np.exp(+0.5 * a_loc * taus_1c)
        M_neg_1c = (u_neg[:, 0:1] * c0[None, :] + u_neg[:, 1:2] * c1[None, :]) * \
            np.exp(1j * (w_k[:, None] * t_w[None, :] + ks[:, None] * x_w[None, :])) * win_1c[None, :] * dtau
        M_pos_1c = (u_pos[:, 0:1] * c0[None, :] + u_pos[:, 1:2] * c1[None, :]) * \
            np.exp(1j * (-w_k[:, None] * t_w[None, :] + ks[:, None] * x_w[None, :])) * win_1c[None, :] * dtau

        # 2. Run B: Static at j_probe on U_queue (using Floquet-aligned carried state)
        taus_q = np.arange(-n_loc_max, n_loc_max + 1, dtype=float)
        win_q = np.exp(-(taus_q ** 2) / (2.0 * sig_tau ** 2))
        win_q /= np.sqrt(np.sum(win_q ** 2))
        e_p = np.zeros((2, qc.n_slots), dtype=np.complex128)
        e_p[0, qc.exit_idx[j_probe]] = math.sqrt(D_loc)
        e_p[1, qc.exit_idx[j_probe]] = math.sqrt(D_loc)
        chi_E = np.zeros((len(Es), 2, qc.n_slots), dtype=np.complex128)
        for iE in range(len(Es)):
            chi_E[iE] += win_q[n_loc_max] * e_p
        vp, vm = e_p.copy(), e_p.copy()
        for t in range(1, n_loc_max * D_loc + 1):
            vp = qc.step_adj(vp)
            vm = qc.step_fwd(vm)
            if t % D_loc == 0:
                ns = t // D_loc
                wp, wm = win_q[n_loc_max + ns], win_q[n_loc_max - ns]
                for iE, E in enumerate(Es):
                    chi_E[iE] += (wp * np.exp(-1j * E * ns)) * vp + (wm * np.exp(+1j * E * ns)) * vm

        amp_q_neg = np.zeros((len(Es), L), dtype=np.complex128)
        amp_q_pos = np.zeros((len(Es), L), dtype=np.complex128)
        for iE in range(len(Es)):
            for d_val in unique_D:
                sites = np.where(qc.D == d_val)[0]
                s_idx = qc.offsets[sites][:, None] + np.arange(d_val)[None, :]
                c0_s = chi_E[iE, 0, s_idx]
                c1_s = chi_E[iE, 1, s_idx]
                for r in range(d_val):
                    arr0 = np.zeros(L, dtype=np.complex128)
                    arr1 = np.zeros(L, dtype=np.complex128)
                    arr0[sites] = c0_s[:, r]
                    arr1[sites] = c1_s[:, r]
                    f0 = np.conj(np.fft.fft(arr0))
                    f1 = np.conj(np.fft.fft(arr1))
                    ph_n = np.exp(-1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                    ph_p = np.exp(+1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                    amp_q_neg[iE] += ph_n * (f0 * u_neg[:, 0] + f1 * u_neg[:, 1])
                    amp_q_pos[iE] += ph_p * (f0 * u_pos[:, 0] + f1 * u_pos[:, 1])

        # 3. KMS Thermal Control
        beta_loc = 1.0 / T_loc_exact
        n_fd = 1.0 / (np.exp(np.minimum(500.0, beta_loc * w_k)) + 1.0)
        ft_ctrl = [np.sum(win_1c[None, :] * np.exp(1j * (w_k[:, None] - E) * taus_1c[None, :]) * dtau, axis=1)
                   for E in Es]

        site_res = {"s_obs": s_actual, "N_loc": N_eff, "D_loc": D_loc, "a_loc": a_loc,
                    "T_loc_exact": T_loc_exact, "Es": [float(e) for e in Es], "bands": {}}
        for bname, mask in [("all_k", all_mask), ("dirac_k_le_0.6", low_mask)]:
            wu_1c = np.array([float(np.sum(np.abs((M_neg_1c @ np.exp(+1j * E * taus_1c))[mask]) ** 2) / L) for E in Es])
            wd_1c = np.array([float(np.sum(np.abs((M_pos_1c @ np.exp(+1j * E * taus_1c))[mask]) ** 2) / L) for E in Es])
            wu_q = np.array([float(np.sum(np.abs(amp_q_neg[iE, mask]) ** 2) / L) for iE in range(len(Es))])
            wd_q = np.array([float(np.sum(np.abs(amp_q_pos[iE, mask]) ** 2) / L) for iE in range(len(Es))])
            wu_c = np.array([float(np.sum(n_fd[mask] * np.abs(ft_ctrl[iE][mask]) ** 2) / L) for iE in range(len(Es))])
            wd_c = np.array([float(np.sum((1.0 - n_fd[mask]) * np.abs(ft_ctrl[iE][mask]) ** 2) / L) for iE in range(len(Es))])

            T_1c, r_1c = fit_temp(Es, wu_1c, wd_1c)
            T_q, r_q = fit_temp(Es, wu_q, wd_q)
            T_c, r_c = fit_temp(Es, wu_c, wd_c)
            rel_up = np.abs(wu_q - wu_1c) / np.maximum(1e-30, wu_1c)
            rel_dn = np.abs(wd_q - wd_1c) / np.maximum(1e-30, wd_1c)
            site_res["bands"][bname] = {
                "W_up_1c": [float(x) for x in wu_1c], "W_dn_1c": [float(x) for x in wd_1c],
                "W_up_q": [float(x) for x in wu_q], "W_dn_q": [float(x) for x in wd_q],
                "W_up_ctrl": [float(x) for x in wu_c], "W_dn_ctrl": [float(x) for x in wd_c],
                "T_1c": T_1c, "T_q": T_q, "T_ctrl": T_c,
                "T_1c_over_ex": T_1c / T_loc_exact, "T_q_over_ex": T_q / T_loc_exact,
                "T_ctrl_over_ex": T_c / T_loc_exact, "T_q_over_ctrl": T_q / T_c,
                "T_q_over_1c": T_q / T_1c,
                "max_rel_up": float(np.max(rel_up)), "rms_rel_up": float(np.sqrt(np.mean(rel_up ** 2))),
                "max_rel_dn": float(np.max(rel_dn)), "rms_rel_dn": float(np.sqrt(np.mean(rel_dn ** 2))),
            }
        res["sites"][f"s_{s_obs:.0f}"] = site_res
    return res


def main():
    t0 = time.time()
    lines = ["=== E1: StandingIsAccelerating ==="]
    out = {"sizes": {}, "scale_test": {}}

    for L in [800, 1600, 3200]:
        rL = run_comparison(L, kappa=0.02, m=0.004, scale=4, s_obs_list=(10.0, 20.0))
        out["sizes"][f"L_{L}"] = rL
        lines.append(f"\n--- L = {L} (n_slots = {rL['n_slots']}, unitarity_err = {rL['unitarity_err']:.2e}) ---")
        for sk in ("s_10", "s_20"):
            sr = rL["sites"][sk]
            lines.append(f"  {sk} (N={sr['N_loc']:.2f}, D={sr['D_loc']}, T_loc_ex={sr['T_loc_exact']:.5f}):")
            for bname in ("all_k", "dirac_k_le_0.6"):
                b = sr["bands"][bname]
                line = (f"    [{bname:14s}] T_1c/ex={b['T_1c_over_ex']:.4f}, T_q/ex={b['T_q_over_ex']:.4f}, "
                        f"Ctrl/ex={b['T_ctrl_over_ex']:.4f}, T_q/Ctrl={b['T_q_over_ctrl']:.4f}, "
                        f"T_q/T_1c={b['T_q_over_1c']:.4f} | max_rel_up={b['max_rel_up']:.3f}, max_rel_dn={b['max_rel_dn']:.3f}")
                print(line); lines.append(line)
                if L == 3200:
                    for iE, E in enumerate(sr["Es"]):
                        l2 = (f"      E={E:.4f}: 1C=({b['W_up_1c'][iE]:.4e}, {b['W_dn_1c'][iE]:.4e}) "
                              f"Q=({b['W_up_q'][iE]:.4e}, {b['W_dn_q'][iE]:.4e}) "
                              f"Ctrl=({b['W_up_ctrl'][iE]:.4e}, {b['W_dn_ctrl'][iE]:.4e})")
                        print(l2); lines.append(l2)

    lines.append("\n--- Scale test (L = 1600, s_obs = 20, scale = 4, 8) ---")
    for sc in [4, 8]:
        rsc = run_comparison(1600, kappa=0.02, m=0.004, scale=sc, s_obs_list=(20.0,))
        out["scale_test"][f"scale_{sc}"] = rsc["sites"]["s_20"]
        sr = rsc["sites"]["s_20"]
        for bname in ("all_k", "dirac_k_le_0.6"):
            b = sr["bands"][bname]
            line = (f"  scale={sc} (D={sr['D_loc']}) [{bname:14s}]: T_q/ex={b['T_q_over_ex']:.4f}, "
                    f"T_q/Ctrl={b['T_q_over_ctrl']:.4f}, T_q/T_1c={b['T_q_over_1c']:.4f}, "
                    f"max_rel_up={b['max_rel_up']:.3f}, max_rel_dn={b['max_rel_dn']:.3f}")
            print(line); lines.append(line)

    out["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
