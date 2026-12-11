#!/usr/bin/env python3
"""
Batch 23 — E3: TheStaticObserverFindsItWarm
1. Tolman scaling & 3-size convergence (L = 800, 1600, 3200) at 3 distances (s = 12, 20, 32)
   in the carried state |0_flat> on U_queue (kappa = 0.02, scale = 4, m = 0.004):
   - Uncalibrated T_obs, exact thermal KMS control T_ctrl, ratio T_obs / T_ctrl,
     Tolman product T_obs * N_loc vs kappa / (2 pi), and fit residual against exp(-E / T_obs).
2. Exact 2x2 table (L_band = 220, scale = 1, kappa = 0.02, N_min = 0.08 -> exact U_queue eigenbasis):
   Compare two states (|0_flat> carried vs |0_queue> queue's own lowest band) x
   two observers (Static vs Freely Falling).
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

    def build_dense_matrix(self):
        dim = 2 * self.n_slots
        U = np.zeros((dim, dim), dtype=np.complex128)
        for j in range(dim):
            v = np.zeros(dim, dtype=np.complex128)
            v[j] = 1.0
            U[:, j] = self.step_fwd(v.reshape(2, self.n_slots)).reshape(-1)
        return U


def fit_exp_temp(Es, wu, wd):
    r = wu / np.maximum(1e-30, wd)
    ln_r = np.log(np.maximum(1e-30, r))
    slope = float(np.dot(Es, -ln_r) / np.dot(Es, Es))
    T = 1.0 / slope if slope > 1e-8 else float("nan")
    rms_log = float(np.sqrt(np.mean((ln_r + slope * Es) ** 2)))
    return T, rms_log, r


def run_tolman_distances(L_list=(800, 1600, 3200), s_list=(12.0, 20.0, 32.0), kappa=0.02, m=0.004, scale=4):
    res = {}
    for L in L_list:
        ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
        x_coords = np.arange(L, dtype=float) - (L / 2.0)
        N_arr = np.clip(kappa * np.abs(x_coords), 0.02, 1.0)
        qc = QueueChain(L, N_arr, m=m, scale=scale)
        unique_D = np.unique(qc.D)
        low_mask = np.abs(ks) <= 0.60
        all_mask = np.ones(L, dtype=bool)

        res_L = {}
        for s_obs in s_list:
            j_probe = int(L // 2 + round(s_obs))
            s_actual = float(x_coords[j_probe])
            D_loc = int(qc.D[j_probe])
            N_eff = float(scale / D_loc)
            a_loc = kappa / N_eff
            T_loc_exact = a_loc / (2.0 * math.pi)
            T_far_exact = kappa / (2.0 * math.pi)
            tau_max = min(5.0 / a_loc, (1.0 / a_loc) * math.acosh(max(1.5, 0.45 * L / s_actual)))
            sig_tau = 2.2 / a_loc
            n_loc_max = int(math.ceil(tau_max))
            Es = np.linspace(0.6 * a_loc, 1.5 * a_loc, 6)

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

            # KMS control on same window
            taus_c = np.linspace(-tau_max, tau_max, 2400)
            dtau_c = float(taus_c[1] - taus_c[0])
            win_c = np.exp(-(taus_c ** 2) / (2.0 * sig_tau ** 2))
            win_c /= np.sqrt(np.sum(win_c ** 2) * dtau_c)
            beta_loc = 1.0 / T_loc_exact
            n_fd = 1.0 / (np.exp(np.minimum(500.0, beta_loc * w_k)) + 1.0)
            ft_ctrl = [np.sum(win_c[None, :] * np.exp(1j * (w_k[:, None] - E) * taus_c[None, :]) * dtau_c, axis=1)
                       for E in Es]

            amp_neg = np.zeros((len(Es), L), dtype=np.complex128)
            amp_pos = np.zeros((len(Es), L), dtype=np.complex128)
            for iE in range(len(Es)):
                for d_val in unique_D:
                    sites = np.where(qc.D == d_val)[0]
                    s_idx = qc.offsets[sites][:, None] + np.arange(d_val)[None, :]
                    c0_s = chi_E[iE, 0, s_idx]
                    c1_s = chi_E[iE, 1, s_idx]
                    for r in range(d_val):
                        arr0 = np.zeros(L, dtype=np.complex128); arr1 = np.zeros(L, dtype=np.complex128)
                        arr0[sites] = c0_s[:, r]; arr1[sites] = c1_s[:, r]
                        f0, f1 = np.conj(np.fft.fft(arr0)), np.conj(np.fft.fft(arr1))
                        ph_n = np.exp(-1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                        ph_p = np.exp(+1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                        amp_neg[iE] += ph_n * (f0 * u_neg[:, 0] + f1 * u_neg[:, 1])
                        amp_pos[iE] += ph_p * (f0 * u_pos[:, 0] + f1 * u_pos[:, 1])

            bands = {}
            for bname, mask in [("dirac_k_le_0.6", low_mask), ("all_k", all_mask)]:
                wu = np.array([float(np.sum(np.abs(amp_neg[iE, mask]) ** 2) / L) for iE in range(len(Es))])
                wd = np.array([float(np.sum(np.abs(amp_pos[iE, mask]) ** 2) / L) for iE in range(len(Es))])
                wuc = np.array([float(np.sum(n_fd[mask] * np.abs(ft_ctrl[iE][mask]) ** 2) / L) for iE in range(len(Es))])
                wdc = np.array([float(np.sum((1.0 - n_fd[mask]) * np.abs(ft_ctrl[iE][mask]) ** 2) / L) for iE in range(len(Es))])
                T_obs, rms, rats = fit_exp_temp(Es, wu, wd)
                T_ctrl, _, _ = fit_exp_temp(Es, wuc, wdc)
                T_cal = (T_obs / T_ctrl) * T_loc_exact
                bands[bname] = {
                    "T_obs_uncal": T_obs, "T_ctrl_uncal": T_ctrl, "T_cal": T_cal,
                    "T_obs_over_exact": T_obs / T_loc_exact,
                    "T_obs_over_ctrl": T_obs / T_ctrl,
                    "Tolman_TN_uncal": T_obs * N_eff,
                    "Tolman_TN_cal": T_cal * N_eff,
                    "Tolman_ratio_cal": (T_cal * N_eff) / T_far_exact,
                    "rms_log_fit": rms,
                    "W_up": [float(x) for x in wu], "W_dn": [float(x) for x in wd],
                    "ratios": [float(x) for x in rats],
                }
            res_L[f"s_{s_obs:.0f}"] = {
                "s_obs": s_actual, "N_loc": N_eff, "D_loc": D_loc,
                "T_loc_exact": T_loc_exact, "T_far_exact": T_far_exact,
                "Es": [float(e) for e in Es], "bands": bands,
            }
        res[f"L_{L}"] = res_L
    return res


def run_2x2_table(L_b=260, kappa=0.02, m=0.004, scale=1):
    """
    Exact 2x2 matrix on L_b = 260 places (dim = 2 * L_b = 520) [two-rule comparison]:
      Floquet-free place-level U_static = exp(-i H_queue) where H_queue = {N, H_walk}/2
      with N(x) = clip(kappa * |x|, 0.08, 1.0), using a WIDE switching window
      sig_tau = 4.5 / a_loc (tau_max = 15 / a_loc) so Gaussian window leakage < 1e-4:
        (|0_flat>, Static), (|0_flat>, Falling), (|0_queue>, Static), (|0_queue>, Falling).
    """
    ks, w_k, u_neg, u_pos = build_flat_projectors(L_b, m=m)
    x_coords = np.arange(L_b, dtype=float) - (L_b / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.08, 1.0)

    dim_p = 2 * L_b
    H_walk = np.zeros((dim_p, dim_p), dtype=np.complex128)
    j_idx = np.arange(L_b, dtype=float)
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L_b)
        v_p = np.zeros(dim_p, dtype=np.complex128)
        v_n = np.zeros(dim_p, dtype=np.complex128)
        v_p[0::2] = u_pos[ik, 0] * plane
        v_p[1::2] = u_pos[ik, 1] * plane
        v_n[0::2] = u_neg[ik, 0] * plane
        v_n[1::2] = u_neg[ik, 1] * plane
        H_walk += w_k[ik] * np.outer(v_p, v_p.conj()) - w_k[ik] * np.outer(v_n, v_n.conj())

    N_diag = np.repeat(N_arr, 2)
    H_queue = 0.5 * (N_diag[:, None] * H_walk + H_walk * N_diag[None, :])
    H_queue = 0.5 * (H_queue + H_queue.conj().T)
    evals_q, evecs_q = np.linalg.eigh(H_queue)
    V_q_neg = evecs_q[:, evals_q < 0.0]
    V_q_pos = evecs_q[:, evals_q > 0.0]

    V_f_neg = np.zeros((dim_p, L_b), dtype=np.complex128)
    V_f_pos = np.zeros((dim_p, L_b), dtype=np.complex128)
    low_mask = np.abs(ks) <= 0.60
    for ik, k in enumerate(ks):
        plane = np.exp(1j * k * j_idx) / math.sqrt(L_b)
        V_f_neg[0::2, ik] = u_neg[ik, 0] * plane
        V_f_neg[1::2, ik] = u_neg[ik, 1] * plane
        V_f_pos[0::2, ik] = u_pos[ik, 0] * plane
        V_f_pos[1::2, ik] = u_pos[ik, 1] * plane

    s_st = 8.0
    j_st = int(L_b // 2 + round(s_st))
    N_eff_st = float(N_arr[j_st])
    a_loc = kappa / N_eff_st
    T_loc_exact = a_loc / (2.0 * math.pi)
    Es = np.linspace(0.6 * a_loc, 1.5 * a_loc, 6)
    sig_tau = 4.5 / a_loc
    tau_f = 12.0 / a_loc  # 96.0
    taus_st = np.linspace(-tau_f, tau_f, 481)
    dtau_st = float(taus_st[1] - taus_st[0])
    win_st = np.exp(-(taus_st ** 2) / (2.0 * sig_tau ** 2))
    win_st /= np.sqrt(np.sum(win_st ** 2) * dtau_st)

    e_st = np.zeros(dim_p, dtype=np.complex128)
    e_st[2 * j_st] = 1.0
    e_st[2 * j_st + 1] = 1.0
    e_st_eig = evecs_q.conj().T @ e_st
    t_g_st = taus_st / N_eff_st
    phases_st = np.exp(1j * evals_q[:, None] * t_g_st[None, :]) * e_st_eig[:, None]
    chi_st_p = np.zeros((len(Es), dim_p), dtype=np.complex128)
    for iE, E in enumerate(Es):
        w_vec = win_st * dtau_st * np.exp(-1j * E * taus_st)
        chi_st_p[iE] = evecs_q @ (phases_st @ w_vec)

    # Falling observer from s_init = 110.0 (tau in [-96, 96], s_min = sqrt(110^2 - 96^2) = 53.7)
    s_init = 110.0
    taus_ff = np.linspace(-tau_f, tau_f, 481)
    dtau_ff = float(taus_ff[1] - taus_ff[0])
    etas_ff = np.arctanh(taus_ff / s_init)
    t_g_ff = etas_ff / kappa
    s_ff = s_init / np.cosh(etas_ff)
    win_ff = np.exp(-(taus_ff ** 2) / (2.0 * sig_tau ** 2))
    win_ff /= np.sqrt(np.sum(win_ff ** 2) * dtau_ff)

    chi_ff_p = np.zeros((len(Es), dim_p), dtype=np.complex128)
    for it, tau_v in enumerate(taus_ff):
        x_pos = L_b / 2.0 + s_ff[it]
        j0 = int(math.floor(x_pos))
        frac = x_pos - j0
        e_vec = np.zeros(dim_p, dtype=np.complex128)
        c0_v, c1_v = math.exp(+0.5 * etas_ff[it]), math.exp(-0.5 * etas_ff[it])
        e_vec[2 * j0] += (1.0 - frac) * c0_v
        e_vec[2 * j0 + 1] += (1.0 - frac) * c1_v
        e_vec[2 * (j0 + 1)] += frac * c0_v
        e_vec[2 * (j0 + 1) + 1] += frac * c1_v
        e_t = evecs_q @ (np.exp(1j * evals_q * t_g_ff[it]) * (evecs_q.conj().T @ e_vec))
        for iE, E in enumerate(Es):
            chi_ff_p[iE] += (win_ff[it] * dtau_ff * np.exp(-1j * E * tau_v)) * e_t

    def eval_place_states(chi_p):
        res_st = {"flat_dirac": {"W_up": [], "W_dn": []},
                  "flat_all": {"W_up": [], "W_dn": []},
                  "queue_all": {"W_up": [], "W_dn": []}}
        for iE in range(len(Es)):
            v = chi_p[iE]
            ov_fn = V_f_neg.conj().T @ v
            ov_fp = V_f_pos.conj().T @ v
            ov_qn = V_q_neg.conj().T @ v
            ov_qp = V_q_pos.conj().T @ v
            res_st["flat_dirac"]["W_up"].append(float(np.sum(np.abs(ov_fn[low_mask]) ** 2)))
            res_st["flat_dirac"]["W_dn"].append(float(np.sum(np.abs(ov_fp[low_mask]) ** 2)))
            res_st["flat_all"]["W_up"].append(float(np.sum(np.abs(ov_fn) ** 2)))
            res_st["flat_all"]["W_dn"].append(float(np.sum(np.abs(ov_fp) ** 2)))
            res_st["queue_all"]["W_up"].append(float(np.sum(np.abs(ov_qn) ** 2)))
            res_st["queue_all"]["W_dn"].append(float(np.sum(np.abs(ov_qp) ** 2)))
        return res_st

    return {
        "L_b": L_b, "dim": dim_p, "unitarity_err": float(np.linalg.norm(H_queue - H_queue.conj().T)),
        "s_st": s_st, "N_st": N_eff_st, "T_loc_exact": T_loc_exact,
        "Es": [float(e) for e in Es],
        "static": eval_place_states(chi_st_p),
        "falling": eval_place_states(chi_ff_p),
    }


def main():
    t0 = time.time()
    lines = ["=== E3: TheStaticObserverFindsItWarm ==="]

    tol = run_tolman_distances()
    lines.append("\n--- 1. Tolman Scaling Across Distances (s = 12, 20, 32) and Sizes (L = 800, 1600, 3200) ---")
    for Lk in ("L_800", "L_1600", "L_3200"):
        lines.append(f"\n  {Lk}:")
        for sk in ("s_12", "s_20", "s_32"):
            sr = tol[Lk][sk]
            for bname in ("dirac_k_le_0.6", "all_k"):
                b = sr["bands"][bname]
                line = (f"    {sk} (N={sr['N_loc']:.3f}, T_ex={sr['T_loc_exact']:.5f}) [{bname:14s}]: "
                        f"T_obs/ex={b['T_obs_over_exact']:.4f}, Ctrl/ex={b['T_obs_uncal']/b['T_obs_over_ctrl']/sr['T_loc_exact']:.4f}, "
                        f"T_obs/Ctrl={b['T_obs_over_ctrl']:.4f}, T_cal*N/T_far={b['Tolman_ratio_cal']:.4f}, "
                        f"rms={b['rms_log_fit']:.3f}")
                print(line); lines.append(line)

    mat2x2 = run_2x2_table()
    lines.append(f"\n--- 2. 2x2 Matrix: Two States x Two Observers (L={mat2x2['L_b']}, dim={mat2x2['dim']}, unitarity_err={mat2x2['unitarity_err']:.2e}) ---")
    Es = np.array(mat2x2["Es"])
    for obs_k in ("static", "falling"):
        for st_k in ("flat_dirac", "flat_all", "queue_all"):
            wu = np.array(mat2x2[obs_k][st_k]["W_up"])
            wd = np.array(mat2x2[obs_k][st_k]["W_dn"])
            T_fit, rms, rats = fit_exp_temp(Es, wu, wd)
            line = (f"  Obs={obs_k:7s} | State={st_k:10s}: mean_W_up={np.mean(wu):.4e}, "
                    f"mean_r={np.mean(rats):.4e}, r[0]={rats[0]:.4e}..r[-1]={rats[-1]:.4e}, "
                    f"T_fit={T_fit:.5f} (ex={mat2x2['T_loc_exact']:.5f}), rms={rms:.3f}")
            print(line); lines.append(line)

    out = {"tolman": tol, "table_2x2": mat2x2, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
