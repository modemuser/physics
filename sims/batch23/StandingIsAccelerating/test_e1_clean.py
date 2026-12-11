#!/usr/bin/env python3
"""Test fixed Floquet slot sign and compare U_queue (integer D[j]) vs smooth Rindler evolution vs 1C."""
import math
import numpy as np
from run import build_flat_projectors, run_1c_accelerated, QueueChain


def check_e1(L=1600, kappa=0.02, s_obs=20.0, scale=4, m=0.004):
    # At kappa=0.02, s_obs=20: N(20) = 0.40, x_cap = 50, a_loc = 0.05, D_loc = 10
    ks, w_k, u_neg, u_pos = build_flat_projectors(L, m=m)
    x_coords = np.arange(L, dtype=float) - (L / 2.0)
    N_arr = np.clip(kappa * np.abs(x_coords), 0.02, 1.0)
    qc = QueueChain(L, N_arr, m=m, scale=scale)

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
    taus_loc = np.arange(-n_loc_max, n_loc_max + 1, dtype=float)
    win = np.exp(-(taus_loc ** 2) / (2.0 * sig_tau ** 2))
    win /= np.sqrt(np.sum(win ** 2))

    # Probe every global tick or every D_loc ticks
    e_p = np.zeros((2, qc.n_slots), dtype=np.complex128)
    e_p[0, qc.exit_idx[j_probe]] = math.sqrt(D_loc)
    e_p[1, qc.exit_idx[j_probe]] = math.sqrt(D_loc)

    chi_E = np.zeros((len(Es), 2, qc.n_slots), dtype=np.complex128)
    for iE in range(len(Es)):
        chi_E[iE] += win[n_loc_max] * e_p
    vp, vm = e_p.copy(), e_p.copy()
    for t in range(1, n_loc_max * D_loc + 1):
        vp = qc.step_adj(vp)
        vm = qc.step_fwd(vm)
        if t % D_loc == 0:
            n_step = t // D_loc
            w_p = win[n_loc_max + n_step]
            w_m = win[n_loc_max - n_step]
            for iE, E in enumerate(Es):
                chi_E[iE] += (w_p * np.exp(-1j * E * n_step)) * vp + (w_m * np.exp(+1j * E * n_step)) * vm

    # Compute overlaps with exact Floquet slot phase:
    # For neg mode (U_e |u_neg> = e^{+i w_k} |u_neg>), slot r has e^{-i w_k r / D[j]} / sqrt(D[j])
    # Wait: at r = D[j]-1 (exit), phase is e^{-i w_k (D-1)/D}. Equivalently e^{+i w_k (D-1-r)/D}!
    unique_D = np.unique(qc.D)
    for label, sign_fix in [("flat_slot", 0.0), ("floquet_right_sign", +1.0)]:
        W_up = np.zeros(len(Es))
        W_dn = np.zeros(len(Es))
        W_up_lowk = np.zeros(len(Es))
        W_dn_lowk = np.zeros(len(Es))
        low_mask = np.abs(ks) <= 0.6
        for iE in range(len(Es)):
            amp_neg = np.zeros(L, dtype=np.complex128)
            amp_pos = np.zeros(L, dtype=np.complex128)
            for d_val in unique_D:
                sites = np.where(qc.D == d_val)[0]
                s_idx = qc.offsets[sites][:, None] + np.arange(d_val)[None, :]
                c0 = chi_E[iE, 0, s_idx]
                c1 = chi_E[iE, 1, s_idx]
                for r in range(d_val):
                    arr0 = np.zeros(L, dtype=np.complex128)
                    arr1 = np.zeros(L, dtype=np.complex128)
                    arr0[sites] = c0[:, r]
                    arr1[sites] = c1[:, r]
                    f0 = np.conj(np.fft.fft(arr0))
                    f1 = np.conj(np.fft.fft(arr1))
                    if sign_fix == 0.0:
                        ph_n = 1.0 / math.sqrt(d_val)
                        ph_p = 1.0 / math.sqrt(d_val)
                    else:
                        # neg mode has U_queue = e^{+i w_k / D} -> psi[r] = e^{-i w_k r / D} / sqrt(D)
                        # <chi | psi_neg> = sum_r conj(chi[r]) * e^{-i w_k r / D} / sqrt(D)
                        ph_n = np.exp(-1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                        ph_p = np.exp(+1j * w_k * float(r) / float(d_val)) / math.sqrt(d_val)
                    amp_neg += ph_n * (f0 * u_neg[:, 0] + f1 * u_neg[:, 1])
                    amp_pos += ph_p * (f0 * u_pos[:, 0] + f1 * u_pos[:, 1])
            W_up[iE] = float(np.sum(np.abs(amp_neg) ** 2) / L)
            W_dn[iE] = float(np.sum(np.abs(amp_pos) ** 2) / L)
            W_up_lowk[iE] = float(np.sum(np.abs(amp_neg[low_mask]) ** 2) / L)
            W_dn_lowk[iE] = float(np.sum(np.abs(amp_pos[low_mask]) ** 2) / L)

        ratios = W_up / np.maximum(1e-30, W_dn)
        ratios_lk = W_up_lowk / np.maximum(1e-30, W_dn_lowk)
        slope = float(np.dot(Es, -np.log(ratios)) / np.dot(Es, Es))
        slope_lk = float(np.dot(Es, -np.log(ratios_lk)) / np.dot(Es, Es))
        print(f"\n[{label}] L={L}, kappa={kappa}, s={s_actual}, N={N_eff:.3f}, D={D_loc}")
        print(f"  ALL k: T_q/T_ex={(1/slope)/T_loc_exact if slope>0 else np.nan:.4f}, W_up={np.round(W_up, 5)}, W_dn={np.round(W_dn, 5)}")
        print(f"  |k|<=0.6: T_q/T_ex={(1/slope_lk)/T_loc_exact if slope_lk>0 else np.nan:.4f}, W_up={np.round(W_up_lowk, 5)}, W_dn={np.round(W_dn_lowk, 5)}")

    # Also compare 1C at exact same s_obs, kappa (and |k|<=0.6 vs all k)
    r1 = run_1c_accelerated(L, ks, w_k, u_neg, u_pos, kappa=kappa, s_obs_list=(s_actual,))[f"s_{s_actual:.0f}"]
    print(f"\n[1C] T_1c/T_ex={r1['ratio_T_over_exact']:.4f}, W_up={np.round(r1['W_up'], 5)}, W_dn={np.round(r1['W_dn'], 5)}")


if __name__ == "__main__":
    check_e1(L=1600, kappa=0.02, s_obs=20.0, scale=4)
