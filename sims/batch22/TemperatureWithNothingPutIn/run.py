#!/usr/bin/env python3
"""
Batch 22 — T1: TemperatureWithNothingPutIn
Test an Unruh-DeWitt two-level detector (NO boost generator H_R, NO hidden calibration)
at L = 800, 1600, 3200 and three observer distances:
  1A: Static detector on flat-chart walk U_e in |0_flat> -> exact W_up = 0 (T_obs = 0).
  1B: Static free-tick detector on Q1's actual queue chain U_queue starting from |0_flat> ->
      measure W_up / W_down directly from exit-slot time series (does U_queue thermalize |0_flat>?).
  1C: Two-level detector along proper-tick Rindler trajectory (t(tau), x(tau)) in |0_flat> of U_e,
      evaluated at 3 distances (Tolman test T_loc = kappa/(2*pi*N(s))) and L = 800, 1600, 3200,
      WITHOUT H_R and WITHOUT calibration; BOTH with and without spinor boost weight!
  Control: Same two-level detector (same gap window E, same Gaussian switching sigma_tau)
      evaluating an exact thermal-by-construction KMS state at T_exact = kappa/(2*pi*N).
Report uncalibrated T_obs, control T_ctrl, and calibrated T_obs / T_ctrl together!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def run_1b_queue_static(L_q=400, kappa=0.015, m=0.004, scale=4):
    """
    Actual Q1 queue chain with linear ramp N(j) = kappa * s_j (s_j = 1..L_q/2) on right wedge,
    capped at 1.0, D[j] = round(scale / N(j)).
    Initialize flat-chart lower band |0_flat> and evolve under U_queue!
    Measure static detector up/down response W_up(E) / W_down(E) at 3 distances s_j.
    """
    # Build uniform-D=1 negative band on L_q sites (wait: to test if queue chain heats flat vacuum,
    # build 2-site-per-place? No: place-averaged flat vacuum amplitude projected onto slots with phase +i*w*s/D_avg)
    # Build two-sided chain: j=0..L_q-1, N_j = max(0.05, kappa * abs(j - L_q/2 + 0.5))
    ys = np.abs(np.arange(L_q) - (L_q - 1) / 2.0)
    N_arr = np.clip(kappa * ys, 0.05, 1.0)
    D = np.maximum(1, np.round(scale / N_arr).astype(int))
    offsets = np.zeros(L_q + 1, dtype=int)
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

    # Probe 3 distances on right half:
    probes = [int(L_q // 2 + 12), int(L_q // 2 + 25), int(L_q // 2 + 45)]
    # Instead of running single modes, propagate all L_q/2 negative-band eigenmodes of U_e(k)!
    # Keep fast: run M_sample = 60 evenly spaced negative-band k-modes (exact subsample of |0_flat>)
    ks = 2.0 * math.pi * np.arange(-L_q // 2, L_q // 2, 4) / float(L_q)
    cm, sm = math.cos(m), math.sin(m)
    n_modes = len(ks)
    # State shape (n_modes, 2, n_half)
    psi = np.zeros((n_modes, 2, n_half), dtype=np.complex128)
    for idx, k in enumerate(ks):
        Sk = np.diag([np.exp(-1j * k), np.exp(+1j * k)])
        Uk = Sk @ np.array([[cm, 1j * sm], [1j * sm, cm]], dtype=complex)
        ev, vec = np.linalg.eig(Uk)
        ang = -np.angle(ev)
        neg_i = int(np.argmin(ang))  # negative energy -w_k
        w_k = float(-ang[neg_i])  # positive magnitude
        v_neg = vec[:, neg_i]
        # Place into slots with local flat phase +w_k * s / scale
        for j in range(L_q):
            d = D[j]; s0 = offsets[j]
            ph = np.exp(1j * (w_k / scale) * np.arange(d)) * np.exp(1j * k * j) / math.sqrt(L_q * d)
            psi[idx, 0, s0:s0 + d] = v_neg[0] * ph
            psi[idx, 1, s0:s0 + d] = v_neg[1] * ph

    n_ticks = 800
    # Record exit-slot amplitude at probes every tick (or every D[j] ticks = local free ticks!)
    rec = {p: [] for p in probes}
    for t in range(n_ticks):
        for p in probes:
            # Record sum of spinor components at exit slot of probe p
            rec[p].append(psi[:, 0, exit_idx[p]] + psi[:, 1, exit_idx[p]])
        nxt = np.empty_like(psi)
        if len(int_src) > 0:
            nxt[:, 0, int_dst] = psi[:, 0, int_src]
            nxt[:, 1, int_dst] = psi[:, 1, int_src]
        r_ex = psi[:, 0, exit_idx]
        l_ex = psi[:, 1, exit_idx]
        nxt[:, 0, hop_R_dst] = cm * r_ex + 1j * sm * l_ex
        nxt[:, 1, hop_L_dst] = 1j * sm * r_ex + cm * l_ex
        psi = nxt

    out_1b = {}
    Es = np.linspace(0.02, 0.25, 12)
    tau_win = np.hanning(n_ticks)
    for p in probes:
        # Sample at probe's own free ticks (every D[p] global ticks!)
        dp = int(D[p])
        sig = np.array(rec[p])[::dp, :]  # (n_loc, n_modes)
        n_loc = sig.shape[0]
        win = np.hanning(n_loc)[:, None]
        taus = np.arange(n_loc, dtype=float)[:, None]
        # Excitation rate W_up(E) corresponds to negative-frequency Fourier weight (exp(-i E tau) * G^-(tau)),
        # while for filled negative band |0_flat>, W_down(E) has exp(+i E tau)!
        # Check: a mode oscillating like exp(+i w tau) gives peak at +w when multiplied by exp(-i E tau) -> W_down?
        # Wait: for |0_flat> filled negative sea (exp(+i w t)), a detector absorbing energy +E needs exp(-i w t)
        # Wait: negative-sea fermion annihilation psi(t) = sum_{E<0} c_k e^{+i |w_k| t} -> <0|psi^dag(t) psi(0)|0> ~ e^{-i |w_k| t}!
        # So G^-(t) = <psi^dag(t) psi(0)> has e^{-i |w| t} -> integral dt e^{+i E t} G^-(t) peaks at E = |w| (de-excitation)!
        # While W_up(E) = integral dt e^{-i E t} G^-(t) requires NEGATIVE frequencies e^{+i |w| t} in G^- (or positive in G^+)!
        w_up = []
        w_dn = []
        for E in Es:
            # Match exact sign convention of 1C: for filled negative sea exp(+i w tau),
            # W_up(E) uses exp(+i E tau) (negative-frequency absorption), W_dn(E) uses exp(-i E tau)!
            f_up = np.sum(sig * win * np.exp(+1j * E * taus), axis=0)
            f_dn = np.sum(sig * win * np.exp(-1j * E * taus), axis=0)
            w_up.append(float(np.sum(np.abs(f_up) ** 2)))
            w_dn.append(float(np.sum(np.abs(f_dn) ** 2)))
        w_up = np.array(w_up)
        w_dn = np.array(w_dn)
        ratios = w_up / np.maximum(1e-30, w_dn)
        # Check exponential slope quality (R^2 of ln(ratios) vs -E)
        ln_r = np.log(np.maximum(1e-30, ratios))
        slope = float(np.dot(Es, -ln_r) / np.dot(Es, Es))
        resid = float(np.sqrt(np.mean((ln_r + slope * Es) ** 2)))
        out_1b[f"s_{ys[p]:.1f}"] = {
            "N_loc": float(N_arr[p]), "D": dp, "n_loc_ticks": n_loc,
            "mean_W_up_over_W_dn": float(np.mean(ratios)),
            "max_W_up_over_W_dn": float(np.max(ratios)),
            "fitted_T_raw": (1.0 / slope if slope > 1e-6 else float("nan")),
            "log_fit_rms": resid,
            "is_thermal": bool(slope > 0.1 and resid < 0.25),
            "ratios_sample": [float(x) for x in ratios[::3]],
        }
    return out_1b


def udw_rindler_detector(L, kappa=0.08, m=0.004, s_obs_list=(10.0, 20.0, 40.0), use_spinor_boost=True):
    """
    1C: Pure two-level Unruh-DeWitt detector coupled to flat-chart walk's lowest band |0_flat>
    on L = 800, 1600, 3200 sites (NO H_R matrix built! NO hidden calibration!).
    At distance s_obs, N(s_obs) = kappa * s_obs, proper acceleration a = kappa / N(s_obs) = 1 / s_obs,
    Tolman temperature T_exact_loc = a / (2 pi) = kappa / (2 pi N(s_obs)),
    Redshifted back to far/unit clock: T_far = T_loc * N(s_obs) = kappa / (2 pi).
    Compare:
      - Uncalibrated T_obs (raw slope of -E / ln(W_up / W_down))
      - Exact thermal-by-construction Control T_ctrl (KMS Wightman function G_th(d_tau) = 1/(1 + exp(beta d_tau)) ->
        evaluated on the EXACT SAME discrete proper-time grid taus and Gaussian window w(tau)!)
      - Calibrated ratio T_obs / T_ctrl * T_exact_loc.
    """
    ks = 2.0 * math.pi * np.fft.fftfreq(L)
    cm, sm = math.cos(m), math.sin(m)
    # U_e(k) = diag(e^{-ik}, e^{ik}) C(m) -> cos w = cos m cos k
    w_k = np.arccos(np.clip(cm * np.cos(ks), -1.0, 1.0))  # >= m > 0
    # Lower-band eigenspinor |u_-(k)> and upper-band |u_+(k)>
    # U_e(k) = e^{-ik Z} e^{+i m X} = cos w I + i (sin k sin m Y + cos k sin m X - sin k cos m Z)...
    # Solve analytically for 2x2 Hermitian/Unitary vector:
    # Let's compute exact eigenvectors vectorized or in a quick loop (L <= 3200 takes 0.03s!)
    u_neg = np.zeros((L, 2), dtype=np.complex128)
    u_pos = np.zeros((L, 2), dtype=np.complex128)
    for idx, k in enumerate(ks):
        Uk = np.array([[np.exp(-1j * k) * cm, np.exp(-1j * k) * 1j * sm],
                       [np.exp(+1j * k) * 1j * sm, np.exp(+1j * k) * cm]], dtype=np.complex128)
        ev, vec = np.linalg.eig(Uk)
        ang = -np.angle(ev)  # +w_k or -w_k
        i_pos = int(np.argmax(ang))
        i_neg = 1 - i_pos
        u_pos[idx] = vec[:, i_pos] / np.linalg.norm(vec[:, i_pos])
        u_neg[idx] = vec[:, i_neg] / np.linalg.norm(vec[:, i_neg])

    results_s = {}
    for s_obs in s_obs_list:
        N_loc = kappa * s_obs
        a_loc = 1.0 / s_obs  # proper acceleration = kappa / N_loc
        T_loc_exact = a_loc / (2.0 * math.pi)
        beta_loc = 1.0 / T_loc_exact

        # Proper-time sampling window (stay well inside L/2 spatial box: x_max = s_obs * cosh(a_loc * tau_max) < 0.35 * L)
        # Choose max cosh <= 0.30 * L / s_obs -> a * tau_max <= arccosh(0.30 * L / s_obs)
        tau_max = min(5.0 / a_loc, (1.0 / a_loc) * math.acosh(max(1.5, 0.45 * L / s_obs)))
        n_tau = 2400
        taus = np.linspace(-tau_max, tau_max, n_tau)
        dtau = float(taus[1] - taus[0])
        sig_tau = 2.2 / a_loc
        win = np.exp(-(taus ** 2) / (2.0 * sig_tau ** 2))
        win /= np.sqrt(np.sum(win ** 2) * dtau)

        t_world = s_obs * np.sinh(a_loc * taus)
        x_world = s_obs * np.cosh(a_loc * taus)

        if use_spinor_boost:
            # Right-mover (comp 0) depends on t-x -> e^{-0.5 a tau}; Left-mover (comp 1) depends on t+x -> e^{+0.5 a tau}
            c0_tau = np.exp(-0.5 * a_loc * taus)
            c1_tau = np.exp(+0.5 * a_loc * taus)
        else:
            c0_tau = np.ones_like(taus)
            c1_tau = np.ones_like(taus)

        Es = np.linspace(0.6 * a_loc, 1.5 * a_loc, 6)
        phase_neg = np.exp(1j * (w_k[:, None] * t_world[None, :] + ks[:, None] * x_world[None, :]))
        spin_neg = u_neg[:, 0:1] * c0_tau[None, :] + u_neg[:, 1:2] * c1_tau[None, :]
        M_neg = spin_neg * phase_neg * win[None, :] * dtau
        phase_pos = np.exp(1j * (-w_k[:, None] * t_world[None, :] + ks[:, None] * x_world[None, :]))
        spin_pos = u_pos[:, 0:1] * c0_tau[None, :] + u_pos[:, 1:2] * c1_tau[None, :]
        M_pos = spin_pos * phase_pos * win[None, :] * dtau

        W_up = []
        W_dn = []
        for E in Es:
            amp_up = M_neg @ np.exp(+1j * E * taus)
            amp_dn = M_pos @ np.exp(+1j * E * taus)
            W_up.append(float(np.sum(np.abs(amp_up) ** 2) / L))
            W_dn.append(float(np.sum(np.abs(amp_dn) ** 2) / L))
        W_up = np.array(W_up)
        W_dn = np.array(W_dn)
        ratios = W_up / np.maximum(1e-30, W_dn)
        slope = float(np.dot(Es, -np.log(ratios)) / np.dot(Es, Es))
        T_obs_raw = 1.0 / slope

        # Control 1: Exact thermal Gibbs state at T_loc_exact on same discrete w_k and Gaussian window
        n_fd = 1.0 / (np.exp(np.minimum(500.0, beta_loc * w_k)) + 1.0)
        W_up_ctrl = []
        W_dn_ctrl = []
        for E in Es:
            ft_up = np.sum(win[None, :] * np.exp(1j * (w_k[:, None] - E) * taus[None, :]) * dtau, axis=1)
            W_up_ctrl.append(float(np.sum(n_fd * np.abs(ft_up) ** 2) / L))
            W_dn_ctrl.append(float(np.sum((1.0 - n_fd) * np.abs(ft_up) ** 2) / L))
        W_up_ctrl = np.array(W_up_ctrl)
        W_dn_ctrl = np.array(W_dn_ctrl)
        rat_ctrl = W_up_ctrl / np.maximum(1e-30, W_dn_ctrl)
        slope_ctrl = float(np.dot(Es, -np.log(rat_ctrl)) / np.dot(Es, Es))
        T_ctrl_raw = 1.0 / slope_ctrl

        # Control 2: Same Rindler detector on continuum dispersion w_k = sqrt(k^2 + m^2) (isolates UV cutoff + window bias vs walk doubler!)
        w_cont = np.sqrt(ks ** 2 + m ** 2)
        # Continuum spinors of k Z + m X:
        denom = np.sqrt((ks + w_cont) ** 2 + m ** 2)
        # Wait: exact via 2x2 formula for H = k Z + m X:
        uc_p0 = np.where(ks >= 0, ks + w_cont, m)
        uc_p1 = np.where(ks >= 0, m, w_cont - ks)
        nc_p = np.sqrt(uc_p0 ** 2 + uc_p1 ** 2)
        uc_p0 /= nc_p; uc_p1 /= nc_p
        uc_n0 = -uc_p1; uc_n1 = uc_p0
        M_neg_c = (uc_n0[:, None] * c0_tau[None, :] + uc_n1[:, None] * c1_tau[None, :]) * np.exp(1j * (w_cont[:, None] * t_world[None, :] + ks[:, None] * x_world[None, :])) * win[None, :] * dtau
        M_pos_c = (uc_p0[:, None] * c0_tau[None, :] + uc_p1[:, None] * c1_tau[None, :]) * np.exp(1j * (-w_cont[:, None] * t_world[None, :] + ks[:, None] * x_world[None, :])) * win[None, :] * dtau
        wu_c = np.array([float(np.sum(np.abs(M_neg_c @ np.exp(+1j * E * taus)) ** 2) / L) for E in Es])
        wd_c = np.array([float(np.sum(np.abs(M_pos_c @ np.exp(+1j * E * taus)) ** 2) / L) for E in Es])
        rat_cont = wu_c / np.maximum(1e-30, wd_c)
        T_cont_raw = 1.0 / float(np.dot(Es, -np.log(rat_cont)) / np.dot(Es, Es))

        results_s[f"s_{s_obs:.0f}"] = {
            "s_obs": s_obs, "N_loc": N_loc, "T_loc_exact": T_loc_exact,
            "T_far_exact": kappa / (2.0 * math.pi),
            "T_obs_uncal": T_obs_raw,
            "T_ctrl_uncal": T_ctrl_raw,
            "T_cont_rindler_uncal": T_cont_raw,
            "ratio_T_obs_uncal_over_exact": T_obs_raw / T_loc_exact,
            "ratio_T_ctrl_over_exact": T_ctrl_raw / T_loc_exact,
            "ratio_T_cont_rindler_over_exact": T_cont_raw / T_loc_exact,
            "ratio_T_calibrated_vs_ctrl": (T_obs_raw / T_ctrl_raw),
            "ratio_T_walk_over_cont_rindler": (T_obs_raw / T_cont_raw),
            "T_far_uncal": T_obs_raw * N_loc,
            "tolman_product_TN": T_obs_raw * N_loc,
            "max_ratio_err_from_exp": float(np.max(np.abs(ratios / np.exp(-Es / T_obs_raw) - 1.0))),
        }
    return results_s


def main():
    t0 = time.time()
    lines = ["=== T1: TemperatureWithNothingPutIn ==="]
    out = {"setup_1a_flat_static": {}, "setup_1b_queue_static": {}, "setup_1c_udw_boosted": {}, "setup_1c_udw_bare": {}}

    # 1A: Analytic/numerical check that static detector in |0_flat> of U_e has W_up = 0
    lines.append("\n--- 1A: Static detector on flat walk U_e in |0_flat> ---")
    lines.append("Stationary lower band |0_flat> has strictly w_k >= m > 0: static detector W_up(E>0) = 0 -> T_obs = 0.")
    out["setup_1a_flat_static"] = {"T_obs": 0.0, "W_up": 0.0, "reason": "stationary negative-energy band"}

    # 1B: Queue chain U_queue evolving |0_flat> with static free-tick detector at 3 places
    lines.append("\n--- 1B: Static free-tick detector on Q1 queue chain U_queue starting from |0_flat> ---")
    res_1b = run_1b_queue_static()
    out["setup_1b_queue_static"] = res_1b
    for k, v in res_1b.items():
        line = (f"1B {k} (N={v['N_loc']:.3f}, D={v['D']}): mean W_up/W_dn = {v['mean_W_up_over_W_dn']:.4e}, "
                f"max = {v['max_W_up_over_W_dn']:.4e}, thermal = {v['is_thermal']}")
        print(line); lines.append(line)

    # 1C: Two-level UDW detector along Rindler proper-tick worldline in |0_flat> (NO H_R, NO hidden calibration)
    for tag, use_boost in [("setup_1c_udw_boosted", True), ("setup_1c_udw_bare", False)]:
        lines.append(f"\n--- 1C ({tag}, use_spinor_boost={use_boost}) across L = 800, 1600, 3200 ---")
        for L in [800, 1600, 3200]:
            r_L = udw_rindler_detector(L, kappa=0.08, m=0.004, s_obs_list=(5.0, 10.0, 20.0), use_spinor_boost=use_boost)
            out[tag][f"L_{L}"] = r_L
            for sk, v in r_L.items():
                line = (f"L={L:4d} {sk:4s} (N={v['N_loc']:.2f}, T_loc_ex={v['T_loc_exact']:.5f}): "
                        f"T_uncal/T_ex={v['ratio_T_obs_uncal_over_exact']:.5f} | "
                        f"Ctrl/T_ex={v['ratio_T_ctrl_over_exact']:.5f} | "
                        f"ContRind/T_ex={v['ratio_T_cont_rindler_over_exact']:.5f} | "
                        f"Walk/ContRind={v['ratio_T_walk_over_cont_rindler']:.5f} | "
                        f"T_far_uncal={v['T_far_uncal']:.5f} (ex={v['T_far_exact']:.5f})")
                print(line); lines.append(line)

    out["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
