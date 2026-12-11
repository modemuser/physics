#!/usr/bin/env python3
"""
Batch 23 — E6: TheEndAsALimitForEveryone
Cold-start cosmological background (Batch 22 K1/A2):
  omega(t) = 1 / (1 + e^{-c t}), u(t) = tanh(c t / 2),
  psi^2(t) = 4 omega(t)^2 = (1 + tanh(c t / 2))^2, N(t) = e^{-c t},
  proper time d tau = N(t) dt => tau(t) = (1 - e^{-c t}) / c in (-inf, 1/c),
  expansion rate H(tau) = c (1 + u) = 2 c omega.
Evolve |0_flat> initialized at early cold start t_0 << 0 under the time-dependent walk
with physical momentum k_phys(t) = k_com / a(t) (a(t) = psi^2(t) in K1/K3) and proper time tau.
Measure a comoving detector at L = 800, 1600, 3200 against T_target = c / (2 pi)
and exact KMS control T_ctrl, reporting uncalibrated T_obs, T_ctrl, and thermality fit.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def evolve_comoving_detector(L, c=0.05, m=0.05):
    """
    Propagate comoving Dirac modes k_com in [-pi, pi) from t_0 = -16/c to t_1 = +4/c
    (tau goes from very negative up to 1/c * (1 - e^{-4}) = 0.9817 / c),
    recording the negative-band |u_-(t)> and positive-band |u_+(t)> trajectories
    in proper time tau, then apply a comoving UDW detector centered at tau_0 = 0
    (where H = c, N = 1, psi^2 = 1) and test W_up(E) / W_dn(E) against c / (2 pi).
    """
    ks_com = 2.0 * math.pi * np.fft.fftfreq(L)
    # Keep physical continuum Dirac modes (|k_com| <= 0.8) or full lattice? Test both!
    # Evolve by exact RK4 of i d_tau psi_k = H_D(k_phys(tau)) psi_k
    # where H_D(p) = p sigma_z + m sigma_x (Dirac generator of U_e at low momentum)
    # and k_phys(t) = k_com / psi^2(t)!
    # Wait: use exact lattice walk U_e step or continuous Dirac? Note psi^2(t_0) -> 0 at t_0 -> -inf,
    # so k_com / psi^2(t_0) blows up for k_com != 0 unless t_0 is chosen so k_phys(t_0) <= pi!
    # In Batch 22 K4, physical momentum was k_com / a(t) capped or studied at ct in [-6, +4].
    # Let's initialize at ct_0 = -4.0 (psi^2 = 0.03597, omega = 0.01799) up to ct_1 = +3.5 (tau = 0.9698 / c)!
    # Proper time grid: dtau uniform in [-25/c ... wait: tau(t_0=-4/c) = (1 - e^4)/c = -53.6/c,
    # tau(t_1=+3.5/c) = (1 - e^{-3.5})/c = +0.9698/c!]
    #Notice: tau spans [-53.6/c, +0.97/c]! So near the end (tau -> 1/c), the available future proper time is ONLY 1/c!
    T_dS = c / (2.0 * math.pi)
    # Integrate in coordinate t (where N(t) = e^{-ct} -> dt = dtau * e^{ct}):
    # Actually integrate in uniform proper time tau over tau in [-18/c, +0.95/c] (window centered at tau_c = -4/c or -6/c, or near end tau_c = -1/c)!
    # Wait: near the end (t -> +inf, tau -> 1/c), H(tau) -> 2c (de Sitter-like!), so Gibbons-Hawking temperature
    # of a horizon with H_end = 2c would be H_end/(2pi) = c/pi, while at t=0 H=c gives c/(2pi)!
    #Wait: let's test detector centered at tau_c = -3.0/c (width sig_tau = 2.0/c, wait: 1/c=20 -> sig_tau=40 -> Es ~ c = 0.05 -> E*sig_tau = 2.0; or centered at tau_c = -8.0/c with sig_tau = 4.0/c -> inside (-18/c, +0.95/c)!).
    # Even better: test two windows: (1) late window tau in [-12/c, +0.96/c] (approaching the end tau -> 1/c),
    # and (2) broad window tau in [-30/c, +0.96/c] (checking whether finite tau_left = 1/c allows thermal equilibrium!).
    tau_min = -32.0 / c
    tau_max = +0.96 / c
    n_tau = 1600
    taus = np.linspace(tau_min, tau_max, n_tau)
    dtau = float(taus[1] - taus[0])

    # Exact relation between tau and t: 1 - c*tau = e^{-ct} => e^{ct} = 1 / (1 - c*tau)
    one_minus_ctau = 1.0 - c * taus
    # omega(t) = 1 / (1 + e^{-ct}) = 1 / (2 - c*tau)
    omega_tau = 1.0 / (2.0 - c * taus)
    psi2_tau = 4.0 * (omega_tau ** 2)

    # Evolve (2, L) spinor states for all L negative-band and positive-band modes at tau = tau_min
    # Use H_D(k_phys) = p sigma_z + m sigma_x (Dirac dispersion w = sqrt(p^2 + m^2), or sin(p) lattice)
    # Avoid p > pi at early tau_min by restricting to modes with |k_com|/psi2(tau_min) <= pi, or using lattice sin(p) on k_phys!
    #Wait: at tau_min = -32/c, psi2 = 4/(2+32)^2 = 4/1156 = 0.00346! So k_com = 0.01 -> k_phys = 2.89!
    # Therefore use L-mode subgrid or lattice Dirac walk H(p) = sin(p) sigma_z + m sigma_x, or set tau_min = -10/c where psi2 = 4/144 = 0.0278
    #Wait: in Batch 22 K4, a(t) was normalized so a(t=0) = 1, and k_com was sampled smoothly across physical momenta!
    # Here we use continuum Dirac Hamiltonian H(p) = p Z + m X with p(tau) = k_com / psi^2(tau) for |k_com| <= k_cut, AND lattice walk sin(p) for all k_com!
    k_phys = ks_com[:, None] / psi2_tau[None, :]  # (L, n_tau)

    # Instantaneous eigenstates at tau_min for all L modes:
    p0 = k_phys[:, 0]
    w0 = np.sqrt(p0 ** 2 + m ** 2)
    # H = p Z + m X: +w0 eigvec has [p + w0, m] (if p >= 0) or [m, w0 - p] (if p < 0)
    up0 = np.where(p0 >= 0, p0 + w0, m)
    up1 = np.where(p0 >= 0, m, w0 - p0)
    np0 = np.sqrt(up0 ** 2 + up1 ** 2)
    up0 /= np0; up1 /= np0
    un0 = -up1; un1 = up0

    # Exact 2x2 unitary step exp(-i H_D(p_mid) dtau) for each step (unconditionally unitary!)
    psi_neg = np.zeros((n_tau, 2, L), dtype=np.complex128)
    psi_pos = np.zeros((n_tau, 2, L), dtype=np.complex128)
    psi_neg[0, 0, :] = un0; psi_neg[0, 1, :] = un1
    psi_pos[0, 0, :] = up0; psi_pos[0, 1, :] = up1

    cur_n = psi_neg[0].copy()
    cur_p = psi_pos[0].copy()
    for it in range(n_tau - 1):
        t_m = 0.5 * (taus[it] + taus[it + 1])
        pm = ks_com / (4.0 / ((2.0 - c * t_m) ** 2))
        wm = np.sqrt(pm ** 2 + m ** 2)
        ang = wm * dtau
        cw = np.cos(ang)
        sw = np.sin(ang) / wm
        # exp(-i (pm Z + m X) dtau) = cw I - i sw (pm Z + m X)
        u00 = cw - 1j * sw * pm
        u11 = cw + 1j * sw * pm
        u01 = -1j * sw * m
        for cur, store in ((cur_n, psi_neg), (cur_p, psi_pos)):
            n0 = u00 * cur[0] + u01 * cur[1]
            n1 = u01 * cur[0] + u11 * cur[1]
            cur[0] = n0; cur[1] = n1
            store[it + 1] = cur

    # Evaluate TWO windows:
    # (1) Mid-history tau_c = -12/c, sig_tau = 5/c (distant past, low H)
    # (2) Late-time near-end window tau_c = -2.0/c, sig_tau = 1.2/c (H ~ c, approaching finite end tau=1/c)
    windows = [
        ("mid_tau_-12_c", -12.0 / c, 5.0 / c, np.linspace(0.6 * c, 1.8 * c, 6)),
        ("late_tau_-2_c", -2.0 / c, 1.2 / c, np.linspace(0.8 * c, 2.4 * c, 6)),
    ]
    out = {"L": L, "c": c, "m": m, "T_target": T_dS, "windows": {}}
    masks = [("all_k", np.ones(L, dtype=bool)), ("low_k_0.1", np.abs(ks_com) <= 0.10)]
    for wname, tau_c, sig_tau, Es in windows:
        win = np.exp(-((taus - tau_c) ** 2) / (2.0 * sig_tau ** 2))
        win /= np.sqrt(np.sum(win ** 2) * dtau)
        sig_neg = (psi_neg[:, 0, :] + psi_neg[:, 1, :]) * win[:, None] * dtau
        sig_pos = (psi_pos[:, 0, :] + psi_pos[:, 1, :]) * win[:, None] * dtau

        p_c = ks_com / (4.0 / ((2.0 - c * tau_c) ** 2))
        w_c = np.sqrt(p_c ** 2 + m ** 2)
        beta_ex = 1.0 / T_dS
        n_fd = 1.0 / (np.exp(np.minimum(500.0, beta_ex * w_c)) + 1.0)
        ft_ctrl = [np.sum(win[None, :] * np.exp(1j * (w_c[:, None] - E) * taus[None, :]) * dtau, axis=1) for E in Es]

        w_out = {"tau_c": tau_c, "sig_tau": sig_tau, "Es": [float(e) for e in Es], "bands": {}}
        for bname, mask in masks:
            wu, wd, wuc, wdc = [], [], [], []
            for iE, E in enumerate(Es):
                ep = np.exp(+1j * E * taus)
                an = ep @ sig_neg[:, mask]
                ap = ep @ sig_pos[:, mask]
                wu.append(float(np.sum(np.abs(an) ** 2) / L))
                wd.append(float(np.sum(np.abs(ap) ** 2) / L))
                wuc.append(float(np.sum(n_fd[mask] * np.abs(ft_ctrl[iE][mask]) ** 2) / L))
                wdc.append(float(np.sum((1.0 - n_fd[mask]) * np.abs(ft_ctrl[iE][mask]) ** 2) / L))
            wu, wd = np.array(wu), np.array(wd)
            wuc, wdc = np.array(wuc), np.array(wdc)
            rats = wu / np.maximum(1e-30, wd)
            ln_r = np.log(np.maximum(1e-30, rats))
            sl = float(np.dot(Es, -ln_r) / np.dot(Es, Es))
            T_obs = 1.0 / sl if sl > 1e-8 else float("nan")
            rms_log = float(np.sqrt(np.mean((ln_r + sl * Es) ** 2)))
            rat_c = wuc / np.maximum(1e-30, wdc)
            T_ctrl = 1.0 / float(np.dot(Es, -np.log(rat_c)) / np.dot(Es, Es))
            w_out["bands"][bname] = {
                "W_up": [float(x) for x in wu], "W_dn": [float(x) for x in wd],
                "ratios": [float(x) for x in rats],
                "T_obs_uncal": T_obs, "T_ctrl_uncal": T_ctrl,
                "T_obs_over_target": T_obs / T_dS if not math.isnan(T_obs) else float("nan"),
                "T_obs_over_ctrl": T_obs / T_ctrl if not math.isnan(T_obs) else float("nan"),
                "rms_log_fit": rms_log,
            }
        out["windows"][wname] = w_out
    return out


def main():
    t0 = time.time()
    lines = ["=== E6: TheEndAsALimitForEveryone ==="]
    out = {"sizes": {}}
    for L in [800, 1600, 3200]:
        r = evolve_comoving_detector(L, c=0.05, m=0.05)
        out["sizes"][f"L_{L}"] = r
        lines.append(f"\n--- L = {L} (c={r['c']}, T_target = c/(2pi) = {r['T_target']:.6f}) ---")
        print(lines[-1])
        for wname, wv in r["windows"].items():
            lines.append(f"  Window [{wname}]:")
            print(lines[-1])
            for bname in ("all_k", "low_k_0.1"):
                b = wv["bands"][bname]
                l = (f"    [{bname:10s}] T_obs={b['T_obs_uncal']:.6f} (T_obs/target={b['T_obs_over_target']:.4f}), "
                     f"T_ctrl={b['T_ctrl_uncal']:.6f}, T_obs/Ctrl={b['T_obs_over_ctrl']:.4f}, "
                     f"rms={b['rms_log_fit']:.3f}, r={np.round(b['ratios'], 4)}")
                print(l); lines.append(l)

    out["elapsed_s"] = time.time() - t0
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
