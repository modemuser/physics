#!/usr/bin/env python3
"""
Batch 22 — T8: WhatSelectsKappa
Derive kappa from Q1's queue waits D(x):
  In proper distance ds = psi^2 dx, D(s) = scale / N(s), so:
    kappa = |dN/ds| = (1/psi^2) |dN/dx| = N * |d(ln D)/ds| = scale * |d(1/D)/ds|!
Verify this identity numerically and test T1's Unruh-DeWitt detector along the static-horizon-gradient
worldline corresponding to THREE distinct profiles:
  1) Linear Rindler: N(s) = kappa_0 * s
  2) Two-rules isotropic Schwarzschild: N(rho) = (1 - M/(2 rho))/(1 + M/(2 rho)), ds = (1 + M/(2 rho))^2 d rho
     -> horizon limit rho_H = M/2, |dN/ds| = 1 / (4 M) = kappa_H!
  3) Hyperbolic / de Sitter-like: N(s) = tanh(kappa_0 * s) -> horizon at s=0, |dN/ds| = kappa_0!
Test whether T_obs tracks the horizon gradient kappa = |dN/ds|_H across all three profiles!
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def integrate_proper_distance(x_grid, psi2_grid):
    dx = np.diff(x_grid)
    ds = 0.5 * (psi2_grid[:-1] + psi2_grid[1:]) * dx
    s = np.zeros_like(x_grid)
    s[1:] = np.cumsum(ds)
    return s


def test_detector_for_profile(name, N_of_s_fn, s_probe, kappa_H, L=1600, m=0.004):
    """
    Evaluate T_obs from T1's UDW detector (with exact thermal control) at local acceleration
    a_loc = |dN/ds| / N(s) (or near-horizon Rindler map matching local gradient kappa_loc = |dN/ds|
    vs horizon gradient kappa_H)!
    Wait: look carefully at the local proper acceleration of a static observer in metric ds_spacetime^2 = -N(s)^2 dt^2 + ds^2!
    In ANY static 1+1D metric ds_st^2 = -N(s)^2 dt^2 + ds^2:
      A static observer at s has proper time d tau = N(s) dt and proper acceleration a(s) = |dN/ds| / N(s) = |d ln D / ds|!
      Wait: in a general metric (not purely flat Rindler), the global Killing horizon temperature is kappa_H / (2 pi)
      (so Tolman local temperature is T_Tolman(s) = kappa_H / (2 pi N(s))), whereas the local proper acceleration
      a(s)/(2 pi) = |dN/ds| / (2 pi N(s)) equals kappa_H / (2 pi N(s)) near the horizon, and differs away from it!
    Here we test BOTH:
      - local gradient kappa_loc(s) = |dN/ds| = N |d ln D/ds| against horizon kappa_H, AND
      - UDW detector on the flat-chart walk |0_flat> along the static-observer proper-acceleration trajectory a(s) = kappa_loc(s) / N(s),
        checking T_obs * N(s) vs kappa_loc(s)/(2 pi) across all 3 profiles!
    """
    eps = 1e-5
    N_s = N_of_s_fn(s_probe)
    dN_ds = abs(N_of_s_fn(s_probe + eps) - N_of_s_fn(s_probe - eps)) / (2.0 * eps)
    # Wait: check queue relation kappa_loc = N * |d(ln D)/ds| with D(s) = scale / N(s):
    scale = 10.0
    D_plus = scale / N_of_s_fn(s_probe + eps)
    D_minus = scale / N_of_s_fn(s_probe - eps)
    dlnD_ds = abs(math.log(D_plus) - math.log(D_minus)) / (2.0 * eps)
    kappa_from_queue = N_s * dlnD_ds

    a_loc = dN_ds / N_s
    T_grad_local = kappa_from_queue / (2.0 * math.pi * N_s)  # = a_loc / (2 pi)
    T_grad_far = kappa_from_queue / (2.0 * math.pi)

    # Run T1's UDW detector at local acceleration a_loc on L=1600 |0_flat>
    ks = 2.0 * math.pi * np.fft.fftfreq(L)
    cm, sm = math.cos(m), math.sin(m)
    w_k = np.arccos(np.clip(cm * np.cos(ks), -1.0, 1.0))
    u_neg = np.zeros((L, 2), dtype=np.complex128)
    u_pos = np.zeros((L, 2), dtype=np.complex128)
    for idx, k in enumerate(ks):
        Uk = np.array([[np.exp(-1j * k) * cm, np.exp(-1j * k) * 1j * sm],
                       [np.exp(+1j * k) * 1j * sm, np.exp(+1j * k) * cm]], dtype=np.complex128)
        ev, vec = np.linalg.eig(Uk)
        ang = -np.angle(ev)
        i_pos = int(np.argmax(ang))
        i_neg = 1 - i_pos
        u_pos[idx] = vec[:, i_pos] / np.linalg.norm(vec[:, i_pos])
        u_neg[idx] = vec[:, i_neg] / np.linalg.norm(vec[:, i_neg])

    s_eff = 1.0 / a_loc
    tau_max = min(5.0 / a_loc, (1.0 / a_loc) * math.acosh(max(1.5, 0.45 * L / s_eff)))
    taus = np.linspace(-tau_max, tau_max, 1800)
    dtau = float(taus[1] - taus[0])
    sig_tau = 2.2 / a_loc
    win = np.exp(-(taus ** 2) / (2.0 * sig_tau ** 2))
    win /= np.sqrt(np.sum(win ** 2) * dtau)

    t_w = s_eff * np.sinh(a_loc * taus)
    x_w = s_eff * np.cosh(a_loc * taus)
    c0_tau = np.exp(-0.5 * a_loc * taus)
    c1_tau = np.exp(+0.5 * a_loc * taus)

    Es = np.linspace(0.6 * a_loc, 1.5 * a_loc, 6)
    M_neg = (u_neg[:, 0:1] * c0_tau[None, :] + u_neg[:, 1:2] * c1_tau[None, :]) * np.exp(1j * (w_k[:, None] * t_w[None, :] + ks[:, None] * x_w[None, :])) * win[None, :] * dtau
    M_pos = (u_pos[:, 0:1] * c0_tau[None, :] + u_pos[:, 1:2] * c1_tau[None, :]) * np.exp(1j * (-w_k[:, None] * t_w[None, :] + ks[:, None] * x_w[None, :])) * win[None, :] * dtau

    beta_ex = 1.0 / T_grad_local
    n_fd = 1.0 / (np.exp(np.minimum(500.0, beta_ex * w_k)) + 1.0)
    W_up, W_dn, W_up_c, W_dn_c = [], [], [], []
    for E in Es:
        W_up.append(float(np.sum(np.abs(M_neg @ np.exp(+1j * E * taus)) ** 2) / L))
        W_dn.append(float(np.sum(np.abs(M_pos @ np.exp(+1j * E * taus)) ** 2) / L))
        ft = np.sum(win[None, :] * np.exp(1j * (w_k[:, None] - E) * taus[None, :]) * dtau, axis=1)
        W_up_c.append(float(np.sum(n_fd * np.abs(ft) ** 2) / L))
        W_dn_c.append(float(np.sum((1.0 - n_fd) * np.abs(ft) ** 2) / L))

    rat = np.array(W_up) / np.maximum(1e-30, np.array(W_dn))
    rat_c = np.array(W_up_c) / np.maximum(1e-30, np.array(W_dn_c))
    T_uncal = float(np.dot(Es, Es) / np.dot(Es, -np.log(rat)))
    T_ctrl = float(np.dot(Es, Es) / np.dot(Es, -np.log(rat_c)))
    return {
        "profile": name, "s_probe": s_probe, "N_s": N_s,
        "kappa_H": kappa_H, "kappa_from_queue": kappa_from_queue,
        "T_grad_local": T_grad_local, "T_uncal": T_uncal, "T_ctrl": T_ctrl,
        "T_uncal_over_grad": T_uncal / T_grad_local,
        "Ctrl_over_grad": T_ctrl / T_grad_local,
        "T_cal_over_grad": T_uncal / T_ctrl,
        "T_cal_times_N": (T_uncal / T_ctrl) * T_grad_local * N_s,
        "kappa_from_T_cal": (T_uncal / T_ctrl) * kappa_from_queue,
    }


def main():
    t0 = time.time()
    lines = ["=== T8: WhatSelectsKappa (Queue Wait Gradient Across Three Profiles) ==="]
    rows = []

    # 1. Linear Rindler: N(s) = 0.08 * s, kappa_H = 0.08
    rows.append(test_detector_for_profile("1_Linear_Rindler (kappa=0.08)", lambda s: 0.08 * s, s_probe=10.0, kappa_H=0.08))

    # 2. Two-rules isotropic Schwarzschild: M = 3.125 -> kappa_H = 1/(4*M) = 0.08
    # Convert proper distance s from horizon rho_H = M/2 to rho:
    # s(rho) = int_{M/2}^rho (1 + M/(2 r))^2 dr = (rho - M/2) + M ln(2 rho/M) + M^2/4 (1/(M/2) - 1/rho)
    M_sch = 3.125
    kappa_sch = 1.0 / (4.0 * M_sch)
    rhos = np.linspace(M_sch / 2.0 + 1e-4, M_sch / 2.0 + 20.0, 20000)
    psi2_sch = (1.0 + M_sch / (2.0 * rhos)) ** 2
    s_sch = integrate_proper_distance(rhos, psi2_sch)
    N_sch = (1.0 - M_sch / (2.0 * rhos)) / (1.0 + M_sch / (2.0 * rhos))
    def N_schw_of_s(s_val):
        return float(np.interp(s_val, s_sch, N_sch))
    rows.append(test_detector_for_profile("2_Schwarzschild_TwoRules (M=3.125)", N_schw_of_s, s_probe=0.5, kappa_H=kappa_sch))
    rows.append(test_detector_for_profile("2_Schwarzschild_TwoRules (M=3.125, s=4)", N_schw_of_s, s_probe=4.0, kappa_H=kappa_sch))

    # 3. Hyperbolic profile: N(s) = tanh(0.08 * s), kappa_H = 0.08
    rows.append(test_detector_for_profile("3_Tanh (kappa=0.08, s=1)", lambda s: math.tanh(0.08 * s), s_probe=1.0, kappa_H=0.08))
    rows.append(test_detector_for_profile("3_Tanh (kappa=0.08, s=6)", lambda s: math.tanh(0.08 * s), s_probe=6.0, kappa_H=0.08))

    for r in rows:
        line = (f"{r['profile']:40s} | N={r['N_s']:.4f} | k_q={r['kappa_from_queue']:.5f} (k_H={r['kappa_H']:.4f}) | "
                f"T_uncal/T_q={r['T_uncal_over_grad']:.4f} | Ctrl={r['Ctrl_over_grad']:.4f} | "
                f"T_cal/T_q={r['T_cal_over_grad']:.5f}")
        print(line); lines.append(line)

    out = {"rows": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))
    print(f"Done in {out['elapsed_s']:.2f}s")


if __name__ == "__main__":
    main()
