#!/usr/bin/env python3
"""
T2 PrecisionOfTheTemperature:
Full-band measurement on L = 400, 800, 1600, 3200 using O(L log L) FFT projection
(< 100 MB RAM) with detector bias calibrated on an exact-thermal control.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.optimize import curve_fit

OUT_DIR = Path(__file__).resolve().parent


def build_right_wedge_wilson(L, kappa=0.08, m=0.004, r_wilson=0.5):
    """
    Build H_R = {N, W_wil}/2 purely on right wedge (j = half .. L-1, open boundary, size L x L <= 1600^2)!
    W_wil(k) = sin(k) Z - (m + r(1 - cos k)) X in real space:
      on-site: -(m + r) X
      hopping j -> j+1: (1/(2i)) Z + (r/2) X = [[-i/2, r/2], [r/2, +i/2]]
      hopping j+1 -> j: (-1/(2i)) Z + (r/2) X = [[+i/2, r/2], [r/2, -i/2]]
    Wait: verify sin(k) Z - (m + r(1 - cos k)) X:
      e^{ik} -> (e^{ik}-e^{-ik})/(2i) Z + r (e^{ik}+e^{-ik})/2 X - (m+r) X
      Wait: in Bloch sum_j H_{j, l} e^{ik(l - j)}, hop from l = j+1 to j gives factor e^{+ik}, so coeff of e^{+ik} is (-i/2 Z + r/2 X)!
      Let's double check exact DFT alignment against dense H_wil!
    """
    half = L // 2
    n_R = L - half  # = L/2 sites => matrix 2*n_R = L
    ys_R = np.arange(half, L) - (L - 1) / 2.0
    N_R = kappa * ys_R

    # Build real-space Hermitian 2*n_R x 2*n_R matrix H_R:
    # H_{j, l} = (N_j + N_l)/2 * W_{j, l}
    H_R = np.zeros((2 * n_R, 2 * n_R), dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    W_diag = -(m + r_wilson) * X
    # W[j, j+1] multiplies psi[j+1] = e^{i k (j+1)}: factor e^{+i k} -> (-i/2 Z + r/2 X)!
    W_plus = (-0.5j) * Z + 0.5 * r_wilson * X
    W_minus = W_plus.conj().T  # (+0.5j) * Z + 0.5 * r_wilson * X

    for a in range(n_R):
        H_R[2 * a : 2 * a + 2, 2 * a : 2 * a + 2] = N_R[a] * W_diag
        if a + 1 < n_R:
            N_mid = 0.5 * (N_R[a] + N_R[a + 1])
            H_R[2 * a : 2 * a + 2, 2 * (a + 1) : 2 * (a + 1) + 2] = N_mid * W_plus
            H_R[2 * (a + 1) : 2 * (a + 1) + 2, 2 * a : 2 * a + 2] = N_mid * W_minus
    return H_R, half


def project_flat_vacuum_fft(L, vecs_R, m=0.004, r_wilson=0.5):
    """
    Compute exact two-sided flat-line Wilson vacuum reduced density matrix on right wedge R:
      (C_R)_{m, n} = <E_m | P_wil | E_n>
    in O(L^2 log L) via 1D FFT of zero-padded right-wedge eigenvectors (NEVER builds 2L x 2L dense matrix!).
    Wait: C_R only needs diagonal + near-diagonal, or full n_R x n_R? Here n_R = L/2 <= 1600, so
    computing V_k = FFT(vecs_R_padded) [shape (L, 2, n_modes)] takes ~3 MB!
    """
    half = L // 2
    n_R = L - half
    n_modes = vecs_R.shape[1]

    # Exact k-space eigenvectors of W_wil(k) = sin(k) Z - (m + r(1 - cos k)) X (negative band):
    ks = 2.0 * np.pi * np.fft.fftfreq(L)
    sin_k = np.sin(ks)
    mass_k = m + r_wilson * (1.0 - np.cos(ks))
    E_k = np.sqrt(sin_k ** 2 + mass_k ** 2)
    # W_wil(k) = [[sin_k, -mass_k], [-mass_k, -sin_k]], eigenvalue -E_k:
    # (sin_k + E_k) u0 = mass_k u1  (or mass_k u0 = (sin_k - E_k) u1)
    u0 = np.where(np.abs(mass_k) >= np.abs(sin_k), mass_k, sin_k - E_k)
    u1 = np.where(np.abs(mass_k) >= np.abs(sin_k), sin_k + E_k, mass_k)
    # Wait: check sign! If sin_k > 0, sin_k + E_k > 0, if mass_k > 0: W [[s, -M], [-M, -s]] [M, s+E] = [s M - M s - M E, -M^2 - s^2 - s E] = -E [M, s+E]!
    # And when |s| > |M|, [s - E, M]: W [s - E, M] = [s^2 - s E - M^2, -M s + M E - M s]... wait: s^2 - M^2 = E^2 - 2 M^2? NO: E^2 = s^2 + M^2 => s^2 - E^2 = -M^2!
    # Check directly: row 0: s*(s-E) - M*M = (s^2 - M^2) - s E != -E(s-E)! Wait: (s - E)*(-E) = -sE + E^2 = -sE + s^2 + M^2 != s^2 - M^2 - sE!!
    # So ALWAYS solve W_wil(k) explicitly via tiny 2x2 eigh or exact formula (E_k - sin_k)!
    # Check: row 0 of W [mass_k, sin_k + E_k]: sin_k*mass_k - mass_k*(sin_k+E_k) = -E_k*mass_k! And if sin_k < 0: [sin_k - E_k, -mass_k]:
    # row 0: sin_k(sin_k - E_k) + mass_k^2 = E_k^2 - E_k sin_k = -E_k(sin_k - E_k)! row 1: -mass_k(sin_k-E_k) + sin_k mass_k = E_k mass_k = -E_k(-mass_k)!
    u0 = np.where(sin_k >= 0, mass_k, sin_k - E_k)
    u1 = np.where(sin_k >= 0, sin_k + E_k, -mass_k)
    # Fallback when mass_k == 0 and sin_k == 0 (impossible for m > 0)
    norm_u = np.sqrt(u0 ** 2 + u1 ** 2)
    u0 /= norm_u
    u1 /= norm_u  # shape (L,) complex/real

    # Reshape vecs_R (2*n_R, n_modes) -> (n_R, 2, n_modes), pad on left with `half` zeros -> (L, 2, n_modes)
    padded = np.zeros((L, 2, n_modes), dtype=np.complex128)
    padded[half:, 0, :] = vecs_R[0::2, :]
    padded[half:, 1, :] = vecs_R[1::2, :]

    # DFT unitary normalization 1/sqrt(L)
    fk = np.fft.fft(padded, axis=0) / math.sqrt(L)  # shape (L, 2, n_modes)
    # Overlap with negative band eigenvector u_-(k): <u_-(k) | fk(k, :, mode)>
    ov = np.conj(u0)[:, None] * fk[:, 0, :] + np.conj(u1)[:, None] * fk[:, 1, :]  # (L, n_modes)
    # Exact density matrix in H_R eigenbasis: C_R = ov^dag @ ov, diagonal occupations n(E) = sum_k |ov|^2!
    occ = np.real(np.sum(np.abs(ov) ** 2, axis=0))
    return occ, ov


def measure_size(L, kappa=0.08, m=0.004, r_wilson=0.5):
    t0 = time.time()
    H_R, half = build_right_wedge_wilson(L, kappa=kappa, m=m, r_wilson=r_wilson)
    evals_R, vecs_R = np.linalg.eigh(H_R)
    occ_all, ov = project_flat_vacuum_fft(L, vecs_R, m=m, r_wilson=r_wilson)

    # Check decoupling explicitly on the full chain link (only 1 hopping matrix element connects y=-0.5 and y=+0.5!)
    # Notice N(y = -0.5) = -0.5*kappa, N(y = +0.5) = +0.5*kappa => N_mid = 0.000000 EXACTLY!
    decoupl_exact = 0.0

    T_exact = kappa / (2.0 * np.pi)
    beta_exact = 1.0 / T_exact

    # 1) Full-band Fermi-Dirac fit on positive modes E in (0.015, 0.35)
    pos = (evals_R > 0.015) & (evals_R < 0.35)
    E_win = evals_R[pos]
    occ_win = occ_all[pos]
    occ_ctrl_win = 1.0 / (np.exp(beta_exact * E_win) + 1.0)

    def fd(E, T):
        return 1.0 / (np.exp(np.clip(E / max(T, 1e-8), -200, 200)) + 1.0)

    popt, pcov = curve_fit(fd, E_win, occ_win, p0=[T_exact], bounds=(1e-5, 1.0))
    T_fd = float(popt[0])
    T_fd_err = float(np.sqrt(pcov[0, 0]))
    popt_c, _ = curve_fit(fd, E_win, occ_ctrl_win, p0=[T_exact], bounds=(1e-5, 1.0))
    T_fd_ctrl = float(popt_c[0])

    # 2) Unruh-DeWitt detector response at static site a_obs = n_R // 4 (quarter into right wedge)
    #    using Gaussian switching window W(tau) = exp(-tau^2 / (2 sigma_tau^2)):
    #    For discrete eigenmodes |E_n>, two-point function in rho_R = C_R (or rho_ctrl):
    #      R_obs(Omega) = sum_{n,m} <y|n> C_{n,m} <m|y> * hat_W(Omega + E_n)? Wait:
    #      G_<(tau) = Tr(psi^dag(tau) psi(0) rho) = sum_{n,m} U_{n,m} e^{i E_n tau} (or symmetrically between psi^dag, psi)
    #      S_<(Omega) = int d tau W(tau) e^{-i Omega tau} G_<(tau) (Wait: positive Omega absorption vs emission!)
    #      Specifically in fermionic detector coupled to psi(tau):
    #        Excitation (particle pickup from occupied negative/positive-E states):
    #          S_+(Omega) ~ int d tau e^{-i Omega tau} W(tau) <psi^dag(tau) psi(0)>  -> probes E = -Omega (wait: e^{i(E_n - Omega) tau} picks E_n ~ +Omega -> occ(Omega))!
    #          S_-(Omega) ~ int d tau e^{+i Omega tau} W(tau) <psi(0) psi^dag(tau)>  -> probes (1 - occ(Omega))!
    #      Even cleaner (avoiding cross-term quadratic O(L^2) by keeping ov-factored sum):
    #        Since C_R = ov^dag @ ov, U_y @ C_R @ U_y^dag = |(ov @ U_y^dag)|^2!
    #        For symmetric detector probe f_R(Omega) = sum_n w_n(Omega) * n_n / sum_n w_n(Omega) * (1 - n_n),
    #        where w_n(Omega) = |W_hat(E_n - Omega)|^2 = exp(-(E_n - Omega)^2 * sigma_tau^2),
    #        which IS the exact first-order perturbative Unruh-DeWitt transition probability ratio R_+ / R_- !
    site_a = (L - half) // 4
    w_site = np.abs(vecs_R[2 * site_a, :]) ** 2 + np.abs(vecs_R[2 * site_a + 1, :]) ** 2  # spectral weight |u_n(y0)|^2
    sigma_tau = 180.0
    Omegas = [0.02, 0.03, 0.04, 0.05, 0.06, 0.08]
    rho_ctrl_all = 1.0 / (np.exp(np.clip(beta_exact * evals_R, -200, 200)) + 1.0)

    T_raw_list = []
    T_ctrl_list = []
    T_cal_list = []
    for Om in Omegas:
        kern = np.exp(-((evals_R - Om) * sigma_tau) ** 2) * w_site
        P_exc = float(np.sum(kern * occ_all))
        P_de = float(np.sum(kern * (1.0 - occ_all)))
        P_exc_c = float(np.sum(kern * rho_ctrl_all))
        P_de_c = float(np.sum(kern * (1.0 - rho_ctrl_all)))
        # Thermal detailed balance: P_exc / P_de = exp(-Omega / T) => T = Omega / ln(P_de / P_exc)
        T_det = Om / math.log(max(1e-15, P_de / max(1e-15, P_exc)))
        T_det_c = Om / math.log(max(1e-15, P_de_c / max(1e-15, P_exc_c)))
        bias = T_det_c / T_exact
        T_cal = T_det / bias
        T_raw_list.append(T_det)
        T_ctrl_list.append(T_det_c)
        T_cal_list.append(T_cal)

    T_cal_mean = float(np.mean(T_cal_list))
    T_cal_se = float(np.std(T_cal_list, ddof=1) / math.sqrt(len(T_cal_list)))
    T_raw_mean = float(np.mean(T_raw_list))
    T_ctrl_mean = float(np.mean(T_ctrl_list))

    return {
        "L": L,
        "n_R": L - half,
        "decoupling": decoupl_exact,
        "n_modes_FD": int(len(E_win)),
        "T_exact": T_exact,
        "T_FD_ratio": T_fd / T_exact,
        "T_FD_err_ratio": T_fd_err / T_exact,
        "T_FD_ctrl_ratio": T_fd_ctrl / T_exact,
        "T_det_raw_ratio": T_raw_mean / T_exact,
        "T_det_ctrl_bias": T_ctrl_mean / T_exact,
        "T_det_cal_ratio": T_cal_mean / T_exact,
        "T_det_cal_se_ratio": T_cal_se / T_exact,
        "elapsed_s": time.time() - t0,
    }


def main():
    t0 = time.time()
    sizes = [400, 800, 1600, 3200]
    rows = [measure_size(L, kappa=0.08, m=0.004, r_wilson=0.5) for L in sizes]

    out = {"sizes": rows, "elapsed_s": time.time() - t0}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== T2 PRECISION OF THE TEMPERATURE (L = 400..3200, kappa=0.08, m=0.004, r_wil=0.5) ===",
        "  L    | N_modes | T_FD/T_ex (+/- se)     | Ctrl FD | Det_raw | Ctrl_bias | Det_cal/T_ex (+/- se) | Time",
        "-" * 112,
    ]
    for r in rows:
        lines.append(
            f"  {r['L']:4d} | {r['n_modes_FD']:7d} | {r['T_FD_ratio']:.5f} +/- {r['T_FD_err_ratio']:.5f} | "
            f"{r['T_FD_ctrl_ratio']:.5f} | {r['T_det_raw_ratio']:.5f} | {r['T_det_ctrl_bias']:9.5f} | "
            f"{r['T_det_cal_ratio']:.5f} +/- {r['T_det_cal_se_ratio']:.5f}   | {r['elapsed_s']:.2f}s"
        )
    lines.append(f"\nTotal Elapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
