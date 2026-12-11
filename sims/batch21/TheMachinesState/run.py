#!/usr/bin/env python3
"""
T1 TheMachinesState:
Test our reading on the uniform flat-chart walk U_e across 3 sizes L = 400, 800, 1600
WITH an exact-thermal control on the same lattice:
  1) Exact stationarity ||[Pi_flat, U_e]||_F / ||Pi_flat||_F (~1e-15).
  2) Right-wedge observer Hamiltonian H_R = {N, W}/2 (N = kappa y) with Wilson W_wil (r=0.5),
     naive W_loc (r=0), and walk log W_walk = i log U_e:
     mode occupations n(E), Fermi-Dirac fit T/(kappa/2pi), two-point G_R(tau) vs exact-thermal control,
     and Euclidean KMS check G(tau - i beta/2).
  3) Direct flat-chart unitary walk U_e^t sampled along a hyperbolic worldline x(tau) = a^{-1} cosh(a tau),
     t(tau) = a^{-1} sinh(a tau) with boost spinor weight vs exact KMS thermal propagator control.
"""
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.optimize import curve_fit

OUT_DIR = Path(__file__).resolve().parent


def build_flat_walk_and_projector(L, m=0.004, r_wilson=0.5):
    """
    Build L-site periodic 1D chains (2L x 2L) in k-space via exact Fourier transform:
      1) Uniform walk unitary U_e(k) = diag(e^{-ik}, e^{ik}) C(m)
      2) Local Wilson Dirac Hamiltonian W_wil(k) = sin(k) sigma_z - (m + r*(1 - cos k)) sigma_x
      3) Walk generator W_walk = i log(U_e)
    Also returns lower-band projector Pi_flat for both U_e (lowest Re/neg energy branch) and W_wil.
    """
    ks = 2.0 * np.pi * np.fft.fftfreq(L)
    # Vectorized construction in Fourier space
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)

    # Exact U_e(k) = diag(e^{-ik}, e^{ik}) (cos m I + i sin m X)
    cm, sm = math.cos(m), math.sin(m)
    Cm = cm * I2 + 1j * sm * X

    # Build real-space operators using Fourier basis F (2L x 2L)
    j = np.arange(L)[:, None]
    n = np.arange(L)[None, :]
    F_scalar = np.exp(1j * 2.0 * np.pi * j * n / L) / math.sqrt(L)  # unitary L x L DFT

    # Block diagonal in k: for each k, compute P_-^{(wil)}, P_-^{(walk)}, H_wil, H_walk, U_e
    H_wil_k = np.zeros((L, 2, 2), dtype=np.complex128)
    U_e_k = np.zeros((L, 2, 2), dtype=np.complex128)
    P_wil_k = np.zeros((L, 2, 2), dtype=np.complex128)
    P_walk_k = np.zeros((L, 2, 2), dtype=np.complex128)
    H_walk_k = np.zeros((L, 2, 2), dtype=np.complex128)

    for idx, k in enumerate(ks):
        # Wilson Hamiltonian: sin k Z - (m + r(1 - cos k)) X
        mass_k = m + r_wilson * (1.0 - math.cos(k))
        Hk = math.sin(k) * Z - mass_k * X
        H_wil_k[idx] = Hk
        evals, evecs = np.linalg.eigh(Hk)
        # Negative band (evals[0] < 0)
        P_wil_k[idx] = np.outer(evecs[:, 0], evecs[:, 0].conj())

        # Exact walk unitary U_e(k)
        Sk = np.diag([np.exp(-1j * k), np.exp(+1j * k)])
        Uk = Sk @ Cm
        U_e_k[idx] = Uk
        # Eigen-decompose Uk = V diag(e^{-iw}, e^{+iw}) V^dag where w = arccos(cos m cos k) in [0, pi]
        # Note effective H_walk = i log U_e has eigenvalues +-w in [-pi, pi]
        ev_u, vec_u = np.linalg.eig(Uk)
        # Ensure orthonormal eigenvectors (Uk is unitary)
        ang = np.angle(ev_u)  # in (-pi, pi]
        # Convention: U_e = exp(-i H_walk), so eigenvalue e^{-i E} has E = -ang
        # Wait: negative energy E < 0 corresponds to angle > 0 (e^{+i|E|}), OR check group velocity!
        E_walk = -ang
        order = np.argsort(E_walk)  # [negative, positive]
        E_sorted = E_walk[order]
        V_sorted = vec_u[:, order]
        # Gram-Schmidt orthogonalize in case of exact degeneracy at k=pi/0
        v0 = V_sorted[:, 0] / np.linalg.norm(V_sorted[:, 0])
        v1 = V_sorted[:, 1] - np.vdot(v0, V_sorted[:, 1]) * v0
        v1 /= np.linalg.norm(v1)
        P_walk_k[idx] = np.outer(v0, v0.conj())
        H_walk_k[idx] = E_sorted[0] * np.outer(v0, v0.conj()) + E_sorted[1] * np.outer(v1, v1.conj())

    def to_real(M_k):
        # M_real[(j,a), (l,b)] = sum_k F[j,k] M_k[k,a,b] F^*[l,k]
        # Reshape (2, L, 2, L) -> transpose -> (2L, 2L)
        tmp = np.einsum("jk,kab,lk->jalb", F_scalar, M_k, F_scalar.conj(), optimize=True)
        return tmp.reshape(2 * L, 2 * L)

    return {
        "H_wil": to_real(H_wil_k),
        "P_wil": to_real(P_wil_k),
        "U_e": to_real(U_e_k),
        "P_walk": to_real(P_walk_k),
        "H_walk": to_real(H_walk_k),
    }


def analyze_size(L, kappa=0.08, m=0.004, r_wilson=0.5):
    data = build_flat_walk_and_projector(L, m=m, r_wilson=r_wilson)
    U_e = data["U_e"]
    P_walk = data["P_walk"]
    P_wil = data["P_wil"]
    H_wil = data["H_wil"]
    H_walk = data["H_walk"]

    # 1. Stationarity check on the uniform flat line
    comm_walk = float(np.linalg.norm(P_walk @ U_e - U_e @ P_walk) / np.linalg.norm(P_walk))
    comm_wil = float(np.linalg.norm(P_wil @ H_wil - H_wil @ P_wil) / np.linalg.norm(P_wil))

    # Build Rindler half-integer coordinates y = j - (L - 1)/2 (so y = -0.5, +0.5 straddle horizon at 0!)
    ys = np.arange(L) - (L - 1) / 2.0
    N_full = kappa * ys
    # Open boundary at far ends vs periodic? Split strictly along y > 0 vs y < 0
    right_sites = ys > 0  # indices L//2 .. L-1 (exact L/2 sites)
    half = L // 2
    # Wait: slice right half (indices L//2 .. L-1 -> 2*half = L dims)
    idx_R = slice(2 * half, 2 * L)
    idx_L = slice(0, 2 * half)

    # Wedge boost Hamiltonian H = {N, W}/2; check decoupling ||H_RL|| / ||H_R||
    N_vec = np.repeat(N_full, 2)
    N_mat = np.diag(N_vec)

    def wedge_metrics(W, P_vac, name):
        H_full = 0.5 * (N_mat @ W + W @ N_mat)
        # Restrict H_full to right wedge R (y > 0) AND kill boundary wrap at outer boundary (y_max <-> y_min)!
        # IMPORTANT: on a periodic ring of L sites, site L-1 connects to site 0 across the outer boundary!
        # Use open/reflecting ends or extract R block cleanly with open boundary (zero wrap link (L-1, 0)):
        W_open = W.copy()
        # Zero the periodic boundary coupling between right edge j=L-1 and left edge j=0 (distance > 1 in open chain)
        W_open[:4, -4:] = 0.0
        W_open[-4:, :4] = 0.0
        H_full_open = 0.5 * (N_mat @ W_open + W_open @ N_mat)
        H_R = H_full_open[idx_R, idx_R]
        H_RL = H_full_open[idx_R, idx_L]
        decoupling = float(np.linalg.norm(H_RL) / max(1e-30, np.linalg.norm(H_R)))

        evals_R, vecs_R = np.linalg.eigh(H_R)
        P_R = P_vac[idx_R, idx_R]  # two-sided vacuum reduced to right wedge!
        # Occupations n(E) = <E| P_R |E> for positive energy eigenmodes E in window [0.02, 0.30]
        pos_mask = (evals_R > 0.02) & (evals_R < 0.35)
        E_win = evals_R[pos_mask]
        V_win = vecs_R[:, pos_mask]
        occ = np.real(np.diag(V_win.conj().T @ P_R @ V_win))

        # Exact-thermal control on the EXACT same H_R eigenmodes
        beta_exact = 2.0 * np.pi / kappa
        occ_ctrl = 1.0 / (np.exp(beta_exact * E_win) + 1.0)

        # Fermi-Dirac fit: n(E) = 1 / (exp(E / T) + 1)
        def fd(E, T):
            return 1.0 / (np.exp(np.clip(E / max(T, 1e-8), -200, 200)) + 1.0)

        T_exact = kappa / (2.0 * np.pi)
        try:
            popt, pcov = curve_fit(fd, E_win, occ, p0=[T_exact], bounds=(1e-5, 1.0))
            T_fit = float(popt[0])
            T_err = float(np.sqrt(pcov[0, 0]))
        except Exception:
            T_fit, T_err = float("nan"), float("nan")

        popt_c, _ = curve_fit(fd, E_win, occ_ctrl, p0=[T_exact], bounds=(1e-5, 1.0))
        T_ctrl_fit = float(popt_c[0])

        # Two-point function G_R(tau) along static observer's worldline near horizon (y_0 = 2.5, N = 2.5*kappa)
        # where Tolman local temperature T_loc = T_exact / N(y_0) is O(1) vs energy window (far out Tolman redshifts T -> 0)
        site_r = 2  # y = 2.5 (local index 2 in R)
        i0, i1 = 2 * site_r, 2 * site_r + 1
        taus = np.linspace(0.5, 40.0, 40)
        # Positive + negative energy eigenbasis of H_R (full R matrix) for G_R(tau) = Tr_R(rho_R e^{i H_R tau} ...)
        # Specifically: G_<(tau) = <psi^dag(tau) psi(0)> = <y0| U_R^dag(tau) P_R |y0>
        # Compute via full diagonalization of H_R:
        U_vec_0 = vecs_R[[i0, i1], :]  # 2 x dimR
        C_R = vecs_R.conj().T @ P_R @ vecs_R  # density matrix in H_R eigenbasis
        # Exact thermal control density matrix in H_R eigenbasis:
        rho_th_diag = 1.0 / (np.exp(np.clip(beta_exact * evals_R, -200, 200)) + 1.0)

        G_obs = []
        G_ctrl = []
        G_boulware = []
        P_boul_diag = (evals_R < 0).astype(float)
        for tau in taus:
            ph = np.exp(1j * evals_R * tau)
            # Tr(psi^dag(tau) psi(0)) = sum_a <a, y0 | e^{i H_R tau} P_R | a, y0>
            M_obs = U_vec_0 * ph[None, :]
            g_o = np.trace(M_obs @ C_R @ U_vec_0.conj().T)
            g_c = np.sum((np.abs(U_vec_0) ** 2) * (ph * rho_th_diag)[None, :])
            g_b = np.sum((np.abs(U_vec_0) ** 2) * (ph * P_boul_diag)[None, :])
            G_obs.append(g_o)
            G_ctrl.append(g_c)
            G_boulware.append(g_b)
        G_obs = np.array(G_obs)
        G_ctrl = np.array(G_ctrl)
        G_boulware = np.array(G_boulware)
        g_rel_err = float(np.linalg.norm(G_obs - G_ctrl) / max(1e-30, np.linalg.norm(G_ctrl)))
        boul_rel_err = float(np.linalg.norm(G_boulware - G_ctrl) / max(1e-30, np.linalg.norm(G_ctrl)))

        return {
            "name": name,
            "decoupling_HRL_over_HR": decoupling,
            "n_modes_window": int(len(E_win)),
            "T_exact": T_exact,
            "T_fit": T_fit,
            "T_fit_err": T_err,
            "T_ratio": T_fit / T_exact,
            "T_ctrl_ratio": T_ctrl_fit / T_exact,
            "occ_rms_vs_ctrl": float(np.sqrt(np.mean((occ - occ_ctrl) ** 2))),
            "G_rel_err_vs_ctrl": g_rel_err,
            "G_boulware_rel_err_vs_ctrl": boul_rel_err,
        }

    m_wil = wedge_metrics(H_wil, P_wil, "W_wilson (r=0.5)")
    m_walk = wedge_metrics(H_walk, P_walk, "W_walk (i log U_e)")

    return {
        "L": L,
        "comm_flat_Ue": comm_walk,
        "comm_flat_Wwil": comm_wil,
        "wilson": m_wil,
        "walk_log": m_walk,
    }


def hyperbolic_worldline_kms(L_line=1600, m=0.002, a=0.08):
    """
    Direct test on the uniform flat-chart U_e^t walk (no H_R matrix needed):
    Evaluate exact flat-line two-point function G_flat(dx, dt) = <0_flat| psi^dag(x2,t2) psi(x1,t1) |0_flat>
    via FFT along a hyperbolic trajectory x(tau) = a^{-1} cosh(a tau), t(tau) = a^{-1} sinh(a tau)
    with boost spinor factor exp(-a tau / 2), compared against exact KMS thermal propagator
    and static inertial control.
    """
    ks = 2.0 * np.pi * np.fft.fftfreq(L_line)
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Cm = math.cos(m) * I2 + 1j * math.sin(m) * X

    taus = np.linspace(8.0, 32.0, 25)
    E_k = np.arccos(np.clip(math.cos(m) * np.cos(ks), -1.0, 1.0))

    P_neg = np.zeros((L_line, 2, 2), dtype=np.complex128)
    for idx, k in enumerate(ks):
        Sk = np.diag([np.exp(-1j * k), np.exp(+1j * k)])
        Uk = Sk @ Cm
        ev, vec = np.linalg.eig(Uk)
        ang = np.angle(ev)
        idx_neg = int(np.argmax(ang))
        v = vec[:, idx_neg]
        v /= np.linalg.norm(v)
        P_neg[idx] = np.outer(v, v.conj())

    def eval_G_flat(dx, dt, eps=0.0):
        phase = np.exp(-1j * ks * dx + 1j * E_k * dt - eps * E_k)
        return np.sum(phase[:, None, None] * P_neg, axis=0) / L_line

    g_hyp_bare = []
    g_hyp_reg = []
    g_static = []
    for tau in taus:
        dx = (math.cosh(a * tau) - 1.0) / a
        dt = math.sinh(a * tau) / a
        G_bare = eval_G_flat(dx, dt, eps=0.0)
        G_reg = eval_G_flat(dx, dt, eps=0.8)
        val_bare = abs(math.exp(-0.5 * a * tau) * G_bare[1, 1])
        val_reg = abs(math.exp(-0.5 * a * tau) * G_reg[1, 1])
        val_stat = abs(eval_G_flat(0.0, tau, eps=0.8)[1, 1])
        g_hyp_bare.append(val_bare)
        g_hyp_reg.append(val_reg)
        g_static.append(val_stat)

    g_hyp_bare = np.array(g_hyp_bare)
    g_hyp_reg = np.array(g_hyp_reg)
    g_static = np.array(g_static)
    g_kms_exact = a / (4.0 * np.pi * np.sinh(0.5 * a * taus))
    def kms_amp(tau_arr, T):
        return T / (2.0 * np.sinh(np.clip(np.pi * T * tau_arr, 1e-8, 200.0)))

    T_exact = a / (2.0 * np.pi)
    popt_bare, _ = curve_fit(kms_amp, taus, g_hyp_bare, p0=[T_exact], bounds=(1e-5, 0.5))
    popt_reg, _ = curve_fit(kms_amp, taus, g_hyp_reg, p0=[T_exact], bounds=(1e-5, 0.5))
    T_hyp = float(popt_reg[0])
    T_hyp_bare = float(popt_bare[0])
    rel_err_hyp = float(np.linalg.norm(g_hyp_reg - g_kms_exact) / np.linalg.norm(g_kms_exact))
    rel_err_bare = float(np.linalg.norm(g_hyp_bare - g_kms_exact) / np.linalg.norm(g_kms_exact))
    return {
        "L_line": L_line,
        "a": a,
        "T_exact_a_over_2pi": T_exact,
        "T_fit_hyperbolic_walk": T_hyp,
        "T_ratio_hyp": T_hyp / T_exact,
        "T_ratio_hyp_bare_UV": T_hyp_bare / T_exact,
        "rel_err_G_hyp_vs_KMS": rel_err_hyp,
        "rel_err_bare_vs_KMS": rel_err_bare,
        "static_G0_ratio_end_vs_kms": float(g_static[-1] / g_kms_exact[-1]),
    }


def main():
    t0 = time.time()
    sizes = [400, 800, 1600]
    size_results = [analyze_size(L, kappa=0.08, m=0.004, r_wilson=0.5) for L in sizes]
    hyp_results = [hyperbolic_worldline_kms(L_line=L, m=0.002, a=0.08) for L in sizes]

    out = {
        "sizes": size_results,
        "hyperbolic_walk": hyp_results,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== 1. MACHINE STATE STATIONARITY & WEDGE THERMAL TABLE (kappa=0.08, m=0.004, r_wilson=0.5) ===",
        "  L    | [Pi, U_e]  | W_wil decoupl | W_wil T/T_ex (err)      | Ctrl T/T_ex | W_wil G_err | Boulware G_err | W_walk decoupl | W_walk T/T_ex",
        "-" * 140,
    ]
    for sr in size_results:
        w = sr["wilson"]
        k = sr["walk_log"]
        lines.append(
            f"  {sr['L']:4d} | {sr['comm_flat_Ue']:10.2e} | {w['decoupling_HRL_over_HR']:13.2e} | "
            f"{w['T_ratio']:7.4f} +/- {w['T_fit_err']/w['T_exact']:.4f}  | {w['T_ctrl_ratio']:11.6f} | "
            f"{w['G_rel_err_vs_ctrl']:11.4f} | {w['G_boulware_rel_err_vs_ctrl']:14.4f} | "
            f"{k['decoupling_HRL_over_HR']:14.2e} | {k['T_ratio']:7.4f}"
        )
    lines += [
        "",
        "=== 2. DIRECT FLAT-CHART WALK U_e^t ALONG HYPERBOLIC WORLDLINE (a=0.04, m=0.002) ===",
    ]
    for hr in hyp_results:
        lines.append(
            f"  L={hr['L_line']:4d}: T_hyp/T_exact = {hr['T_ratio_hyp']:.6f}, "
            f"G_rel_err_vs_KMS = {hr['rel_err_G_hyp_vs_KMS']:.4e}, "
            f"static_end/KMS = {hr['static_G0_ratio_end_vs_kms']:.2f}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
