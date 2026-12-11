import sys
sys.dont_write_bytecode = True
import json
import math
import numpy as np

def build_W_run1889(N_sites, m):
    """Exact generator W of run 1889's 1D walk U_e = exp(-i W) on a chain of N_sites."""
    ks = 2.0 * math.pi * np.fft.fftfreq(N_sites)
    blocks_k = np.zeros((N_sites, 2, 2), dtype=complex)
    for idx, k in enumerate(ks):
        cw = max(-1.0, min(1.0, math.cos(m) * math.cos(k)))
        w = math.acos(cw)
        if w < 1e-12:
            blocks_k[idx] = np.array([[k, -m], [-m, -k]], dtype=complex)
        else:
            U = np.array([
                [np.exp(-1j * k) * math.cos(m), 1j * np.exp(-1j * k) * math.sin(m)],
                [1j * np.exp(1j * k) * math.sin(m), np.exp(1j * k) * math.cos(m)]
            ], dtype=complex)
            blocks_k[idx] = (w / math.sin(w)) * 0.5j * (U - U.conj().T)
    W_blocks = np.fft.ifft(blocks_k, axis=0)
    W_mat = np.zeros((2 * N_sites, 2 * N_sites), dtype=complex)
    idx = np.arange(N_sites)
    diff = (idx[:, None] - idx[None, :]) % N_sites
    for a in range(2):
        for b in range(2):
            W_mat[a::2, b::2] = W_blocks[diff, a, b]
    return 0.5 * (W_mat + W_mat.conj().T)

def build_W_local(N_sites, m):
    """Nearest-neighbor lattice Dirac generator W_loc = sin(k) sigma_z - m sigma_x."""
    W_mat = np.zeros((2 * N_sites, 2 * N_sites), dtype=complex)
    for x in range(N_sites):
        W_mat[2*x, 2*x + 1] = -m
        W_mat[2*x + 1, 2*x] = -m
        if x + 1 < N_sites:
            W_mat[2*x, 2*(x+1)] = -0.5j
            W_mat[2*(x+1), 2*x] = +0.5j
            W_mat[2*x + 1, 2*(x+1) + 1] = +0.5j
            W_mat[2*(x+1) + 1, 2*x + 1] = -0.5j
    return W_mat

def run_test(label, L_half=300, kappa=0.08, m=0.002, use_run1889_W=False, curved=False):
    L = 2 * L_half
    y = np.arange(L) - L_half + 0.5
    if not curved:
        N_prof = kappa * y
    else:
        M_bh = 1.0 / (4.0 * kappa)
        N_prof = np.zeros(L)
        for j in range(L):
            s_val = abs(y[j])
            lo, hi = 1e-4, 30.0
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                s_mid = M_bh / math.sinh(2.0 * mid) - M_bh * math.log(math.tanh(mid))
                if s_mid > s_val:
                    lo = mid
                else:
                    hi = mid
            phi_val = 0.5 * (lo + hi)
            N_abs = math.exp(-2.0 * phi_val)
            N_prof[j] = N_abs if y[j] > 0 else -N_abs

    W = build_W_run1889(L, m) if use_run1889_W else build_W_local(L, m)

    N_diag = np.repeat(N_prof, 2)
    H_full = 0.5 * (N_diag[:, None] * W + W * N_diag[None, :])
    H_full = 0.5 * (H_full + H_full.conj().T)

    idx_R = slice(2 * L_half, 2 * L)
    H_R = H_full[idx_R, idx_R]
    evals_R, evecs_R = np.linalg.eigh(H_R)

    evals_W, evecs_W = np.linalg.eigh(W)
    mask_minus = evals_W < 0.0
    P_minus_W = evecs_W[:, mask_minus] @ evecs_W[:, mask_minus].conj().T

    # 1. Part (b): stationary mode amplitude & logarithmic phase check on y in [4, 40]
    pos_idx = np.where((evals_R > 0.02 * kappa) & (evals_R < 2.0 * kappa))[0]
    mode_checks = []
    y_R = y[L_half:]
    w_mask = (y_R >= 4.0) & (y_R <= min(40.0, L_half / 3.0))
    for k_i in pos_idx[:5]:
        psi = evecs_R[:, k_i]
        dens = np.abs(psi[0::2])**2 + np.abs(psi[1::2])**2
        slope_amp = float(np.polyfit(np.log(y_R[w_mask]), np.log(dens[w_mask] + 1e-30), 1)[0])
        c0_norm = np.sum(np.abs(psi[0::2][w_mask])**2)
        c1_norm = np.sum(np.abs(psi[1::2][w_mask])**2)
        comp = psi[0::2] if c0_norm >= c1_norm else psi[1::2]
        phs = np.unwrap(np.angle(comp[w_mask]))
        slope_phs = float(np.polyfit(np.log(y_R[w_mask]), phs, 1)[0])
        pred_phs = float(evals_R[k_i] / kappa)
        mode_checks.append((float(evals_R[k_i]), slope_amp, slope_phs, pred_phs))

    # 2. Part (c): right-wedge occupations n_W(E) vs Fermi-Dirac at T = kappa/(2 pi)
    beta = 2.0 * math.pi / kappa
    T_exact = kappa / (2.0 * math.pi)
    V_R_pad = np.zeros((2 * L, len(evals_R)), dtype=complex)
    V_R_pad[idx_R, :] = evecs_R
    M_ov = P_minus_W @ V_R_pad
    n_W_all = np.real(np.sum(V_R_pad.conj() * M_ov, axis=0))

    occ_rows = []
    valid_x, valid_y = [], []
    for i, E in enumerate(evals_R):
        if 0.02 * T_exact <= E <= 6.0 * T_exact:
            n_fd = 1.0 / (math.exp(beta * E) + 1.0)
            nw = float(n_W_all[i])
            occ_rows.append((float(E), float(E / T_exact), nw, float(n_fd), float(nw - n_fd)))
            if 0.02 < nw < 0.48:
                valid_x.append(float(E))
                valid_y.append(math.log(1.0 / nw - 1.0))

    T_fit = float('nan')
    T_rel_err = float('nan')
    if len(valid_x) >= 3:
        beta_fit = float(np.polyfit(valid_x, valid_y, 1)[0])
        T_fit = 1.0 / beta_fit
        T_rel_err = (T_fit - T_exact) / T_exact

    # 3. Part (c): Low-energy KMS check (|E| <= 8*T) at y0 = 10.5 (site j = L_half + 10)
    dens_R_j0 = np.abs(evecs_R[2 * 10, :])**2 + np.abs(evecs_R[2 * 10 + 1, :])**2
    win = np.abs(evals_R) <= 8.0 * T_exact
    win_pos = (evals_R > 0) & win
    win_neg = (evals_R < 0) & win

    kms_rows = []
    for frac in [0.2, 0.4, 0.5, 0.6, 0.8]:
        tau = frac * beta
        gw_p = float(np.sum(dens_R_j0[win] * (1.0 - n_W_all[win]) * np.exp(-tau * evals_R[win])))
        gw_m = float(np.sum(dens_R_j0[win] * n_W_all[win] * np.exp(-(tau - beta) * evals_R[win])))
        gb_p = float(np.sum(dens_R_j0[win_pos] * np.exp(-tau * evals_R[win_pos])))
        gb_m = float(np.sum(dens_R_j0[win_neg] * np.exp(-(tau - beta) * evals_R[win_neg])))
        rel_w = abs(gw_p - gw_m) / max(1e-30, abs(gw_p))
        rel_b = abs(gb_p - gb_m) / max(1e-30, abs(gb_p))
        kms_rows.append((frac, gw_p, gw_m, rel_w, gb_p, gb_m, rel_b))

    H_RL = H_full[idx_R, :2*L_half]
    decoupling_norm = float(np.linalg.norm(H_RL) / np.linalg.norm(H_R))

    low_mask = (evals_R > 0.02 * T_exact) & (evals_R < 6.0 * T_exact)
    V_low = V_R_pad[:, low_mask]
    C_low = V_low.conj().T @ P_minus_W @ V_low
    diag_C = np.diag(np.diag(C_low))
    offdiag_ratio = float(np.linalg.norm(C_low - diag_C) / max(1e-30, np.linalg.norm(diag_C)))

    return {
        "label": label,
        "L": L,
        "kappa": kappa,
        "m": m,
        "T_exact": T_exact,
        "T_fit": T_fit,
        "T_rel_err": T_rel_err,
        "n_fit_modes": len(valid_x),
        "mode_checks": mode_checks,
        "occ_rows": occ_rows,
        "kms_rows": kms_rows,
        "decoupling_norm": decoupling_norm,
        "offdiag_ratio": offdiag_ratio,
    }

runs = [
    run_test("local_rindler_L600_k0.08_m0.002", L_half=300, kappa=0.08, m=0.002, use_run1889_W=False, curved=False),
    run_test("local_curved_two_rules_L600_k0.02_m0.002", L_half=300, kappa=0.02, m=0.002, use_run1889_W=False, curved=True),
    run_test("run1889W_rindler_L600_k0.08_m0.002", L_half=300, kappa=0.08, m=0.002, use_run1889_W=True, curved=False),
]

lines = ["=== T4: WhatTheObserverSees (lattice modes and vacua) ==="]
for r in runs:
    lines.append(f"\n--- {r['label']} (L={r['L']}, kappa={r['kappa']}, m={r['m']}, T_exact={r['T_exact']:.6f}) ---")
    lines.append(f"  wedge decoupling ||H_RL||/||H_R|| = {r['decoupling_norm']:.3e}")
    lines.append(f"  low-E occupation off-diag ratio   = {r['offdiag_ratio']:.3e}")
    lines.append("  Part (b) near-limit modes (E, amp_slope [pred -1.0], |phase_slope|, pred E/kappa):")
    for E, sa, sp_v, pp in r['mode_checks']:
        lines.append(f"    E={E:.5f}: amp_slope={sa:+.3f}, |phase_slope|={abs(sp_v):.3f} (pred {pp:.3f})")
    lines.append(f"  Part (c) Fermi-Dirac fit ({r['n_fit_modes']} modes): T_fit = {r['T_fit']:.6f} (rel err vs kappa/(2pi): {r['T_rel_err']:+.3%})")
    lines.append("  Sample E, E/T, n_W(E), n_FD(E), diff:")
    for E, ET, nw, nfd, diff in r['occ_rows'][:10]:
        lines.append(f"    E={E:.5f} (E/T={ET:5.2f}): n_W={nw:.6f}, n_FD={nfd:.6f}, diff={diff:+.2e}")
    lines.append("  Low-E KMS check (|E|<=8T) at y0=10.5 (tau/beta, G_W>, G_W<, rel_W | G_B>, G_B<, rel_B):")
    for frac, gwp, gwm, rw, gbp, gbm, rb in r['kms_rows']:
        lines.append(f"    tau/beta={frac:.1f}: G_W>={gwp:.6e}, G_W<={gwm:.6e} (rel={rw:.2e}) | G_B>={gbp:.3e}, G_B<={gbm:.3e} (rel={rb:.2e})")

out = "\n".join(lines) + "\n"
with open("sims/batch19/WhatTheObserverSees/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/WhatTheObserverSees/results.json", "w") as f:
    json.dump(runs, f, indent=2)
print(out)
