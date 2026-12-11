import sys
sys.dont_write_bytecode = True
import math
import json
import numpy as np

def build_W_local(N_sites, m):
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

def build_W_wilson(N_sites, m, r_w=0.5):
    W_mat = np.zeros((2 * N_sites, 2 * N_sites), dtype=complex)
    for x in range(N_sites):
        W_mat[2*x, 2*x + 1] = -(m + r_w)
        W_mat[2*x + 1, 2*x] = -(m + r_w)
        if x + 1 < N_sites:
            W_mat[2*x, 2*(x+1)] = -0.5j
            W_mat[2*(x+1), 2*x] = +0.5j
            W_mat[2*x + 1, 2*(x+1) + 1] = +0.5j
            W_mat[2*(x+1) + 1, 2*x + 1] = -0.5j
            W_mat[2*x, 2*(x+1) + 1] = +0.5 * r_w
            W_mat[2*(x+1) + 1, 2*x] = +0.5 * r_w
            W_mat[2*x + 1, 2*(x+1)] = +0.5 * r_w
            W_mat[2*(x+1), 2*x + 1] = +0.5 * r_w
    return W_mat

def eval_case(label, L_half, kappa, m=0.0, gen="local", r_w=0.5, B_whole=None):
    L = 2 * L_half
    y = np.arange(L) - L_half + 0.5
    if B_whole is None:
        N_prof = kappa * y
    else:
        N_prof = np.zeros(L)
        for j in range(L):
            k_abs = abs(y[j]) + 0.5
            nval = 1.0 if k_abs >= B_whole else k_abs / (B_whole - k_abs)
            N_prof[j] = nval if y[j] > 0 else -nval
        kappa = 1.0 / B_whole

    W = build_W_local(L, m) if gen == "local" else build_W_wilson(L, m, r_w=r_w)
    N_diag = np.repeat(N_prof, 2)
    H_full = 0.5 * (N_diag[:, None] * W + W * N_diag[None, :])
    H_full = 0.5 * (H_full + H_full.conj().T)

    idx_R = slice(2 * L_half, 2 * L)
    H_R = H_full[idx_R, idx_R]
    evals_R, evecs_R = np.linalg.eigh(H_R)
    evals_W, evecs_W = np.linalg.eigh(W)
    P_minus_W = evecs_W[:, evals_W < 0.0] @ evecs_W[:, evals_W < 0.0].conj().T

    V_R_pad = np.zeros((2 * L, len(evals_R)), dtype=complex)
    V_R_pad[idx_R, :] = evecs_R
    n_W_all = np.real(np.sum(V_R_pad.conj() * (P_minus_W @ V_R_pad), axis=0))

    beta = 2.0 * math.pi / kappa
    T_exact = kappa / (2.0 * math.pi)

    errs = []
    valid_x, valid_y = [], []
    mode_list = []
    for i, E in enumerate(evals_R):
        if 0.05 * T_exact <= E <= 6.0 * T_exact:
            n_fd = 1.0 / (math.exp(beta * E) + 1.0)
            nw = float(n_W_all[i])
            errs.append(abs(nw - n_fd))
            mode_list.append((float(E / T_exact), nw, float(n_fd), float(nw - n_fd)))
            if 0.01 < nw < 0.49:
                valid_x.append(float(E))
                valid_y.append(math.log(1.0 / nw - 1.0))

    T_fit = float('nan')
    T_rel = float('nan')
    if len(valid_x) >= 2:
        T_fit = 1.0 / float(np.polyfit(valid_x, valid_y, 1)[0])
        T_rel = (T_fit - T_exact) / T_exact

    rms_err = float(np.sqrt(np.mean(np.array(errs)**2))) if errs else float('nan')
    max_err = float(np.max(errs)) if errs else float('nan')

    dens_R_j0 = np.abs(evecs_R[2 * 10, :])**2 + np.abs(evecs_R[2 * 10 + 1, :])**2
    win = np.abs(evals_R) <= 8.0 * T_exact
    tau = 0.25 * beta
    gw_p = float(np.sum(dens_R_j0[win] * (1.0 - n_W_all[win]) * np.exp(-tau * evals_R[win])))
    gw_m = float(np.sum(dens_R_j0[win] * n_W_all[win] * np.exp(-(tau - beta) * evals_R[win])))
    kms_rel = abs(gw_p - gw_m) / max(1e-30, abs(gw_p))

    return {
        "label": label, "L": L, "kappa": kappa, "m": m, "gen": gen, "B_whole": B_whole,
        "T_exact": T_exact, "T_fit": T_fit, "T_rel": T_rel,
        "n_modes": len(errs), "n_fit": len(valid_x), "rms_occ_err": rms_err,
        "max_occ_err": max_err, "kms_rel_0.25": kms_rel, "mode_list": mode_list[:8]
    }

cases = []
for Lh in [100, 200, 300, 400, 500]:
    cases.append(eval_case(f"local_L{2*Lh}_k0.08", Lh, 0.08, m=0.0, gen="local"))
for Lh in [100, 200, 300, 400, 500]:
    cases.append(eval_case(f"wilson_L{2*Lh}_k0.08", Lh, 0.08, m=0.0, gen="wilson", r_w=0.5))
for m_val in [0.0, 0.002, 0.01, 0.04]:
    cases.append(eval_case(f"wilson_L600_k0.08_m{m_val}", 300, 0.08, m=m_val, gen="wilson", r_w=0.5))
for Bw, Lh in [(30, 150), (100, 200), (300, 300)]:
    cases.append(eval_case(f"whole_B{Bw}", Lh, 1.0/Bw, m=0.0, gen="wilson", r_w=0.5, B_whole=Bw))

lines = ["=== S3 (refined): ConvergenceOfTheThermalTest ===",
         f"{'label':<26} {'L':>4} {'kappa':>7} {'n_fit':>5} {'T_exact':>9} {'T_fit':>9} {'T_err':>8} {'RMS_occ':>9} {'Max_occ':>9} {'KMS_0.25':>9}"]
for r in cases:
    lines.append(
        f"{r['label']:<26} {r['L']:>4} {r['kappa']:>7.4f} {r['n_fit']:>5} {r['T_exact']:>9.5f} {r['T_fit']:>9.5f} "
        f"{r['T_rel']:>+8.2%} {r['rms_occ_err']:>9.2e} {r['max_occ_err']:>9.2e} {r['kms_rel_0.25']:>9.2e}"
    )

lines.append("\n--- Mode-by-mode check for wilson_L1000_k0.08 vs local_L1000_k0.08 ---")
for r in [cases[4], cases[9]]:
    lines.append(f"  {r['label']}:")
    for et, nw, nfd, diff in r["mode_list"]:
        lines.append(f"    E/T={et:5.3f}: n_W={nw:.6f}, n_FD={nfd:.6f}, diff={diff:+.2e}")

lines.append("\n--- Mode-by-mode check for whole_B30 and whole_B300 (kappa_eff = 1/B) ---")
for r in [cases[-3], cases[-1]]:
    lines.append(f"  {r['label']} (kappa_eff={r['kappa']:.5f}):")
    for et, nw, nfd, diff in r["mode_list"]:
        lines.append(f"    E/T={et:5.3f}: n_W={nw:.6f}, n_FD={nfd:.6f}, diff={diff:+.2e}")

out = "\n".join(lines) + "\n"
with open("sims/batch20/ConvergenceOfTheThermalTest/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/ConvergenceOfTheThermalTest/results.json", "w") as f:
    json.dump(cases, f, indent=2)
print(out)
