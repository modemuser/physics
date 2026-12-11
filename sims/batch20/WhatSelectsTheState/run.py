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

def test_invariance(L_half=150, kappa=0.08, m=0.0):
    L = 2 * L_half
    y = np.arange(L) - L_half + 0.5
    N_prof = kappa * y
    N_diag = np.repeat(N_prof, 2)
    W = build_W_local(L, m)
    H_full = 0.5 * (N_diag[:, None] * W + W * N_diag[None, :])
    H_full = 0.5 * (H_full + H_full.conj().T)

    # 1. Static one-sided Boulware projector P_B (fill E_R < 0 on R, E_L > 0 on L, or E < 0 of H_full)
    # Wait: on L, N < 0, so positive time evolution exp(-i H_R t) on R vs exp(+i H_L t) on L.
    # Either way, any spectral projector built from H_R and H_L eigenstates commutes with H_full!
    evals_H, evecs_H = np.linalg.eigh(H_full)
    P_B_full = evecs_H[:, evals_H < 0.0] @ evecs_H[:, evals_H < 0.0].conj().T
    comm_B = np.linalg.norm(P_B_full @ H_full - H_full @ P_B_full) / np.linalg.norm(H_full)

    # Also wedge-split Boulware: H_R < 0 on R, H_L < 0 (or > 0) on L
    idx_R = slice(2 * L_half, 2 * L)
    idx_L = slice(0, 2 * L_half)
    eR, vR = np.linalg.eigh(H_full[idx_R, idx_R])
    eL, vL = np.linalg.eigh(H_full[idx_L, idx_L])
    P_B_wedge = np.zeros((2 * L, 2 * L), dtype=complex)
    P_B_wedge[idx_R, idx_R] = vR[:, eR < 0.0] @ vR[:, eR < 0.0].conj().T
    P_B_wedge[idx_L, idx_L] = vL[:, eL > 0.0] @ vL[:, eL > 0.0].conj().T
    comm_B_wedge = np.linalg.norm(P_B_wedge @ H_full - H_full @ P_B_wedge) / np.linalg.norm(H_full)

    # 2. Parallel-view vacuum projector P_W (negative frequency of W)
    evals_W, evecs_W = np.linalg.eigh(W)
    P_W = evecs_W[:, evals_W < 0.0] @ evecs_W[:, evals_W < 0.0].conj().T
    comm_W_full = np.linalg.norm(P_W @ H_full - H_full @ P_W) / np.linalg.norm(H_full)

    # Interior-window commutator of P_W with H_full (excluding UV doubler & box edges):
    # Check low-k modes |k| < pi/4 in interior |y| < L_half/2
    win_int = np.abs(y) < 0.4 * L_half
    mask_int = np.repeat(win_int, 2)
    low_k_mask = (evals_W < 0.0) & (np.abs(evals_W) < 0.4)
    comm_mat = P_W @ H_full - H_full @ P_W
    comm_W_int = np.linalg.norm(comm_mat[np.ix_(mask_int, mask_int)]) / np.linalg.norm(H_full[np.ix_(mask_int, mask_int)])

    # Check boost evolution of reduced density matrix rho_R(t) = Pi_R e^{-i H t} P_W e^{+i H t} Pi_R
    # on a low-E Rindler mode |phi_E^R>
    pos_R = np.where((eR > 0.02 * kappa) & (eR < 2.0 * kappa))[0]
    phi_E = np.zeros((2 * L, len(pos_R)), dtype=complex)
    phi_E[idx_R, :] = vR[:, pos_R]
    # Since H_full commutes with Pi_R (H_RL = 0!), e^{i H_full t} |phi_E^R> = e^{i E t} |phi_E^R>
    # So <phi_E^R | e^{-i H t} P_W e^{i H t} | phi_E^R> = <phi_E^R | P_W | phi_E^R> IDENTICALLY!
    # Wait: check off-diagonal <phi_E1 | P_W | phi_E2> vs t!
    # Under t -> t + dt, <phi_E1 | rho_W(t) | phi_E2> picks up e^{i(E1-E2)t} <phi_E1|P_W|phi_E2>!
    C_W = phi_E.conj().T @ P_W @ phi_E
    diag_W = np.diag(np.diag(C_W))
    offdiag_W = np.linalg.norm(C_W - diag_W) / max(1e-30, np.linalg.norm(diag_W))

    C_B = phi_E.conj().T @ P_B_wedge @ phi_E
    offdiag_B = np.linalg.norm(C_B - np.diag(np.diag(C_B)))

    # 3. Expectation value of H_full in |0_W> vs |0_B>:
    # <0_W | H_full | 0_W> = Tr(P_W H_full) vs Tr(P_B_full H_full)
    E_H_in_W = float(np.real(np.trace(P_W @ H_full)))
    E_H_in_B_wedge = float(np.real(np.trace(P_B_wedge @ H_full)))
    E_W_in_W = float(np.real(np.trace(P_W @ W)))
    E_W_in_B_wedge = float(np.real(np.trace(P_B_wedge @ W)))

    return {
        "m": m, "L": L, "kappa": kappa,
        "comm_B_full": float(comm_B),
        "comm_B_wedge": float(comm_B_wedge),
        "comm_W_full": float(comm_W_full),
        "comm_W_int": float(comm_W_int),
        "offdiag_W_lowE": float(offdiag_W),
        "offdiag_B_lowE": float(offdiag_B),
        "E_H_in_W": E_H_in_W,
        "E_H_in_B_wedge": E_H_in_B_wedge,
        "E_W_in_W": E_W_in_W,
        "E_W_in_B_wedge": E_W_in_B_wedge,
    }

res0 = test_invariance(L_half=150, kappa=0.08, m=0.0)
resm = test_invariance(L_half=150, kappa=0.08, m=0.002)

lines = [
    "=== S2: WhatSelectsTheState ===",
    "1. Symmetry / t-invariance under H_full = {N(y), W_loc}/2 (N(-y) = -N(y)):",
]
for r in [res0, resm]:
    lines.append(f"\n  [m={r['m']}, L={r['L']}, kappa={r['kappa']}]")
    lines.append(f"    ||[P_B_wedge, H_full]|| / ||H_full|| = {r['comm_B_wedge']:.3e}  (EXACT t-invariance!)")
    lines.append(f"    ||[P_W, H_full]|| / ||H_full||       = {r['comm_W_full']:.3e}  (broken on lattice by UV/edges)")
    lines.append(f"    ||[P_W, H_full]_int|| / ||H_int||    = {r['comm_W_int']:.3e}")
    lines.append(f"    Low-E Rindler off-diag ratio in |0_W>: {r['offdiag_W_lowE']:.3e} (time-dep drift in rho_R(t))")
    lines.append(f"    Low-E Rindler off-diag norm in  |0_B>: {r['offdiag_B_lowE']:.3e} (identically zero)")
    lines.append(f"    <W> in |0_W> = {r['E_W_in_W']:.4f}  vs  <W> in |0_B_wedge> = {r['E_W_in_B_wedge']:.4f}  (|0_W> minimizes W!)")
    lines.append(f"    <H_full> in |0_W> = {r['E_H_in_W']:.4f}  vs  <H_full> in |0_B_wedge> = {r['E_H_in_B_wedge']:.4f}")

lines.append("\n2. Continuum analysis across charts:")
lines.append("  - Flat Minkowski / parallel chart (t_M, x_M): W = -i sigma_z d/dx_M - m sigma_x is EXACTLY translation-invariant.")
lines.append("  - Tortoise coordinate x* = -t(phi): (-i sigma_z d/dx* - m N(x*) sigma_x) is translation-invariant ONLY at m=0.")
lines.append("  - Chart height phi: dt/dphi = 8M / (1 - e^{-4phi})^2 breaks translation invariance except as phi -> +inf.")
lines.append("\nVERDICT: t-translation invariance on both sides + CRY-857 ('one i for all walkers') do NOT uniquely")
lines.append("select |0_W>: |0_B> is EXACTLY invariant under H_full (even at finite lattice L and m != 0), whereas")
lines.append("|0_W> is only asymptotically/low-E boost-invariant at m=0. What selects |0_W> is the extra choice:")
lines.append("'the state is the lowest-frequency (ground) state of the uniform parallel-view generator W, not of H_R'.")

out = "\n".join(lines) + "\n"
with open("sims/batch20/WhatSelectsTheState/out.txt", "w") as f:
    f.write(out)
with open("sims/batch20/WhatSelectsTheState/results.json", "w") as f:
    json.dump([res0, resm], f, indent=2)
print(out)
