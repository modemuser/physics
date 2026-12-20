"""run2250: controlled-knob annealing on 1s and 2s predicting 2p, 3d, and helium frozen (Step 5).

Fits 4 explicit knobs (g, eps, s_r, sigma) ONLY on hydrogen 1s and 2s radial profiles and E_2s/E_1s = 1/4,
freezes all settings, and predicts hydrogen 2p, 3d, and helium 1s^2 (Hartree, Z = 2) out of sample
across three holon graph topologies:
  - Model A: 3D v_C4-projected A4 5-fold quasicrystal (connected by A4 root edges)
  - Model B: 3D Pi5-projected A3 holon lattice (Step 2 T=0 slice, connected by A3 space steps)
  - Model C: 2D A4 5-fold quasicrystal on V_{5,1} (dimensionality control)
"""
from __future__ import annotations

import json
import math
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
import scipy.optimize as opt
import scipy.sparse as sp_sparse
import scipy.sparse.csgraph as csgraph
import scipy.sparse.linalg as spla
import sympy as sp
from physics import e8, tick


def cholesky_upper(G: np.ndarray) -> np.ndarray:
    return np.linalg.cholesky(G).T


def enumerate_shifted_A4(U: np.ndarray, shift: np.ndarray, r_max: float) -> np.ndarray:
    r2 = r_max * r_max + 1e-12
    pts = []
    u33 = U[3, 3]
    for n3 in range(math.ceil(-r_max / u33 - shift[3] - 1e-12), math.floor(r_max / u33 - shift[3] + 1e-12) + 1):
        c3 = n3 + shift[3]
        z3 = u33 * c3
        rem3 = max(r2 - z3 * z3, 0.0)
        s3 = math.sqrt(rem3)
        off2, u22 = U[2, 3] * c3, U[2, 2]
        for n2 in range(math.ceil((-s3 - off2) / u22 - shift[2] - 1e-12), math.floor((s3 - off2) / u22 - shift[2] + 1e-12) + 1):
            c2 = n2 + shift[2]
            z2 = off2 + u22 * c2
            rem2 = max(rem3 - z2 * z2, 0.0)
            s2 = math.sqrt(rem2)
            off1, u11 = U[1, 2] * c2 + U[1, 3] * c3, U[1, 1]
            for n1 in range(math.ceil((-s2 - off1) / u11 - shift[1] - 1e-12), math.floor((s2 - off1) / u11 - shift[1] + 1e-12) + 1):
                c1 = n1 + shift[1]
                z1 = off1 + u11 * c1
                rem1 = max(rem2 - z1 * z1, 0.0)
                s1 = math.sqrt(rem1)
                off0, u00 = U[0, 1] * c1 + U[0, 2] * c2 + U[0, 3] * c3, U[0, 0]
                for n0 in range(math.ceil((-s1 - off0) / u00 - shift[0] - 1e-12), math.floor((s1 - off0) / u00 - shift[0] + 1e-12) + 1):
                    pts.append((n0, n1, n2, n3))
    return np.array(pts, dtype=np.int64) if pts else np.zeros((0, 4), dtype=np.int64)


def build_models():
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)
    BDAY = np.array(tick.day_vector(), dtype=np.int64)

    Cs = sp.Matrix(C8.tolist())
    Ws = sp.Matrix(WT.tolist())
    col = lambda v: sp.Matrix([int(t) for t in v])
    sip = lambda u, v: (u.T * Cs * v)[0, 0]

    POW = [sp.eye(8)]
    for _ in range(30):
        POW.append(Ws * POW[-1])
    P5 = sum((sp.Rational(4 if t % 5 == 0 else -1, 30) * POW[t] for t in range(30)), sp.zeros(8, 8))
    K = (2 * (Ws + POW[29]) + sp.eye(8)) * P5
    s5 = sp.sqrt(5)
    P51 = sp.Rational(1, 2) * (P5 + K / s5)
    P52 = sp.Rational(1, 2) * (P5 - K / s5)

    def find_A4(ri):
        for a in ri:
            for b_ in [x for x in ri if PR[a, x] == -1]:
                for c_ in [x for x in ri if PR[a, x] == 0 and PR[b_, x] == -1]:
                    for d_ in [x for x in ri if PR[a, x] == 0 and PR[b_, x] == 0 and PR[c_, x] == -1]:
                        return [a, b_, c_, d_]
        raise RuntimeError("No A4")

    movers = [i for i in range(240) if P5 * col(R[i]) == col(R[i])]
    B_A4 = sp.Matrix.hstack(*[col(R[i]) for i in find_A4(movers)])
    G_A4 = B_A4.T * Cs * B_A4

    b = col(BDAY)
    C4 = sp.Matrix(tick.turn_of_four().tolist())
    vC4_mat = sp.Matrix.vstack(*[(b.T * Cs * (C4 ** j)) for j in range(4)])
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_vC4_np = np.array(((S2.T / 2) * vC4_mat).evalf(50).tolist(), dtype=np.float64)

    C8_np = C8.astype(np.float64)
    W_np = WT.astype(np.float64)
    P51_np = np.array(P51.evalf(50).tolist(), dtype=np.float64)
    P52_np = np.array(P52.evalf(50).tolist(), dtype=np.float64)
    B_A4_np = np.array(B_A4.tolist(), dtype=np.float64)
    G_A4_np = np.array(G_A4.tolist(), dtype=np.float64)
    norm_e8 = lambda v: v / math.sqrt(float(v @ C8_np @ v))

    m0 = B_A4_np[:, 0]
    e1 = norm_e8(P51_np @ m0)
    e2 = norm_e8((W_np @ e1) - float((W_np @ e1) @ C8_np @ e1) * e1)
    f1 = norm_e8(P52_np @ m0)
    f2 = norm_e8((W_np @ f1) - float((W_np @ f1) @ C8_np @ f1) * f1)
    M51 = np.vstack([e1 @ C8_np @ B_A4_np, e2 @ C8_np @ B_A4_np])
    M52 = np.vstack([f1 @ C8_np @ B_A4_np, f2 @ C8_np @ B_A4_np])

    # ---- Model A & C: pure A4 5-fold quasicrystal (|x_52| <= 1.2, |x_51| <= 7.0) ----
    U_A4 = cholesky_upper(G_A4_np)
    R_scr, R_2 = 7.0, 1.2
    z_ints = enumerate_shifted_A4(U_A4, np.zeros(4), math.sqrt(R_scr ** 2 + R_2 ** 2))
    z_51 = z_ints @ M51.T
    z_52 = z_ints @ M52.T
    mask_qc = (np.sum(z_51 ** 2, axis=1) <= R_scr ** 2 + 1e-12) & (np.sum(z_52 ** 2, axis=1) <= R_2 ** 2 + 1e-12)
    qc_ints = z_ints[mask_qc]
    # Root edges in A4: (c_i - c_j)^T G_A4 (c_i - c_j) == 2
    diff_c = qc_ints[:, None, :] - qc_ints[None, :, :]
    d2_a4 = np.einsum("ijk,kl,ijl->ij", diff_c, G_A4_np, diff_c)
    adj_qc = (np.abs(d2_a4 - 2.0) < 1e-6).astype(np.float64)
    n_comp, labels_cc = csgraph.connected_components(adj_qc, directed=False)
    # Keep largest component containing origin
    orig_idx = int(np.where(np.all(qc_ints == 0, axis=1))[0][0])
    keep_cc = (labels_cc == labels_cc[orig_idx])
    qc_ints_cc = qc_ints[keep_cc]
    adj_qc_cc = adj_qc[np.ix_(keep_cc, keep_cc)]
    pos_A = (qc_ints_cc @ B_A4_np.T) @ Sp_vC4_np.T
    pos_C = qc_ints_cc @ M51.T

    # ---- Model B: Step 2 3D A3 holon lattice (T = 0 in M, connected by 12 A3 steps) ----
    S2_np = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.float64)
    pts_M = []
    for x0 in range(-6, 7):
        for x1 in range(-6, 7):
            for x2 in range(-6, 7):
                x3 = -(x0 + x1 + x2)
                if abs(x3) <= 6:
                    r3 = 0.5 * (S2_np.T @ np.array([x0, x1, x2, x3], dtype=np.float64))
                    if float(np.dot(r3, r3)) <= 36.0 + 1e-9:
                        pts_M.append((x0, x1, x2, x3))
    pts_M = np.array(pts_M, dtype=np.int64)
    pos_B = 0.5 * (pts_M @ S2_np)
    d2_B = np.sum((pos_B[:, None, :] - pos_B[None, :, :]) ** 2, axis=2)
    adj_B = (np.abs(d2_B - 2.0) < 1e-6).astype(np.float64)
    n_comp_B, labels_B = csgraph.connected_components(adj_B, directed=False)
    assert n_comp_B == 1

    def laplacian(adj):
        deg = np.sum(adj, axis=1)
        return np.diag(deg) - adj

    return {
        "A": {"name": "Model A (3D v_C4 QC)", "pos": pos_A, "L": laplacian(adj_qc_cc), "dim": 3, "n_comp_raw": int(n_comp), "n_verts_raw": int(len(qc_ints))},
        "B": {"name": "Model B (3D Pi5 A3 net)", "pos": pos_B, "L": laplacian(adj_B), "dim": 3, "n_comp_raw": int(n_comp_B), "n_verts_raw": int(len(pts_M))},
        "C": {"name": "Model C (2D V_{5,1} QC)", "pos": pos_C, "L": laplacian(adj_qc_cc), "dim": 2, "n_comp_raw": int(n_comp), "n_verts_raw": int(len(qc_ints))},
    }


def radial_profile_binned(radii: np.ndarray, psi_sq: np.ndarray, sigma: float, r_grid: np.ndarray) -> np.ndarray:
    """Smooth discrete vertex probabilities psi^2 over radial shells using 1D Gaussian kernel of width sigma."""
    diff = r_grid[:, None] - radii[None, :]
    K = np.exp(-0.5 * (diff / max(sigma, 0.05)) ** 2)
    # Normalize each vertex contribution over r_grid
    K /= (np.sum(K, axis=0, keepdims=True) * (r_grid[1] - r_grid[0]) + 1e-15)
    P = K @ psi_sq
    return P / (np.linalg.norm(P) + 1e-15)


def exact_hydrogen_P(r: np.ndarray, state: str, dim: int = 3) -> np.ndarray:
    if dim == 3:
        if state == "1s":
            P = 4.0 * (r ** 2) * np.exp(-2.0 * r)
        elif state == "2s":
            P = (r ** 2 / 8.0) * ((2.0 - r) ** 2) * np.exp(-r)
        elif state == "2p":
            P = (r ** 4 / 24.0) * np.exp(-r)
        elif state == "3d":
            P = (4.0 / (81.0 * 30.0)) * (r ** 6) * np.exp(-2.0 * r / 3.0)
        else:
            raise ValueError(state)
    else:
        # 2D Coulomb reference for 1s (n=1 -> a_0/2 scaling)
        if state == "1s":
            P = r * np.exp(-4.0 * r)
        elif state == "2s":
            P = r * ((1.0 - 2.0 * r / 3.0) ** 2) * np.exp(-4.0 * r / 3.0)
        elif state == "2p":
            P = (r ** 3) * np.exp(-4.0 * r / 3.0)
        elif state == "3d":
            P = (r ** 5) * np.exp(-4.0 * r / 5.0)
        else:
            raise ValueError(state)
    return P / (np.linalg.norm(P) + 1e-15)


def fit_on_1s_2s(model: dict) -> dict:
    """Fit 4 knobs (g, eps, s_r, sigma) ONLY on hydrogen 1s and 2s."""
    L = model["L"]
    pos = model["pos"]
    r_raw = np.linalg.norm(pos, axis=1)
    r_grid = np.linspace(0.05, 16.0, 64)

    # Targets: ONLY 1s and 2s! (Never 2p, 3d, or He!)
    P1s_tgt = exact_hydrogen_P(r_grid, "1s", dim=3)
    P2s_tgt = exact_hydrogen_P(r_grid, "2s", dim=3)

    def diag_states(params):
        g, eps, s_r, sigma = params
        r_scaled = np.sqrt((s_r * r_raw) ** 2 + eps ** 2)
        V = -g / r_scaled
        H = 0.5 * L + np.diag(V)
        evals, evecs = np.linalg.eigh(H)
        return evals, evecs, s_r * r_raw

    def loss(params):
        evals, evecs, r_phys = diag_states(params)
        if evals[0] >= -1e-6 or evals[1] >= -1e-6:
            return 10.0
        # Identify 2s among states 1..6 by largest overlap with 1s radial shape / lowest angular momentum:
        # Specifically for s states, psi has nonzero value at origin r=0 (or lowest |<r^2> - 6| & sign change)
        orig_idx = int(np.argmin(r_raw))
        # Among bound states 1..min(6, len), pick the one with largest |psi(origin)|^2 (s-state)
        cand = range(1, min(7, len(evals)))
        idx_2s = max(cand, key=lambda idx: abs(evecs[orig_idx, idx]))
        E1, E2 = evals[0], evals[idx_2s]
        ratio_err = (E2 / E1 - 0.25) ** 2
        P1 = radial_profile_binned(r_phys, evecs[:, 0] ** 2, params[3], r_grid)
        P2 = radial_profile_binned(r_phys, evecs[:, idx_2s] ** 2, params[3], r_grid)
        ov1 = float(np.dot(P1, P1s_tgt))
        ov2 = float(np.dot(P2, P2s_tgt))
        # Also penalize wrong <r> scale for 1s (<r>_1s = 1.5) and 2s (<r>_2s = 6.0)
        mr1 = float(np.sum(r_phys * (evecs[:, 0] ** 2)))
        mr2 = float(np.sum(r_phys * (evecs[:, idx_2s] ** 2)))
        r_err = ((mr1 - 1.5) / 1.5) ** 2 + ((mr2 - 6.0) / 6.0) ** 2
        return (1.0 - ov1) + (1.0 - ov2) + 2.0 * ratio_err + 0.5 * r_err

    bounds = [(0.5, 16.0), (0.15, 2.5), (0.3, 3.0), (0.15, 2.0)]
    res_da = opt.dual_annealing(loss, bounds, maxiter=45, seed=2250)
    res_nm = opt.minimize(loss, res_da.x, method="Nelder-Mead", bounds=bounds, options={"maxiter": 150})
    best_p = res_nm.x if res_nm.fun < res_da.fun else res_da.x

    # ---- FREEZE ALL 4 KNOBS AND PREDICT 2p, 3d, HELIUM ----
    g, eps, s_r, sigma = [float(x) for x in best_p]
    evals, evecs, r_phys = diag_states(best_p)
    orig_idx = int(np.argmin(r_raw))
    idx_2s = max(range(1, min(7, len(evals))), key=lambda idx: abs(evecs[orig_idx, idx]))
    E1 = float(evals[0])

    # Identify 2p multiplet (all remaining states in 1..4 for 3D, or 1..3 for 2D)
    n_p = 3 if model["dim"] == 3 else 2
    p_cands = [i for i in range(1, min(6, len(evals))) if i != idx_2s][:n_p]
    # Pick 3d candidates: states in n=3 shell (after n=2) with smallest |psi(origin)| and highest angular spread
    n_d = 5 if model["dim"] == 3 else 2
    d_pool = [i for i in range(5, min(16, len(evals))) if i != idx_2s and i not in p_cands]
    d_cands = sorted(d_pool, key=lambda i: abs(evecs[orig_idx, i]))[:n_d]

    P1 = radial_profile_binned(r_phys, evecs[:, 0] ** 2, sigma, r_grid)
    P2 = radial_profile_binned(r_phys, evecs[:, idx_2s] ** 2, sigma, r_grid)
    psi2p_sq = np.mean(evecs[:, p_cands] ** 2, axis=1)
    P2p = radial_profile_binned(r_phys, psi2p_sq, sigma, r_grid)
    psi3d_sq = np.mean(evecs[:, d_cands] ** 2, axis=1)
    P3d = radial_profile_binned(r_phys, psi3d_sq, sigma, r_grid)

    P2p_tgt = exact_hydrogen_P(r_grid, "2p", dim=3)
    P3d_tgt = exact_hydrogen_P(r_grid, "3d", dim=3)

    # Helium 1s^2 (Z = 2): frozen knobs, self-consistent Hartree iteration
    r_scaled = np.sqrt((s_r * r_raw) ** 2 + eps ** 2)
    # Pairwise Coulomb kernel on graph sites
    diff_pos = pos[:, None, :] - pos[None, :, :]
    d_pair = np.sqrt((s_r ** 2) * np.sum(diff_pos ** 2, axis=2) + eps ** 2)
    K_coul = g / d_pair
    V_ext = -2.0 * g / r_scaled
    psi_he = evecs[:, 0].copy()
    psi_he /= np.linalg.norm(psi_he)
    eps_he = 0.0
    for it in range(50):
        V_H = K_coul @ (psi_he ** 2)
        H_he = 0.5 * L + np.diag(V_ext + V_H)
        ev_he, vec_he = spla.eigsh(sp_sparse.csr_matrix(H_he), k=1, which="SA")
        psi_new = vec_he[:, 0]
        if np.dot(psi_new, psi_he) < 0:
            psi_new = -psi_new
        mix = 0.5 * psi_new + 0.5 * psi_he
        mix /= np.linalg.norm(mix)
        diff_psi = float(np.linalg.norm(mix - psi_he))
        psi_he = mix
        eps_he = float(ev_he[0])
        if diff_psi < 1e-8:
            break
    # Total Hartree energy E_He = 2 * eps_he - <V_H>
    V_H_fin = K_coul @ (psi_he ** 2)
    E_He_tot = 2.0 * eps_he - float(np.sum((psi_he ** 2) * V_H_fin))
    mr_He = float(np.sum(r_phys * (psi_he ** 2)))

    return {
        "name": model["name"],
        "dim": model["dim"],
        "n_vertices": int(len(pos)),
        "n_vertices_raw": model["n_verts_raw"],
        "n_components_raw": model["n_comp_raw"],
        "frozen_knobs": {"g": round(g, 5), "eps": round(eps, 5), "s_r": round(s_r, 5), "sigma": round(sigma, 5)},
        "fit_1s_2s": {
            "E1s": round(E1, 5),
            "E2s_over_E1s": round(float(evals[idx_2s] / E1), 4),
            "mean_r_1s": round(float(np.sum(r_phys * (evecs[:, 0] ** 2))), 4),
            "mean_r_2s": round(float(np.sum(r_phys * (evecs[:, idx_2s] ** 2))), 4),
            "cos_1s": round(float(np.dot(P1, P1s_tgt)), 4),
            "cos_2s": round(float(np.dot(P2, P2s_tgt)), 4),
        },
        "frozen_pred_2p": {
            "E2p_ratios_over_E1s": [round(float(evals[i] / E1), 4) for i in p_cands],
            "mean_E2p_over_E1s": round(float(np.mean([evals[i] / E1 for i in p_cands])), 4),
            "mean_r_2p": round(float(np.sum(r_phys * psi2p_sq)), 4),
            "cos_2p": round(float(np.dot(P2p, P2p_tgt)), 4),
        },
        "frozen_pred_3d": {
            "E3d_ratios_over_E1s": [round(float(evals[i] / E1), 4) for i in d_cands],
            "mean_E3d_over_E1s": round(float(np.mean([evals[i] / E1 for i in d_cands])), 4),
            "mean_r_3d": round(float(np.sum(r_phys * psi3d_sq)), 4),
            "cos_3d": round(float(np.dot(P3d, P3d_tgt)), 4),
        },
        "frozen_pred_helium": {
            "E_He_over_abs_E1s": round(float(E_He_tot / abs(E1)), 4),
            "mean_r_He": round(mr_He, 4),
            "target_exact_E_ratio": -5.8074,
            "target_HF_E_ratio": -5.7234,
            "target_exact_mean_r": 0.9295,
        },
        "low_eigenvalues_over_abs_E1s": [round(float(e / abs(E1)), 4) for e in evals[:15]],
        "_curves": {"r": r_grid, "P1": P1, "P2": P2, "P2p": P2p, "P3d": P3d, "P1s_t": P1s_tgt, "P2s_t": P2s_tgt, "P2p_t": P2p_tgt, "P3d_t": P3d_tgt},
    }


def write_svg_anneal(path: str, res_B: dict, res_A: dict) -> None:
    W, H = 900, 500
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="25" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Frozen 4-knob predictions vs exact hydrogen radial densities</text>',
        f'<text x="{W/2}" y="44" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">Fitted on 1s and 2s only; 2p and 3d predicted frozen (Model B left, Model A right)</text>',
    ]
    panels = [(res_B, 45.0, "Model B (3D Pi5 A3 net)"), (res_A, 480.0, "Model A (3D v_C4 QC)")]
    pw, ph = 385.0, 360.0
    top = 75.0
    colors = [("1s", "P1", "P1s_t", "#1d3557"), ("2s", "P2", "P2s_t", "#2a9d8f"), ("2p (frozen)", "P2p", "P2p_t", "#dc2626"), ("3d (frozen)", "P3d", "P3d_t", "#d97706")]
    for res, x0, title in panels:
        lines.append(f'<text x="{x0 + pw/2:.1f}" y="66" text-anchor="middle" font-family="system-ui, sans-serif" font-size="13" font-weight="600" fill="#222">{title}</text>')
        lines.append(f'<rect x="{x0:.1f}" y="{top:.1f}" width="{pw:.1f}" height="{ph:.1f}" fill="#ffffff" stroke="#ccc"/>')
        r = res["_curves"]["r"]
        for lbl, k_sim, k_t, col in colors:
            for key, dash in ((k_t, ' stroke-dasharray="5,4"'), (k_sim, "")):
                arr = res["_curves"][key]
                pts_s = " ".join(f"{x0 + (rv/16.0)*pw:.1f},{top + ph - min(av/0.45, 1.0)*ph:.1f}" for rv, av in zip(r, arr))
                lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.0"{dash} points="{pts_s}"/>')
    lx = 70.0
    for lbl, _, _, col in colors:
        lines.append(f'<line x1="{lx:.1f}" y1="{H-22}" x2="{lx+22:.1f}" y2="{H-22}" stroke="{col}" stroke-width="2.5"/>')
        lines.append(f'<text x="{lx+28:.1f}" y="{H-18}" font-family="system-ui, sans-serif" font-size="11.5" fill="#222">{lbl}</text>')
        lx += 195.0
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_svg_spectrum(path: str, all_res: list[dict]) -> None:
    W, H = 760, 440
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Frozen eigenvalue ladders E / |E_1s| vs exact 3D hydrogen (-1/n^2)</text>',
    ]
    top, bot = 70.0, 385.0
    y_of = lambda val: top + (1.0 - max(min((val + 1.1) / 1.15, 1.0), 0.0)) * (bot - top)
    # Draw exact -1, -1/4, -1/9, 0 reference lines
    for val, lbl in ((-1.0, "-1 (n=1)"), (-0.25, "-1/4 (n=2)"), (-1.0/9.0, "-1/9 (n=3)"), (0.0, "0")):
        yy = y_of(val)
        lines.append(f'<line x1="80" y1="{yy:.1f}" x2="720" y2="{yy:.1f}" stroke="#ddd" stroke-dasharray="4,4"/>')
        lines.append(f'<text x="72" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="11" fill="#555">{lbl}</text>')

    cols = [(160.0, "Exact 3D H", [-1.0] + [-0.25]*4 + [-1.0/9.0]*9, "#111111")]
    for idx, (res, col) in enumerate(zip(all_res, ("#2563eb", "#16a34a", "#dc2626"))):
        cols.append((310.0 + idx * 145.0, res["name"], res["low_eigenvalues_over_abs_E1s"][:14], col))

    for cx, title, vals, col in cols:
        lines.append(f'<text x="{cx:.1f}" y="52" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.5" font-weight="600" fill="#222">{title}</text>')
        for v in vals:
            yy = y_of(v)
            lines.append(f'<line x1="{cx-34:.1f}" y1="{yy:.1f}" x2="{cx+34:.1f}" y2="{yy:.1f}" stroke="{col}" stroke-width="2.0" stroke-opacity="0.7"/>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    models = build_models()
    all_res = [fit_on_1s_2s(models[k]) for k in ("A", "B", "C")]

    res_A, res_B, res_C = all_res
    write_svg_anneal(os.path.join(HERE, "anneal_fit_and_predictions.svg"), res_B, res_A)
    write_svg_spectrum(os.path.join(HERE, "spectrum_comparison.svg"), all_res)

    clean_res = [{k: v for k, v in r.items() if k != "_curves"} for r in all_res]
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump({"knob_count": 4, "knobs": ["g", "eps", "s_r", "sigma"], "models": clean_res}, f, indent=2)

    print("run2250: Controlled-knob annealing on 1s+2s predicting 2p, 3d, He frozen (Step 5)")
    print("=" * 72)
    print("Knob count: 4 (g, eps, s_r, sigma), ALL fitted on 1s and 2s only, then frozen.")
    print()
    for r in clean_res:
        print(f"--- {r['name']} (vertices={r['n_vertices']}/{r['n_vertices_raw']}, raw_comps={r['n_components_raw']}) ---")
        print("  frozen knobs:", r["frozen_knobs"])
        print("  fit (1s, 2s):", r["fit_1s_2s"])
        print("  frozen pred (2p):", r["frozen_pred_2p"])
        print("  frozen pred (3d):", r["frozen_pred_3d"])
        print("  frozen pred (He):", r["frozen_pred_helium"])
        print("  low E/|E1s|:", r["low_eigenvalues_over_abs_E1s"][:10])
        print()


if __name__ == "__main__":
    main()
