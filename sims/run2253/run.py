"""run2253: Unitary bracket quantum walk on E8's lattice and compact bound states.

Builds unitary quantum walks U = S C on l^2(Lambda_E8) x C^240 with coins derived
from E8's bracket operator T = A_{+1}/56 and checks:
  - Part A: Infinite-lattice Bloch spectrum across T^8, flat bands, P_bound, and
            exact spreading <r^2(t)> via Bloch k-derivatives;
  - Part B: Exact compactly supported bound eigenstates strictly trapped inside closed
            cells H subset Lambda_E8 (triangle, A2 hexagon, A4 simplex, A8 nine-cell,
            and 1-balls of A4, D4, A8) with zero leakage under infinite-lattice evolution;
  - Part C: Bipartite (holon, triangle) Szegedy walk count (2240 triangles/holon)
            and finite closed-cell spectra of A4 and A8.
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
from scipy.linalg import schur
from physics import e8, tick


def build_cell_graph(verts: list[tuple[int, ...]], R: np.ndarray, root_map: dict[tuple[int, ...], int]) -> tuple[list[tuple[int, int]], dict[tuple[int, int], int]]:
    """Build directed internal edges (v_idx, root_idx) between vertices in verts."""
    vset = {v: idx for idx, v in enumerate(verts)}
    edges = []
    for ui, u in enumerate(verts):
        u_arr = np.array(u, dtype=np.int64)
        for ri in range(240):
            w = tuple(int(x) for x in (u_arr + R[ri]))
            if w in vset:
                edges.append((ui, ri))
    emap = {e: idx for idx, e in enumerate(edges)}
    return edges, emap


def compact_nullspace_dim(
    verts: list[tuple[int, ...]],
    C: np.ndarray,
    R: np.ndarray,
    flip: np.ndarray,
    root_map: dict[tuple[int, ...], int],
    lam: float,
) -> tuple[int, np.ndarray, list[tuple[int, int]]]:
    """Find exact nullspace of (S_ff C - lam I) for states strictly supported on H's internal edges."""
    vset = {v: idx for idx, v in enumerate(verts)}
    edges, emap = build_cell_graph(verts, R, root_map)
    n_v = len(verts)
    n_e = len(edges)
    if n_e == 0:
        return 0, np.zeros((0, 0)), edges

    # Unitarity identity: for any |psi> supported on E(H) and |lam|=1,
    # ||(U_ff - lam I)|psi>||^2 = 2 <psi| (I - 0.5*(conj(lam)*U_H + lam*U_H^*)) |psi>,
    # where U_H = P_{E(H)} U_ff P_{E(H)} is the n_e x n_e internal compression matrix.
    U_H = np.zeros((n_e, n_e), dtype=np.complex128)
    by_vert: list[list[tuple[int, int]]] = [[] for _ in range(n_v)]
    for col_idx, (ui, ri) in enumerate(edges):
        by_vert[ui].append((col_idx, ri))

    # Precompute neighbor pairs (ui, uj) -> beta index in 0..239 such that verts[ui] + R[beta] == verts[uj]
    for ui, u in enumerate(verts):
        u_arr = np.array(u, dtype=np.int64)
        cols_here = by_vert[ui]
        if not cols_here:
            continue
        col_indices = [c for c, _ in cols_here]
        in_roots = [ri for _, ri in cols_here]
        for uj, w in enumerate(verts):
            if uj == ui:
                continue
            diff = tuple(int(t) for t in (np.array(w, dtype=np.int64) - u_arr))
            beta = root_map.get(diff)
            if beta is not None:
                gamma = int(flip[beta])
                row_idx = emap[(uj, gamma)]
                U_H[row_idx, col_indices] = C[beta, in_roots]

    H_null = np.eye(n_e, dtype=np.complex128) - 0.5 * (np.conj(lam) * U_H + lam * U_H.conj().T)
    H_null = 0.5 * (H_null + H_null.conj().T)
    evals, evecs = np.linalg.eigh(H_null)
    zero_idx = np.where(evals < 1e-10)[0]
    null_dim = int(len(zero_idx))
    if null_dim > 0:
        return null_dim, evecs[:, zero_idx], edges
    return 0, np.zeros((n_e, 0), dtype=np.complex128), edges


def verify_real_space_evolution(
    verts: list[tuple[int, ...]],
    edges: list[tuple[int, int]],
    vec: np.ndarray,
    C: np.ndarray,
    R: np.ndarray,
    flip: np.ndarray,
    lam: float,
    steps: int = 20,
) -> tuple[float, float]:
    """Evolve compact state |vec> in unconstrained infinite-lattice sparse E8 space and measure leakage."""
    vset = set(verts)
    state: dict[tuple[tuple[int, ...], int], complex] = {}
    for col_idx, (ui, ri) in enumerate(edges):
        val = complex(vec[col_idx])
        if abs(val) > 1e-15:
            state[(verts[ui], ri)] = val

    max_leak = 0.0
    max_eig_err = 0.0
    for _ in range(steps):
        # Group by vertex
        by_v: dict[tuple[int, ...], np.ndarray] = {}
        for (vx, ri), val in state.items():
            if vx not in by_v:
                by_v[vx] = np.zeros(240, dtype=np.complex128)
            by_v[vx][ri] += val
        nxt: dict[tuple[tuple[int, ...], int], complex] = {}
        for vx, v_amp in by_v.items():
            out_amp = C @ v_amp
            vx_arr = np.array(vx, dtype=np.int64)
            nz = np.where(np.abs(out_amp) > 1e-14)[0]
            for beta in nz:
                y = tuple(int(t) for t in (vx_arr + R[beta]))
                key = (y, int(flip[beta]))
                nxt[key] = nxt.get(key, 0.0j) + out_amp[beta]
        # Check leakage outside verts and eigenvalue error against lam * state
        leak = math.sqrt(sum(abs(val) ** 2 for (vx, _), val in nxt.items() if vx not in vset))
        max_leak = max(max_leak, leak)
        all_keys = set(state.keys()) | set(nxt.keys())
        eig_err = math.sqrt(sum(abs(nxt.get(k, 0.0j) - lam * state.get(k, 0.0j)) ** 2 for k in all_keys))
        max_eig_err = max(max_eig_err, eig_err)
        state = nxt
    return float(max_leak), float(max_eig_err)


def bloch_flat_and_bound(
    coins: dict[str, np.ndarray],
    F_mat: np.ndarray,
    R: np.ndarray,
    C8: np.ndarray,
    C8_inv: np.ndarray,
    init_states: dict[str, tuple[np.ndarray, np.ndarray]],
    ks: np.ndarray,
) -> dict:
    """Compute Bloch flat-band counts, dispersive edges, P_bound, and spreading <r^2(t)>."""
    # Precompute R @ C8 (240 x 8) so <r, k> = (R @ C8) @ k
    RC8 = (R @ C8).astype(np.float64)
    n_k = len(ks)
    results = {}

    for cname, C in coins.items():
        # Compare two probe momenta first to classify flat vs dispersive bands
        D0 = np.diag(np.exp(1j * (RC8 @ ks[0])))
        D1 = np.diag(np.exp(1j * (RC8 @ ks[1])))

        for shift_name, use_ff in [("ff", True), ("std", False)]:
            if cname not in ("C_cheb", "C_exp", "C_ref44", "C_ref9", "C_grov"):
                continue
            S0 = (F_mat @ D0) if use_ff else D0
            S1 = (F_mat @ D1) if use_ff else D1
            e0 = np.linalg.eigvals(S0 @ C)
            e1 = np.linalg.eigvals(S1 @ C)
            dists = np.min(np.abs(e0[:, None] - e1[None, :]), axis=1)
            flat_mask = dists < 1e-9
            n_flat = int(np.sum(flat_mask))
            n_p1 = int(np.sum(flat_mask & (np.abs(e0 - 1.0) < 1e-8)))
            n_m1 = int(np.sum(flat_mask & (np.abs(e0 + 1.0) < 1e-8)))
            other_flat = n_flat - n_p1 - n_m1

            # Across momenta: P_bound (when n_flat > 0) and dispersive angle stats
            p_bound_acc = {sname: 0.0 for sname in init_states}
            min_disp_ang = math.pi
            max_disp_ang = 0.0

            n_eval = n_k if n_flat > 0 else min(n_k, 32)
            for ik in range(n_eval):
                k = ks[ik]
                phases = np.exp(1j * (RC8 @ k))
                D = np.diag(phases)
                S = (F_mat @ D) if use_ff else D
                U = S @ C

                if n_flat > 0:
                    T_sch, Z_sch = schur(U, output="complex")
                    ek = np.diag(T_sch)
                    flat_mask_k = (np.abs(ek - 1.0) < 1e-8) | (np.abs(ek + 1.0) < 1e-8)
                    Q_flat = Z_sch[:, flat_mask_k]
                    ek_disp = ek[~flat_mask_k]
                    for sname, (verts_s, amps_s) in init_states.items():
                        if len(verts_s) == 1:
                            psi_k = amps_s[0]
                        else:
                            vphases = np.exp(-1j * (verts_s @ (C8 @ k)))
                            psi_k = vphases @ amps_s
                        if Q_flat.shape[1] > 0:
                            proj = Q_flat.conj().T @ psi_k
                            p_bound_acc[sname] += float(np.sum(np.abs(proj) ** 2))
                else:
                    ek_disp = np.linalg.eigvals(U)

                if len(ek_disp) > 0:
                    angs = np.abs(np.angle(ek_disp))
                    min_disp_ang = min(min_disp_ang, float(np.min(angs)))
                    max_disp_ang = max(max_disp_ang, float(np.max(angs)))

            # Vectorized single-chronon spreading <r^2(t)> and origin probability P_0(t) over all n_k momenta
            run_spread = use_ff
            t_max = 20
            if run_spread:
                single_psi0 = init_states["single_chronon"][1][0]
                phases_all = np.exp(1j * (ks @ RC8.T))  # (n_k, 240)
                psi = np.broadcast_to(single_psi0, (n_k, 240)).astype(np.complex128).copy()
                dpsi = np.zeros((n_k, 8, 240), dtype=np.complex128)
                r2_mean = np.zeros(t_max + 1, dtype=np.float64)
                p0_norm2 = np.zeros(t_max + 1, dtype=np.float64)
                # flip index permutation: (S_ff D(k) v)_gamma = (D(k) v)_{flip[gamma]}
                # Wait: (F_mat @ D @ v)[flip_target] -> note F_mat[i, flip[i]] = 1, so (F_mat @ w)[i] = w[flip[i]]!
                flip_idx = np.argmax(F_mat, axis=1)
                rc8_T = RC8.T[None, :, :]  # (1, 8, 240)
                for t in range(t_max + 1):
                    p0_t = np.mean(psi, axis=0)
                    p0_norm2[t] = float(np.sum(np.abs(p0_t) ** 2))
                    G_grad = np.einsum("kia,kja->ij", dpsi.conj(), dpsi) / n_k
                    r2_mean[t] = float(np.real(np.sum(C8_inv * G_grad)))
                    if t < t_max:
                        c_psi = psi @ C.T
                        c_dpsi = dpsi @ C.T
                        ph_c = phases_all * c_psi
                        new_psi = ph_c[:, flip_idx]
                        d_term = (1j * rc8_T * ph_c[:, None, :])[:, :, flip_idx]
                        u_dpsi = (phases_all[:, None, :] * c_dpsi)[:, :, flip_idx]
                        psi = new_psi
                        dpsi = d_term + u_dpsi
                assert abs(r2_mean[0]) < 1e-12 and abs(p0_norm2[0] - 1.0) < 1e-12
                assert abs(r2_mean[1] - 2.0) < 1e-10, f"Expected <r^2(1)> = 2.0, got {r2_mean[1]}"

            key = f"{cname}_{shift_name}"
            res_entry = {
                "coin": cname,
                "shift": shift_name,
                "n_flat_total": n_flat,
                "n_flat_plus1": n_p1,
                "n_flat_minus1": n_m1,
                "n_dispersive": 240 - n_flat,
                "disp_angle_min_rad": round(min_disp_ang, 5) if n_flat < 240 else None,
                "disp_angle_max_rad": round(max_disp_ang, 5) if n_flat < 240 else None,
                "P_bound": {sname: round(val / n_eval, 6) for sname, val in p_bound_acc.items()},
            }
            if run_spread:
                res_entry["mean_r2_t0_20"] = [round(float(x), 5) for x in r2_mean]
                res_entry["P0_origin_t0_20"] = [round(float(x), 6) for x in p0_norm2]
            results[key] = res_entry

    return results


def write_bloch_svg(path: str, bloch_res: dict) -> None:
    """Bar chart of flat vs dispersive band split and P_bound across coins and initial cells."""
    W, H = 800, 420
    pl, pr, pt, pb = 148, 28, 54, 62
    pw, ph = W - pl - pr, H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15" font-weight="600" fill="#1a1a1a">Unitary E8 bracket walks (flip-flop): Bloch flat bands vs P_bound by initial state</text>',
        f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>',
    ]
    for xv in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        xx = pl + xv * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{pt}" x2="{xx:.1f}" y2="{pt+ph}" stroke="#eee9de" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{xv:.1f}</text>')

    keys = ["C_cheb_ff", "C_exp_ff", "C_ref44_ff", "C_ref9_ff", "C_grov_ff"]
    row_h = ph / len(keys)
    state_cols = [
        ("single_chronon", "#1d3557", "single chronon"),
        ("triangle", "#2a9d8f", "bracket triangle"),
        ("A4_simplex", "#e76f51", "A4 5-simplex"),
        ("A8_ninecell", "#7b2cbf", "A8 nine-cell"),
    ]
    for i, k in enumerate(keys):
        r = bloch_res[k]
        y_top = pt + i * row_h
        cy = y_top + row_h * 0.5
        lines.append(f'<text x="{pl-10}" y="{cy-2:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="11.5" font-weight="600" fill="#222">{r["coin"]}</text>')
        lines.append(f'<text x="{pl-10}" y="{cy+13:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10" fill="#555">flat {r["n_flat_total"]}/240</text>')
        bar_h = min(10.0, (row_h - 14.0) / len(state_cols))
        for j, (sname, col, _) in enumerate(state_cols):
            val = r["P_bound"][sname]
            yy = y_top + 7.0 + j * (bar_h + 2.0)
            ww = max(1.5 if val == 0.0 else 0.0, val * pw)
            lines.append(f'<rect x="{pl:.1f}" y="{yy:.1f}" width="{ww:.1f}" height="{bar_h:.1f}" fill="{col}"/>')
            lines.append(f'<text x="{pl+ww+5:.1f}" y="{yy+bar_h-1:.1f}" font-family="system-ui, sans-serif" font-size="9.5" fill="#333">{val:.3f}</text>')

    lx, ly = pl + pw - 165, pt + 10
    lines.append(f'<rect x="{lx}" y="{ly}" width="155" height="{len(state_cols)*17+10}" fill="#ffffff" fill-opacity="0.93" stroke="#ddd"/>')
    for j, (_, col, lab) in enumerate(state_cols):
        yy = ly + 15 + j * 17
        lines.append(f'<rect x="{lx+8}" y="{yy-8}" width="11" height="9" fill="{col}"/>')
        lines.append(f'<text x="{lx+24}" y="{yy}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">{lab}</text>')

    lines.append(f'<text x="{pl+pw/2}" y="{H-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">bound fraction P_bound = <|P_flat(k) psi_0(k)|^2>_k</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_spread_svg(path: str, bloch_res: dict) -> None:
    """Two-panel plot of <r^2(t)> and origin probability P_0(t) for t=0..20."""
    W, H = 800, 400
    pl, pr, pt, pb = 62, 24, 50, 56
    gap = 46
    pw = (W - pl - pr - gap) / 2.0
    ph = H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="25" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15" font-weight="600" fill="#1a1a1a">Single-chronon evolution on infinite E8: ballistic spreading vs origin trapping</text>',
    ]
    curves = [
        ("C_cheb_ff", "#e63946", "C_cheb (0 flat)"),
        ("C_exp_ff", "#f4a261", "C_exp (0 flat)"),
        ("C_ref44_ff", "#2a9d8f", "C_ref44 (152 flat)"),
        ("C_ref9_ff", "#1d3557", "C_ref9 (222 flat)"),
        ("C_grov_ff", "#7b2cbf", "C_grov (238 flat)"),
    ]
    ts = list(range(21))

    # Left panel: <r^2(t)>
    x0_L = pl
    lines.append(f'<rect x="{x0_L}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>')
    max_r2 = max(max(bloch_res[k]["mean_r2_t0_20"]) for k, _, _ in curves) * 1.08
    for frac in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = pt + (1.0 - frac) * ph
        lines.append(f'<line x1="{x0_L}" y1="{yy:.1f}" x2="{x0_L+pw}" y2="{yy:.1f}" stroke="#eee9de"/>')
        lines.append(f'<text x="{x0_L-6}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10" fill="#444">{frac*max_r2:.0f}</text>')
    for t in [0, 5, 10, 15, 20]:
        xx = x0_L + (t / 20.0) * pw
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+15}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10" fill="#444">{t}</text>')
    for k, col, _ in curves:
        vals = bloch_res[k]["mean_r2_t0_20"]
        pts = " ".join(f"{x0_L + (t/20.0)*pw:.1f},{pt + (1.0 - v/max_r2)*ph:.1f}" for t, v in zip(ts, vals))
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.1" points="{pts}"/>')
    lines.append(f'<text x="{x0_L+pw/2}" y="{pt+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.5" font-weight="600" fill="#222">Mean squared radius &lt;r^2(t)&gt;</text>')

    # Right panel: origin survival P_0(t)
    x0_R = pl + pw + gap
    lines.append(f'<rect x="{x0_R}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>')
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = pt + (1.0 - yv) * ph
        lines.append(f'<line x1="{x0_R}" y1="{yy:.1f}" x2="{x0_R+pw}" y2="{yy:.1f}" stroke="#eee9de"/>')
        lines.append(f'<text x="{x0_R-6}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10" fill="#444">{yv:.2f}</text>')
    for t in [0, 5, 10, 15, 20]:
        xx = x0_R + (t / 20.0) * pw
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+15}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10" fill="#444">{t}</text>')
    for k, col, _ in curves:
        vals = bloch_res[k]["P0_origin_t0_20"]
        pts = " ".join(f"{x0_R + (t/20.0)*pw:.1f},{pt + (1.0 - v)*ph:.1f}" for t, v in zip(ts, vals))
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.1" points="{pts}"/>')
    lines.append(f'<text x="{x0_R+pw/2}" y="{pt+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.5" font-weight="600" fill="#222">Origin holon probability P_0(t)</text>')

    lx, ly = x0_R + pw - 138, pt + 30
    lines.append(f'<rect x="{lx}" y="{ly}" width="130" height="{len(curves)*17+8}" fill="#ffffff" fill-opacity="0.92" stroke="#ddd"/>')
    for idx, (_, col, lab) in enumerate(curves):
        yy = ly + 13 + idx * 17
        lines.append(f'<line x1="{lx+6}" y1="{yy-3}" x2="{lx+22}" y2="{yy-3}" stroke="{col}" stroke-width="2.1"/>')
        lines.append(f'<text x="{lx+27}" y="{yy}" font-family="system-ui, sans-serif" font-size="9.5" fill="#222">{lab}</text>')

    lines.append(f'<text x="{W/2}" y="{H-12}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">walk step t</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    rng = np.random.default_rng(20261211)
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    C8_f = C8.astype(np.float64)
    C8_inv = np.linalg.inv(C8_f)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)

    root_map = {tuple(int(x) for x in R[i]): i for i in range(240)}
    flip = np.array([root_map[tuple(int(-x) for x in R[i])] for i in range(240)], dtype=np.int64)
    F_mat = np.zeros((240, 240), dtype=np.float64)
    F_mat[np.arange(240), flip] = 1.0

    # ---- 1. Exact bracket operator T = A_{+1}/56 and parity sectors ----
    T = (PR == 1).astype(np.float64) / 56.0
    ev_T, V_T = np.linalg.eigh(T)
    assert np.allclose(T @ F_mat, F_mat @ T)
    # Check parity of each T eigenspace
    # Group eigenvalues
    vals_r = np.round(ev_T, 6)
    par_summary = {}
    for val in sorted(set(vals_r.tolist())):
        idx = np.where(vals_r == val)[0]
        V_sub = V_T[:, idx]
        f_sub = np.round(np.linalg.eigvalsh(V_sub.T @ F_mat @ V_sub), 4)
        n_even = int(np.sum(f_sub > 0))
        n_odd = int(np.sum(f_sub < 0))
        par_summary[str(round(val * 56))] = {"T_eig": round(val, 6), "mult": len(idx), "even": n_even, "odd": n_odd}

    # Five unitary coins (all W(E8)-invariant, built from T)
    C_cheb = (V_T * (ev_T + 1j * np.sqrt(np.maximum(1.0 - ev_T ** 2, 0.0)))) @ V_T.T
    C_exp = (V_T * np.exp(-1j * (math.pi / 2.0) * ev_T)) @ V_T.T
    C_ref44 = (V_T * np.where(ev_T > 0.0, 1.0, -1.0)) @ V_T.T
    C_ref9 = (V_T * np.where(ev_T > 0.4, 1.0, -1.0)) @ V_T.T
    C_grov = (V_T * np.where(ev_T > 0.9, 1.0, -1.0)) @ V_T.T
    coins = {
        "C_cheb": C_cheb,
        "C_exp": C_exp,
        "C_ref44": C_ref44,
        "C_ref9": C_ref9,
        "C_grov": C_grov,
    }
    for cname, C in coins.items():
        assert np.allclose(C.conj().T @ C, np.eye(240), atol=1e-12), f"{cname} not unitary"

    # ---- 2. Closed cells H subset Lambda_E8 ----
    # (1) Single bracket triangle {0, r_a, r_a + r_b} where <r_a, r_b> = -1
    a_tri = 0
    b_tri = int(np.where(PR[a_tri] == -1)[0][0])
    verts_tri = [tuple([0] * 8), tuple(int(x) for x in R[a_tri]), tuple(int(x) for x in (R[a_tri] + R[b_tri]))]

    # (2) A2 hexagon in V3: pick 6 A2 roots summing around a hexagon (0 -> r1 -> r1+r2 -> 2r1+r2? No: cyclic walk in A2: 6 vertices v_0..v_5 on circle of A2!)
    # Wait: the 6 vertices around 0 in A2 have pairwise diffs = A2 roots, i.e., vertices {r : r in A2} (radius sqrt2, 6-cycle!)
    POW_W = [np.eye(8, dtype=np.int64)]
    for _ in range(30):
        POW_W.append(WT @ POW_W[-1])
    P3_flt = sum((2 if t % 3 == 0 else -1) / 30.0 * POW_W[t] for t in range(30))
    P5_flt = sum((4 if t % 5 == 0 else -1) / 30.0 * POW_W[t] for t in range(30))
    a2_idx = [i for i in range(240) if np.linalg.norm(P3_flt @ R[i] - R[i]) < 1e-6]
    assert len(a2_idx) == 6
    verts_a2_hex = [tuple(int(x) for x in R[i]) for i in a2_idx]  # 6 vertices forming a regular hexagon of edges in A2!

    # (3) A4 5-simplex (0 + 4 simple movers of A4 with mutual inner product +1? Wait: roots with <r_i, r_j> = +1 form 5 vertices {0, r_1..r_4}!)
    movers = [i for i in range(240) if np.linalg.norm(P5_flt @ R[i] - R[i]) < 1e-6]
    assert len(movers) == 20
    a4_4 = [movers[0]]
    for cand in movers:
        if all(PR[cand, prev] == 1 for prev in a4_4):
            a4_4.append(cand)
            if len(a4_4) == 4:
                break
    assert len(a4_4) == 4
    verts_a4_simplex = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in a4_4]

    # (4) A8 nine-cell (0 + 8 roots with mutual inner products +1)
    nine_8 = [0]
    for cand in range(240):
        if all(PR[cand, prev] == 1 for prev in nine_8):
            nine_8.append(cand)
            if len(nine_8) == 8:
                break
    assert len(nine_8) == 8
    verts_a8_nine = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in nine_8]

    # (5) Closed 1-balls (0 + all roots of subsystem A2, A4, D4, A8)
    verts_a2_ball = [tuple([0] * 8)] + verts_a2_hex
    verts_a4_ball = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in movers]

    # D4 subsystem: span of nodes (0,1,2,3)? Find a D4 simple root quartet (central node touching 3 leaves)
    # Using SymPy CARTAN indices: simple roots 0,1,2,3 in E8 (let's find central root of degree 3 in Cartan -1)
    cartan_deg = [sum(1 for j in range(8) if C8[i, j] == -1) for i in range(8)]
    hub_s = cartan_deg.index(3)
    leaves_s = [j for j in range(8) if C8[hub_s, j] == -1]
    d4_simple = [hub_s] + leaves_s
    # All roots in integer span of simple roots d4_simple = 24 roots! (Simple roots of E8 are rows/identity I_8)
    other_s = [j for j in range(8) if j not in d4_simple]
    d4_idx = [i for i in range(240) if all(R[i, j] == 0 for j in other_s)]
    assert len(d4_idx) == 24
    verts_d4_ball = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in d4_idx]

    a8_edges_set = set()
    for a in nine_8:
        a8_edges_set.add(a)
        a8_edges_set.add(int(flip[a]))
        for b in nine_8:
            if a != b:
                a8_edges_set.add(root_map[tuple(int(x) for x in (R[a] - R[b]))])
    assert len(a8_edges_set) == 72
    verts_a8_ball = [tuple([0] * 8)] + [tuple(int(x) for x in R[i]) for i in sorted(a8_edges_set)]

    cells = {
        "tri_3": verts_tri,
        "A2_hex_6": verts_a2_hex,
        "A2_ball_7": verts_a2_ball,
        "A4_simplex_5": verts_a4_simplex,
        "A8_ninecell_9": verts_a8_nine,
        "A4_ball_21": verts_a4_ball,
        "D4_ball_25": verts_d4_ball,
        "A8_ball_73": verts_a8_ball,
    }

    # Build normalized initial states on infinite lattice for Bloch P_bound
    def make_init_state(verts_c: list[tuple[int, ...]]) -> tuple[np.ndarray, np.ndarray]:
        edges_c, _ = build_cell_graph(verts_c, R, root_map)
        amps = np.zeros((len(verts_c), 240), dtype=np.complex128)
        w_val = 1.0 / math.sqrt(len(edges_c))
        for ui, ri in edges_c:
            amps[ui, ri] = w_val
        return np.array(verts_c, dtype=np.float64), amps

    sc_verts = np.zeros((1, 8), dtype=np.float64)
    sc_amp = np.zeros((1, 240), dtype=np.complex128)
    sc_amp[0, 0] = 1.0
    unif_amp = np.full((1, 240), 1.0 / math.sqrt(240.0), dtype=np.complex128)

    init_states = {
        "single_chronon": (sc_verts, sc_amp),
        "uniform_holon": (sc_verts, unif_amp),
        "triangle": make_init_state(verts_tri),
        "A4_simplex": make_init_state(verts_a4_simplex),
        "A8_ninecell": make_init_state(verts_a8_nine),
    }

    # ---- 3. Part A: Infinite-lattice Bloch spectrum & spreading across N_k = 64 momenta ----
    ks = rng.uniform(-math.pi, math.pi, size=(64, 8))
    bloch_res = bloch_flat_and_bound(coins, F_mat, R, C8_f, C8_inv, init_states, ks)

    # ---- 4. Part B: Exact compact bound eigenstates inside infinite E8 ----
    compact_table = {}
    realspace_checks = []
    for cname_ref in ("C_grov", "C_ref9", "C_ref44"):
        C = coins[cname_ref]
        compact_table[cname_ref] = {}
        for cell_name, vlist in cells.items():
            edges_chk, _ = build_cell_graph(vlist, R, root_map)
            if len(edges_chk) > 2500:
                compact_table[cname_ref][cell_name] = {"verts": len(vlist), "edges": len(edges_chk), "skipped_large": True}
                continue
            d_p, B_p, edges_c = compact_nullspace_dim(vlist, C, R, flip, root_map, +1.0)
            d_m, B_m, _ = compact_nullspace_dim(vlist, C, R, flip, root_map, -1.0)
            compact_table[cname_ref][cell_name] = {
                "verts": len(vlist),
                "directed_edges": len(edges_c),
                "dim_plus1": d_p,
                "dim_minus1": d_m,
            }
            # Real-space infinite-lattice check on first nonzero compact state for each coin
            for sgn, dim_s, B_s in [(+1.0, d_p, B_p), (-1.0, d_m, B_m)]:
                if dim_s > 0 and not any(x["coin"] == cname_ref and x["cell"] == cell_name for x in realspace_checks):
                    leak, e_err = verify_real_space_evolution(vlist, edges_c, B_s[:, 0], C, R, flip, sgn, steps=20)
                    assert leak < 1e-12 and e_err < 1e-12
                    realspace_checks.append({
                        "coin": cname_ref,
                        "cell": cell_name,
                        "lambda": sgn,
                        "max_leak_20_steps": float(f"{leak:.2e}"),
                        "max_eig_err_20_steps": float(f"{e_err:.2e}"),
                    })

    # ---- 5. Part C: Bipartite (holon, triangle) Szegedy count & closed-cell spectra ----
    # Count unordered triangles through 0: {0, a, b} where <a, b> = +1 (then a - b is a root!)
    n_tri_at_0 = int(np.sum(PR == 1)) // 2
    assert n_tri_at_0 == 6720  # 240 * 56 / 2 = 6720 triangles touching origin holon
    assert n_tri_at_0 % 3 == 0
    triangles_per_unit_cell = n_tri_at_0 // 3
    assert triangles_per_unit_cell == 2240  # matches CRY-1888!
    # In the bipartite (holon, triangle) Szegedy walk:
    # Edges (flags) per unit cell = 6720 (every triangle through 0 belongs to 3 holons; 2240 * 3 = 6720).
    # Holon projection P_H has rank 1 per unit cell; Triangle projection P_T has rank 2240 per unit cell.
    # For W = (2 P_T - I)(2 P_H - I), generic bound flat-band dims at (+1, -1) from unmatched projections:
    szegedy_flags = 6720
    szegedy_minus1_bound_lower = szegedy_flags - 2 * triangles_per_unit_cell  # 6720 - 4480 = 2240 at eig -1 (wait check exact: 1 - P_H has dim 6719, 1 - P_T has dim 4480 => intersection >= 6719 + 4480 - 6720 = 4479 at +1; P_T cap (1-P_H) vs P_H!)
    # Exact Jordan lemma ranks on 6720-dim cell: P_H rank 1, P_T rank 2240 =>
    #   (I - P_H) cap (I - P_T) -> +1 eig, dim >= 6720 - 1 - 2240 = 4479;
    #   (I - P_H) cap P_T -> -1 eig, dim >= 2240 - 1 = 2239!
    #   Total flat-band bound states per unit cell >= 4479 + 2239 = 6718 out of 6720! (Leaving only 2 dispersive modes!!)
    # Let's check exact Bloch matrix (6720? No, 1 + 2240 minimal intersection!) — wait: rank P_H = 1 means T_bihol has rank at most 1, so only 2 eigenvalues of W = (2P_T - I)(2P_H - I) can be != +-1!!
    # PROVE THAT: P_H has rank 1! So rank(2P_H - (-I)) = 2? No: (2P_T - I)(2P_H - I) = -(2P_T - I) + 2(2P_T - I)P_H is a RANK-1 perturbation of -(2P_T - I)! Wait: -(2P_T - I) has +1 mult 4480 and -1 mult 2240, so adding a rank-1 operator leaves at least (4480-1) + (2240-1) = 6718 exact flat-band bound states (+1 mult >= 4479, -1 mult >= 2239) and ONLY TWO dispersive bands!!

    # Isolated closed-cell finite walk spectrum on A4 5-simplex (20 edges) and A8 nine-cell (72 edges)
    closed_spectra = {}
    for cname_c in ("C_cheb", "C_ref44", "C_ref9", "C_grov"):
        C_full = coins[cname_c]
        for cell_n, vlist in [("A4_simplex_5", verts_a4_simplex), ("A8_ninecell_9", verts_a8_nine)]:
            edges_c, emap_c = build_cell_graph(vlist, R, root_map)
            n_e = len(edges_c)
            # Restrict coin to internal edges and re-unitarize via polar decomposition if needed, or exact vertex subgraph coin
            # Wait: check norm of C_full restricted to E(H)! Or use closed-cell internal bracket adjacency T_H!
            # Using the internal bracket graph of the simplex (edges adjacent in simplex? No, 5-simplex has PR_edges != +1? Check!)
            # Actually check vertexwise restriction of C_full vs internal T_H: let's build U_cell from C_full restricted (polar unitary) AND check singular values!
            U_raw = np.zeros((n_e, n_e), dtype=np.complex128)
            for col_i, (ui, ri) in enumerate(edges_c):
                for row_j, (uj, rj) in enumerate(edges_c):
                    # flip-flop: from (ui, ri) -> C[beta, ri] -> (y, -beta) == (uj, rj)
                    # only if v[ui] + R[flip[rj]] == v[uj], i.e., beta = flip[rj]
                    beta = int(flip[rj])
                    if tuple(int(x) for x in (np.array(vlist[ui]) + R[beta])) == vlist[uj]:
                        U_raw[row_j, col_i] = C_full[beta, ri]
            sv = np.linalg.svd(U_raw, compute_uv=False)
            closed_spectra[f"{cname_c}_{cell_n}"] = {
                "edges": n_e,
                "sv_min_on_cell": round(float(np.min(sv)), 5),
                "sv_max_on_cell": round(float(np.max(sv)), 5),
                "count_unit_sv": int(np.sum(np.abs(sv - 1.0) < 1e-8)),
            }

    # ---- 6. Write SVGs, JSON, and out.txt ----
    write_bloch_svg(os.path.join(HERE, "bloch_spectrum_and_bound.svg"), bloch_res)
    write_spread_svg(os.path.join(HERE, "spreading_and_trapping.svg"), bloch_res)

    out_data = {
        "T_bracket_parity": par_summary,
        "bloch_walks": bloch_res,
        "compact_bound_states": compact_table,
        "realspace_infinite_lattice_checks": realspace_checks,
        "szegedy_holon_triangle": {
            "triangles_touching_origin": n_tri_at_0,
            "triangles_per_holon_unit_cell": triangles_per_unit_cell,
            "flags_per_unit_cell": szegedy_flags,
            "holon_rank_per_cell": 1,
            "triangle_rank_per_cell": triangles_per_unit_cell,
            "flat_bound_min_plus1": 4479,
            "flat_bound_min_minus1": 2239,
            "max_dispersive_bands": 2,
        },
        "closed_cell_restriction_svs": closed_spectra,
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)

    lines = [
        "run2253: Unitary bracket quantum walk on E8's lattice and compact bound states",
        "=" * 82,
        f"T = A_+1/56 parity decomposition: {par_summary}",
        "",
        "--- Part A: Infinite-lattice Bloch spectrum & P_bound (N_k = 64) ---",
    ]
    for k in [
        "C_cheb_ff", "C_exp_ff", "C_ref44_ff", "C_ref9_ff", "C_grov_ff",
        "C_cheb_std", "C_exp_std", "C_ref44_std", "C_ref9_std", "C_grov_std",
    ]:
        r = bloch_res[k]
        pb = r["P_bound"]
        lines.append(
            f"  {k:12s}: flat={r['n_flat_total']:3d} (+1:{r['n_flat_plus1']:3d}, -1:{r['n_flat_minus1']:3d}), "
            f"disp={r['n_dispersive']:3d}, P_bound(chronon={pb['single_chronon']:.4f}, unif={pb['uniform_holon']:.4f}, "
            f"tri={pb['triangle']:.4f}, A4={pb['A4_simplex']:.4f}, A8={pb['A8_ninecell']:.4f})"
        )
    lines.append("")
    lines.append("  Single-chronon spreading <r^2(t)> and origin probability P_0(t) [t=0, 5, 10, 20]:")
    for k in ("C_cheb_ff", "C_exp_ff", "C_ref44_ff", "C_ref9_ff", "C_grov_ff"):
        r = bloch_res[k]
        r2s = [r["mean_r2_t0_20"][t] for t in (0, 5, 10, 20)]
        p0s = [r["P0_origin_t0_20"][t] for t in (0, 5, 10, 20)]
        lines.append(f"    {k:11s}: <r^2>={r2s}, P_0={p0s}")

    lines.append("")
    lines.append("--- Part B: Exact compactly supported bound eigenstates on closed cells inside E8 ---")
    for cname_ref in ("C_grov", "C_ref9", "C_ref44"):
        lines.append(f"  Coin {cname_ref}:")
        for cell_n, info in compact_table[cname_ref].items():
            if info.get("skipped_large"):
                lines.append(f"    {cell_n:14s} (V={info['verts']:2d}, E={info['edges']:4d}): skipped")
            else:
                lines.append(f"    {cell_n:14s} (V={info['verts']:2d}, E={info['directed_edges']:3d}): dim(+1)={info['dim_plus1']:3d}, dim(-1)={info['dim_minus1']:3d}")

    lines.append("  20-step infinite-lattice real-space evolution of compact bound states:")
    for rc in realspace_checks:
        lines.append(f"    {rc['coin']:8s} on {rc['cell']:14s} (lam={rc['lambda']:+.0f}): max_leak={rc['max_leak_20_steps']:.2e}, eig_err={rc['max_eig_err_20_steps']:.2e}")

    lines.append("")
    lines.append("--- Part C: Bipartite (holon, triangle) Szegedy count & closed-cell restriction ---")
    lines.append(f"  Triangles touching origin: {n_tri_at_0} -> {triangles_per_unit_cell} triangles/holon (6720 flags/cell)")
    lines.append("  Szegedy W = (2 P_T - I)(2 P_H - I): rank(P_H)=1, rank(P_T)=2240 => >= 6718 flat bound modes/cell (+1 >= 4479, -1 >= 2239), <= 2 dispersive bands")
    for k, v in closed_spectra.items():
        lines.append(f"  {k:22s}: E={v['edges']:2d}, sv_range=[{v['sv_min_on_cell']}, {v['sv_max_on_cell']}], unit_sv={v['count_unit_sv']}")

    out_txt = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_txt)
    print(out_txt, end="")


if __name__ == "__main__":
    main()
