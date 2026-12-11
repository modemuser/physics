"""run2248: forward projection of candidate grids vs 3D hydrogen density (Step 3).

Tests Reading 5 (hexagonal grid on V3), Addendum 2 (5-fold quasicrystal on V_{5,1} via v_C4),
and the 6D E8 ball via Pi5 = Phi5^-1 o P_V4 against hydrogen 1s and 2s 3D densities.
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


def inertia_ratios(pts: np.ndarray, weights: np.ndarray | None = None) -> list[float]:
    if weights is None:
        w = np.ones(len(pts), dtype=np.float64)
    else:
        w = np.asarray(weights, dtype=np.float64)
    w = w / np.sum(w)
    mean = np.sum(pts * w[:, None], axis=0)
    d = pts - mean[None, :]
    cov = (d * w[:, None]).T @ d
    vals = np.sort(np.maximum(np.linalg.eigvalsh(cov), 0.0))
    if vals[-1] < 1e-15:
        return [0.0, 0.0, 0.0]
    return [float(vals[0] / vals[-1]), float(vals[1] / vals[-1]), 1.0]


def radial_comparison(pts: np.ndarray, weights: np.ndarray | None = None, n_bins: int = 24, r_max: float | None = None) -> dict:
    """Compare weighted radial distribution P(r) against hydrogen 1s and 2s."""
    w = np.ones(len(pts), dtype=np.float64) if weights is None else np.asarray(weights, dtype=np.float64)
    w = w / np.sum(w)
    radii = np.linalg.norm(pts, axis=1)
    mean_r = float(np.sum(w * radii))
    rmax = float(np.max(radii)) * 1.05 if r_max is None else r_max
    if rmax < 1e-9:
        rmax = 1.0
    edges = np.linspace(0.0, rmax, n_bins + 1)
    centers = 0.5 * (edges[:-1] + edges[1:])
    dr = edges[1] - edges[0]
    hist, _ = np.histogram(radii, bins=edges, weights=w)
    P_sim = hist / (dr * np.sum(hist) + 1e-15)

    def eval_hydrogen(a_b: float) -> dict:
        P1s = 4.0 * (centers ** 2 / a_b ** 3) * np.exp(-2.0 * centers / a_b)
        P2s = (centers ** 2 / (8.0 * a_b ** 3)) * ((2.0 - centers / a_b) ** 2) * np.exp(-centers / a_b)
        P1s /= (np.sum(P1s) * dr + 1e-15)
        P2s /= (np.sum(P2s) * dr + 1e-15)
        cos_1s = float(np.dot(P_sim, P1s) / (np.linalg.norm(P_sim) * np.linalg.norm(P1s) + 1e-15))
        cos_2s = float(np.dot(P_sim, P2s) / (np.linalg.norm(P_sim) * np.linalg.norm(P2s) + 1e-15))
        l1_1s = float(np.sum(np.abs(P_sim - P1s)) * dr)
        return {"a_B": float(a_b), "cos_1s": cos_1s, "l1_1s": l1_1s, "cos_2s": cos_2s, "P1s": P1s, "P2s": P2s}

    # Matched 1s scale: <r>_1s = 1.5 * a_B => a_B = mean_r / 1.5
    ab_matched = max(mean_r / 1.5, 1e-6)
    res_matched = eval_hydrogen(ab_matched)
    res_ab8 = eval_hydrogen(8.0)
    return {
        "mean_r": mean_r,
        "max_r": float(np.max(radii)),
        "centers": centers,
        "P_sim": P_sim,
        "matched_1s": {k: v for k, v in res_matched.items() if not isinstance(v, np.ndarray)},
        "fixed_aB8": {k: v for k, v in res_ab8.items() if not isinstance(v, np.ndarray)},
        "P1s_matched": res_matched["P1s"],
    }


def write_svg_radial(path: str, curves: list[tuple[np.ndarray, np.ndarray, str, str, bool]]) -> None:
    """Plot radial densities P(r) normalized against r / mean_r."""
    W, H = 760, 460
    pl, pr, pt, pb = 68, 28, 54, 72
    pw, ph = W - pl - pr, H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Forward 3D radial distributions P(r) vs hydrogen 1s (rescaled by mean r)</text>',
        f'<line x1="{pl}" y1="{pt+ph}" x2="{pl+pw}" y2="{pt+ph}" stroke="#333" stroke-width="1.2"/>',
        f'<line x1="{pl}" y1="{pt}" x2="{pl}" y2="{pt+ph}" stroke="#333" stroke-width="1.2"/>',
        f'<text x="{pl+pw/2}" y="{H-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">r / &lt;r&gt; (hydrogen 1s peaks at r/&lt;r&gt; = 2/3)</text>',
    ]
    x_max = 2.6
    y_max = 1.45
    for r_norm, P_norm, color, label, dashed in curves:
        pts_str = []
        for rv, pv in zip(r_norm, P_norm):
            if rv > x_max:
                continue
            sx = pl + (rv / x_max) * pw
            sy = pt + ph - (min(pv, y_max) / y_max) * ph
            pts_str.append(f"{sx:.2f},{sy:.2f}")
        dash_attr = ' stroke-dasharray="6,4"' if dashed else ""
        lines.append(f'<polyline fill="none" stroke="{color}" stroke-width="2.2"{dash_attr} points="{" ".join(pts_str)}"/>')
    lx, ly = pl + 16, pt + 14
    for _, _, color, label, dashed in curves:
        dash_attr = ' stroke-dasharray="6,4"' if dashed else ""
        lines.append(f'<line x1="{lx}" y1="{ly}" x2="{lx+24}" y2="{ly}" stroke="{color}" stroke-width="2.4"{dash_attr}/>')
        lines.append(f'<text x="{lx+30}" y="{ly+4}" font-family="system-ui, sans-serif" font-size="11.5" fill="#222">{label}</text>')
        ly += 18
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_svg_slices(path: str, panels: list[tuple[str, np.ndarray, list[float]]]) -> None:
    """Three-panel xy vs xz scatter plot comparing 3D shapes."""
    W, H = 900, 480
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="24" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Forward 3D space shapes (top: x-y, bottom: x-z principal axes)</text>',
    ]
    pw = 260
    gap = 25
    x0 = 35
    for idx, (title, pts, ratios) in enumerate(panels):
        cx = x0 + idx * (pw + gap) + pw / 2.0
        # Rotate into principal axes so x is longest, z is shortest
        c = pts - np.mean(pts, axis=0)
        vals, vecs = np.linalg.eigh(c.T @ c)
        p_rot = c @ vecs[:, ::-1]  # col 0 largest, col 2 smallest
        rmax = max(float(np.max(np.abs(p_rot))), 1e-6) * 1.1
        scale = (pw * 0.43) / rmax
        lines.append(f'<text x="{cx:.1f}" y="48" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" font-weight="600" fill="#222">{title}</text>')
        lines.append(f'<text x="{cx:.1f}" y="64" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11" fill="#555">ratios: {ratios[0]:.3f} : {ratios[1]:.3f} : 1.000</text>')
        for row_idx, (c_y, cy) in enumerate(((1, 165.0), (2, 365.0))):
            lines.append(f'<rect x="{cx - pw/2:.1f}" y="{cy - 92:.1f}" width="{pw}" height="184" fill="#ffffff" stroke="#ddd8ce"/>')
            lines.append('<g fill="#1d3557" fill-opacity="0.72">')
            # Downsample if huge for crisp SVG
            step = max(1, len(p_rot) // 900)
            for p in p_rot[::step]:
                sx = cx + p[0] * scale
                sy = cy - p[c_y] * scale
                lines.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="1.8"/>')
            lines.append("</g>")
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    # ---- 1. Exact operators from E8 / W / C4 ----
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
    poly = lambda fn: sum((sp.Rational(fn(t), 30) * POW[t] for t in range(30)), sp.zeros(8, 8))
    P1 = poly(lambda t: 1)
    P2 = poly(lambda t: (-1) ** t)
    P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
    P5 = poly(lambda t: 4 if t % 5 == 0 else -1)
    PV4 = P1 + P2 + P3
    Winv = POW[29]
    K = (2 * (Ws + Winv) + sp.eye(8)) * P5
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
    still = [i for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)]
    B_A4 = sp.Matrix.hstack(*[col(R[i]) for i in find_A4(movers)])
    B_ST = sp.Matrix.hstack(*[col(R[i]) for i in find_A4(still)])
    G_A4 = B_A4.T * Cs * B_A4
    G_ST = B_ST.T * Cs * B_ST
    B8 = sp.Matrix.hstack(B_ST, B_A4)
    glue_vec = next(col(R[i]) for i in range(240)
                    if any(t.q == 5 for t in B8.inv() * col(R[i]))
                    and sip(B_ST * (B8.inv() * col(R[i]))[:4, :], B_ST * (B8.inv() * col(R[i]))[:4, :]) == sp.Rational(4, 5))
    g_coords = B8.inv() * glue_vec
    g_st_c = g_coords[:4, :]
    g_a4_c = g_coords[4:, :]

    # V3 basis (A2 roots)
    A2_idx = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    r1 = col(R[A2_idx[0]])
    r2 = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1][0]
    BV3 = sp.Matrix.hstack(r1, r2)

    # V4 basis and Phi5 -> Pi5
    b = col(BDAY)
    u2 = col((1, 2, 2, 3, 2, 2, 1, 1))
    r2w = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]
    BV4 = sp.Matrix.hstack(b, u2, r1, r2w)
    GV4 = BV4.T * Cs * BV4
    WV4 = sp.Matrix.hstack(*[GV4.inv() * (BV4.T * Cs * (Ws * BV4[:, j])) for j in range(4)])
    w0 = -sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])
    w3 = [WV4 ** j * w0 for j in range(3)]
    cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [
        sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]),
        sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0]),
    ]
    Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
    Pi5_mat = Phi5.inv() * GV4.inv() * BV4.T * Cs

    # v_C4
    C4 = sp.Matrix(tick.turn_of_four().tolist())
    vC4_mat = sp.Matrix.vstack(*[(b.T * Cs * (C4 ** j)) for j in range(4)])

    # 3D tau-space projection: s_tau(x) = (1/2) S2^T x
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_Pi5 = (S2.T / 2) * Pi5_mat  # 3 x 8
    Sp_vC4 = (S2.T / 2) * vC4_mat  # 3 x 8

    # Check exact ranks on V3 and V5
    rank_Pi5_V3 = int((Sp_Pi5 * BV3).rank())
    rank_Pi5_V5 = int((Sp_Pi5 * B_A4).rank())
    rank_vC4_V3 = int((Sp_vC4 * BV3).rank())
    rank_vC4_V5 = int((Sp_vC4 * B_A4).rank())
    assert rank_Pi5_V3 == 2 and rank_Pi5_V5 == 0
    assert rank_vC4_V3 == 2 and rank_vC4_V5 == 3

    # NumPy conversion & orthonormal frames
    C8_np = C8.astype(np.float64)
    W_np = WT.astype(np.float64)
    P51_np = np.array(P51.evalf(50).tolist(), dtype=np.float64)
    P52_np = np.array(P52.evalf(50).tolist(), dtype=np.float64)
    B_A4_np = np.array(B_A4.tolist(), dtype=np.float64)
    B_ST_np = np.array(B_ST.tolist(), dtype=np.float64)
    G_A4_np = np.array(G_A4.tolist(), dtype=np.float64)
    G_ST_np = np.array(G_ST.tolist(), dtype=np.float64)
    g_st_np = np.array([float(sp.Rational(x)) for x in g_st_c], dtype=np.float64)
    g_a4_np = np.array([float(sp.Rational(x)) for x in g_a4_c], dtype=np.float64)
    Sp_Pi5_np = np.array(Sp_Pi5.evalf(50).tolist(), dtype=np.float64)
    Sp_vC4_np = np.array(Sp_vC4.evalf(50).tolist(), dtype=np.float64)

    norm_e8 = lambda v: v / math.sqrt(float(v @ C8_np @ v))
    m0 = B_A4_np[:, 0]
    e1 = norm_e8(P51_np @ m0)
    e2 = norm_e8((W_np @ e1) - float((W_np @ e1) @ C8_np @ e1) * e1)
    f1 = norm_e8(P52_np @ m0)
    f2 = norm_e8((W_np @ f1) - float((W_np @ f1) @ C8_np @ f1) * f1)

    M51 = np.vstack([e1 @ C8_np @ B_A4_np, e2 @ C8_np @ B_A4_np])
    M52 = np.vstack([f1 @ C8_np @ B_A4_np, f2 @ C8_np @ B_A4_np])

    # Singular values of Sp_vC4 on V_{5,1}, V_{5,2}, V_5, V_3
    E51 = np.column_stack([e1, e2])
    E52 = np.column_stack([f1, f2])
    # Orthonormal basis of V_5 and V_3
    E5 = np.column_stack([e1, e2, f1, f2])
    v3_1 = norm_e8(np.array([int(x) for x in r1], dtype=np.float64))
    v3_2 = norm_e8((W_np @ v3_1) - float((W_np @ v3_1) @ C8_np @ v3_1) * v3_1)
    E3 = np.column_stack([v3_1, v3_2])
    sv_vC4_V51 = [float(x) for x in np.linalg.svd(Sp_vC4_np @ E51, compute_uv=False)]
    sv_vC4_V52 = [float(x) for x in np.linalg.svd(Sp_vC4_np @ E52, compute_uv=False)]
    sv_vC4_V5 = [float(x) for x in np.linalg.svd(Sp_vC4_np @ E5, compute_uv=False)]
    sv_vC4_V3 = [float(x) for x in np.linalg.svd(Sp_vC4_np @ E3, compute_uv=False)]

    # ---- 2. Forward Model 1: Hexagonal A2 grid on V3 (Reading 5) ----
    r1_np = np.array([int(x) for x in r1], dtype=np.float64)
    r2_np = np.array([int(x) for x in r2], dtype=np.float64)
    hex_pts = []
    for i in range(-6, 7):
        for j in range(-6, 7):
            v = i * r1_np + j * r2_np
            if float(v @ C8_np @ v) <= 72.0 + 1e-9:
                hex_pts.append(v)
    hex_pts = np.array(hex_pts, dtype=np.float64)
    hex_Pi5_3d = hex_pts @ Sp_Pi5_np.T
    hex_vC4_3d = hex_pts @ Sp_vC4_np.T
    # Smear each hexagonal grid point over the 240 roots of E8 (holon overlap)
    hex_smeared_Pi5 = (hex_pts[:, None, :] + R[None, :, :]).reshape(-1, 8) @ Sp_Pi5_np.T
    hex_smeared_vC4 = (hex_pts[:, None, :] + R[None, :, :]).reshape(-1, 8) @ Sp_vC4_np.T

    m1_res = {
        "grid_count": int(len(hex_pts)),
        "bare_Pi5_inertia_ratios": inertia_ratios(hex_Pi5_3d),
        "bare_vC4_inertia_ratios": inertia_ratios(hex_vC4_3d),
        "smeared_240_Pi5_inertia_ratios": inertia_ratios(hex_smeared_Pi5),
        "smeared_240_vC4_inertia_ratios": inertia_ratios(hex_smeared_vC4),
    }

    # ---- 3. Forward Model 2: 5-fold quasicrystal on V_{5,1} via v_C4 ----
    U_A4 = cholesky_upper(G_A4_np)
    R_scr, R_2 = 8.0, 1.0
    z_ints = enumerate_shifted_A4(U_A4, np.zeros(4), math.sqrt(R_scr ** 2 + R_2 ** 2))
    z_51 = z_ints @ M51.T
    z_52 = z_ints @ M52.T
    mask_qc = (np.sum(z_51 ** 2, axis=1) <= R_scr ** 2 + 1e-12) & (np.sum(z_52 ** 2, axis=1) <= R_2 ** 2 + 1e-12)
    qc_ints = z_ints[mask_qc]
    qc_51_r = np.linalg.norm(z_51[mask_qc], axis=1)
    qc_e8 = qc_ints @ B_A4_np.T
    qc_vC4_3d = qc_e8 @ Sp_vC4_np.T

    # Smeared over 20 movers vs 240 roots
    movers_mat = R[movers].astype(np.float64)
    qc_movers_3d = (qc_e8[:, None, :] + movers_mat[None, :, :]).reshape(-1, 8) @ Sp_vC4_np.T
    qc_240_3d = (qc_e8[:, None, :] + R[None, :, :].astype(np.float64)).reshape(-1, 8) @ Sp_vC4_np.T

    # Radial profiles for bare, exponential weight exp(-0.5*|q|), and modem share omega(q) = 1/(1+exp(|q|))
    w_exp = np.exp(-0.5 * qc_51_r)
    w_modem = 1.0 / (1.0 + np.exp(1.0 * qc_51_r))
    rc_qc_bare = radial_comparison(qc_vC4_3d)
    rc_qc_exp = radial_comparison(qc_vC4_3d, weights=w_exp)
    rc_qc_modem = radial_comparison(qc_vC4_3d, weights=w_modem)

    m2_res = {
        "qc_count": int(len(qc_e8)),
        "bare_inertia_ratios": inertia_ratios(qc_vC4_3d),
        "smeared_20_movers_inertia_ratios": inertia_ratios(qc_movers_3d),
        "smeared_240_roots_inertia_ratios": inertia_ratios(qc_240_3d),
        "bare_radial": {"mean_r": rc_qc_bare["mean_r"], "matched_1s": rc_qc_bare["matched_1s"], "fixed_aB8": rc_qc_bare["fixed_aB8"]},
        "exp_weight_radial": {"mean_r": rc_qc_exp["mean_r"], "matched_1s": rc_qc_exp["matched_1s"], "fixed_aB8": rc_qc_exp["fixed_aB8"]},
        "modem_weight_radial": {"mean_r": rc_qc_modem["mean_r"], "matched_1s": rc_qc_modem["matched_1s"], "fixed_aB8": rc_qc_modem["fixed_aB8"]},
    }

    # ---- 4. Forward Model 3: 6D E8 ball + Pi5 projection ----
    # Cross-check exact 2D V_{5,2}-disk area weight vs direct 6D point counting at R_perp = 2.0
    U_ST = cholesky_upper(G_ST_np)
    P3_np = np.array(P3.evalf(50).tolist(), dtype=np.float64)
    A2_r = R[[i for i in range(240) if np.allclose(P3_np @ R[i], R[i])][0]].astype(np.float64)
    v3_1_o = norm_e8(A2_r)
    v3_2_o = norm_e8((W_np @ v3_1_o) - float((W_np @ v3_1_o) @ C8_np @ v3_1_o) * v3_1_o)
    E_V4 = np.column_stack([norm_e8(BDAY.astype(np.float64)), norm_e8(np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.float64)), v3_1_o, v3_2_o])
    MV4 = E_V4.T @ C8_np @ B_ST_np

    def enumerate_V4_ball(R_perp: float):
        pts_3d, w_area, y_norms_sq = [], [], []
        for k in range(5):
            y_ints = enumerate_shifted_A4(U_ST, k * g_st_np, R_perp + 0.05)
            if len(y_ints) == 0:
                continue
            y_c = y_ints.astype(np.float64) + k * g_st_np[None, :]
            y_v4 = y_c @ MV4.T
            y_sq = np.sum(y_v4 ** 2, axis=1)
            keep = y_sq <= R_perp ** 2 + 1e-12
            y_e8 = (y_ints[keep] @ B_ST_np.T) + k * np.array([int(x) for x in glue_vec], dtype=np.float64)[None, :]
            y_3d = y_e8 @ Sp_Pi5_np.T
            for r3, ysq in zip(y_3d, y_sq[keep]):
                pts_3d.append(r3)
                w_area.append(math.pi * max(R_perp ** 2 - float(ysq), 0.0))
                y_norms_sq.append(float(ysq))
        return np.array(pts_3d), np.array(w_area), np.array(y_norms_sq)

    pts_b3, w_b3_area, ysq_b3 = enumerate_V4_ball(3.0)
    w_b3_exp = np.exp(-np.sqrt(ysq_b3) / 1.5)
    rc_b3_hard = radial_comparison(pts_b3, weights=w_b3_area)
    rc_b3_exp = radial_comparison(pts_b3, weights=w_b3_exp)

    # Cross-check disk area approximation vs exact 6D enumeration at R_perp = 2.0
    pts_b2, w_b2_area, _ = enumerate_V4_ball(2.0)
    rc_b2_area = radial_comparison(pts_b2, weights=w_b2_area)
    # Direct count at R_perp = 2.0, R_screen = 5.0
    direct_pts_3d = []
    for k in range(5):
        y_ints = enumerate_shifted_A4(U_ST, k * g_st_np, 2.05)
        if len(y_ints) == 0:
            continue
        y_c = y_ints.astype(np.float64) + k * g_st_np[None, :]
        y_sq = np.sum((y_c @ MV4.T) ** 2, axis=1)
        keep_y = y_sq <= 4.0 + 1e-12
        z_ints = enumerate_shifted_A4(U_A4, k * g_a4_np, math.sqrt(25.0 + 4.0))
        z_c = z_ints.astype(np.float64) + k * g_a4_np[None, :]
        z_51_sq = np.sum((z_c @ M51.T) ** 2, axis=1)
        z_52_sq = np.sum((z_c @ M52.T) ** 2, axis=1)
        keep_z = (z_51_sq <= 25.0 + 1e-12) & (z_52_sq <= 4.0 + 1e-12)
        z_52_sq_f = z_52_sq[keep_z]
        for yi, ysq_i in zip(y_ints[keep_y], y_sq[keep_y]):
            cnt = int(np.sum(z_52_sq_f <= 4.0 - ysq_i + 1e-12))
            if cnt > 0:
                y_e8_i = yi @ B_ST_np.T + k * np.array([int(x) for x in glue_vec], dtype=np.float64)
                r3_i = y_e8_i @ Sp_Pi5_np.T
                direct_pts_3d.extend([r3_i] * cnt)
    direct_pts_3d = np.array(direct_pts_3d)
    rc_b2_direct = radial_comparison(direct_pts_3d)

    m3_res = {
        "R_perp_3_sites": int(len(pts_b3)),
        "R_perp_3_inertia_ratios": inertia_ratios(pts_b3, weights=w_b3_area),
        "R_perp_3_exp_inertia_ratios": inertia_ratios(pts_b3, weights=w_b3_exp),
        "hard_ball_radial": {"mean_r": rc_b3_hard["mean_r"], "matched_1s": rc_b3_hard["matched_1s"], "fixed_aB8": rc_b3_hard["fixed_aB8"]},
        "exp_window_radial": {"mean_r": rc_b3_exp["mean_r"], "matched_1s": rc_b3_exp["matched_1s"], "fixed_aB8": rc_b3_exp["fixed_aB8"]},
        "R_perp_2_area_vs_direct_mean_r": [rc_b2_area["mean_r"], rc_b2_direct["mean_r"]],
        "R_perp_2_direct_count": int(len(direct_pts_3d)),
    }

    # ---- 5. SVGs & outputs ----
    write_svg_radial(
        os.path.join(HERE, "forward_radial.svg"),
        [
            (rc_b3_exp["centers"] / rc_b3_exp["mean_r"], rc_b3_exp["P1s_matched"] * rc_b3_exp["mean_r"], "#111111", "Exact hydrogen 1s", True),
            (rc_qc_bare["centers"] / rc_qc_bare["mean_r"], rc_qc_bare["P_sim"] * rc_qc_bare["mean_r"], "#2563eb", f"QC A4 via vC4 bare (cos={rc_qc_bare['matched_1s']['cos_1s']:.3f})", False),
            (rc_qc_exp["centers"] / rc_qc_exp["mean_r"], rc_qc_exp["P_sim"] * rc_qc_exp["mean_r"], "#dc2626", f"QC A4 via vC4 exp w (cos={rc_qc_exp['matched_1s']['cos_1s']:.3f})", False),
            (rc_b3_hard["centers"] / rc_b3_hard["mean_r"], rc_b3_hard["P_sim"] * rc_b3_hard["mean_r"], "#d97706", f"6D E8 ball via Pi5 (cos={rc_b3_hard['matched_1s']['cos_1s']:.3f})", False),
            (rc_b3_exp["centers"] / rc_b3_exp["mean_r"], rc_b3_exp["P_sim"] * rc_b3_exp["mean_r"], "#16a34a", f"6D E8 exp window via Pi5 (cos={rc_b3_exp['matched_1s']['cos_1s']:.3f})", False),
        ],
    )
    write_svg_slices(
        os.path.join(HERE, "forward_slices.svg"),
        [
            ("M1: Hex A2 + 240 roots (vC4)", hex_smeared_vC4, m1_res["smeared_240_vC4_inertia_ratios"]),
            ("M2: 5-fold QC A4 (vC4)", qc_vC4_3d, m2_res["bare_inertia_ratios"]),
            ("M3: 6D E8 ball R=3 (Pi5)", pts_b3, m3_res["R_perp_3_inertia_ratios"]),
        ],
    )

    summary = {
        "exact_ranks_in_3d": {
            "Pi5_on_V3": rank_Pi5_V3,
            "Pi5_on_V5": rank_Pi5_V5,
            "vC4_on_V3": rank_vC4_V3,
            "vC4_on_V5": rank_vC4_V5,
        },
        "singular_values_vC4_to_3d": {
            "V3": sv_vC4_V3,
            "V51_72deg": sv_vC4_V51,
            "V52_144deg": sv_vC4_V52,
            "V5_full": sv_vC4_V5,
        },
        "model_1_hex_V3": m1_res,
        "model_2_quasicrystal_V51_vC4": m2_res,
        "model_3_E8_6d_ball_Pi5": m3_res,
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("run2248: Forward projection of candidate grids vs 3D hydrogen density (Step 3)")
    print("=" * 72)
    print("Exact 3D spatial ranks:", summary["exact_ranks_in_3d"])
    print("Singular values of s_tau o v_C4:", {k: [round(x, 4) for x in v] for k, v in summary["singular_values_vC4_to_3d"].items()})
    print()
    print("Model 1 (Hexagonal A2 on V3):", m1_res)
    print("Model 2 (5-fold QC on V_{5,1} via v_C4):", m2_res)
    print("Model 3 (6D E8 ball via Pi5):", m3_res)


if __name__ == "__main__":
    main()
