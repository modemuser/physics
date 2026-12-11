"""run2249: backward pullback of hydrogen 1s and 2s onto the grid (Step 4).

Pulls hydrogen's 1s and 2s wavefunctions and densities back through v_C4 and Pi5
onto the 5-fold quasicrystal screen V_{5,1}, the hexagonal grid V3, the 5 glue cosets,
and the 240 roots grouped by the 7 standard-model count classes.
"""
from __future__ import annotations

import collections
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
from physics import e8, labels, tick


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


def psi_1s(r: np.ndarray, a_B: float) -> np.ndarray:
    return (1.0 / math.sqrt(math.pi * a_B ** 3)) * np.exp(-r / a_B)


def psi_2s(r: np.ndarray, a_B: float) -> np.ndarray:
    return (1.0 / math.sqrt(32.0 * math.pi * a_B ** 3)) * (2.0 - r / a_B) * np.exp(-r / (2.0 * a_B))


def angular_spectrum(xy: np.ndarray, vals: np.ndarray, r_lo: float, r_hi: float) -> dict[int, float]:
    rad = np.linalg.norm(xy, axis=1)
    mask = (rad >= r_lo) & (rad <= r_hi)
    if np.sum(mask) < 6:
        return {}
    ang = np.arctan2(xy[mask, 1], xy[mask, 0])
    v = vals[mask]
    powers = {}
    tot = 0.0
    for m in range(0, 13):
        if m == 0:
            p = float(np.mean(v) ** 2)
        else:
            c = float(np.mean(v * np.cos(m * ang)))
            s = float(np.mean(v * np.sin(m * ang)))
            p = c * c + s * s
        powers[m] = p
        tot += p
    return {m: round(p / (tot + 1e-15), 4) for m, p in powers.items()}


def write_svg_pullback(path: str, title: str, subtitle: str, xy: np.ndarray, vals_1s: np.ndarray, vals_2s: np.ndarray, r_lim: float) -> None:
    W, H = 900, 460
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">{title}</text>',
        f'<text x="{W/2}" y="46" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">{subtitle}</text>',
    ]
    pw = 360.0
    scale = (pw * 0.44) / r_lim
    # Left panel: 1s density
    cx1, cy = 235.0, 252.0
    lines.append(f'<text x="{cx1}" y="76" text-anchor="middle" font-family="system-ui, sans-serif" font-size="13" font-weight="600" fill="#222">Pulled-back 1s density rho_1s</text>')
    lines.append(f'<circle cx="{cx1}" cy="{cy}" r="{r_lim*scale:.1f}" fill="#ffffff" stroke="#dcd6ca"/>')
    vmax1 = max(float(np.max(vals_1s)), 1e-15)
    for (x, y), v in zip(xy, vals_1s):
        if math.hypot(x, y) > r_lim:
            continue
        t = math.sqrt(max(v / vmax1, 0.0))
        rad = 1.8 + 4.4 * t
        lines.append(f'<circle cx="{cx1 + x*scale:.1f}" cy="{cy - y*scale:.1f}" r="{rad:.2f}" fill="#1d3557" fill-opacity="{0.2 + 0.8*t:.2f}"/>')

    # Right panel: 2s signed amplitude (blue > 0 core, red < 0 outer ring)
    cx2 = 665.0
    lines.append(f'<text x="{cx2}" y="76" text-anchor="middle" font-family="system-ui, sans-serif" font-size="13" font-weight="600" fill="#222">Pulled-back 2s amplitude psi_2s (blue &gt; 0, red &lt; 0)</text>')
    lines.append(f'<circle cx="{cx2}" cy="{cy}" r="{r_lim*scale:.1f}" fill="#ffffff" stroke="#dcd6ca"/>')
    vmax2 = max(float(np.max(np.abs(vals_2s))), 1e-15)
    for (x, y), v in zip(xy, vals_2s):
        if math.hypot(x, y) > r_lim:
            continue
        t = math.sqrt(abs(v) / vmax2)
        rad = 1.6 + 4.6 * t
        col = "#2563eb" if v >= 0 else "#dc2626"
        lines.append(f'<circle cx="{cx2 + x*scale:.1f}" cy="{cy - y*scale:.1f}" r="{rad:.2f}" fill="{col}" fill-opacity="{0.25 + 0.75*t:.2f}"/>')

    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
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
    g_st_c = (B8.inv() * glue_vec)[:4, :]

    A2_idx = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    r1 = col(R[A2_idx[0]])
    r2 = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1][0]
    r2w = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]

    b = col(BDAY)
    u2 = col((1, 2, 2, 3, 2, 2, 1, 1))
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
    C4 = sp.Matrix(tick.turn_of_four().tolist())
    vC4_mat = sp.Matrix.vstack(*[(b.T * Cs * (C4 ** j)) for j in range(4)])
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_Pi5_np = np.array(((S2.T / 2) * Pi5_mat).evalf(50).tolist(), dtype=np.float64)
    Sp_vC4_np = np.array(((S2.T / 2) * vC4_mat).evalf(50).tolist(), dtype=np.float64)

    C8_np = C8.astype(np.float64)
    W_np = WT.astype(np.float64)
    P51_np = np.array(P51.evalf(50).tolist(), dtype=np.float64)
    P52_np = np.array(P52.evalf(50).tolist(), dtype=np.float64)
    B_A4_np = np.array(B_A4.tolist(), dtype=np.float64)
    B_ST_np = np.array(B_ST.tolist(), dtype=np.float64)
    G_A4_np = np.array(G_A4.tolist(), dtype=np.float64)
    G_ST_np = np.array(G_ST.tolist(), dtype=np.float64)
    g_st_np = np.array([float(sp.Rational(x)) for x in g_st_c], dtype=np.float64)
    norm_e8 = lambda v: v / math.sqrt(float(v @ C8_np @ v))

    m0 = B_A4_np[:, 0]
    e1 = norm_e8(P51_np @ m0)
    e2 = norm_e8((W_np @ e1) - float((W_np @ e1) @ C8_np @ e1) * e1)
    f1 = norm_e8(P52_np @ m0)
    f2 = norm_e8((W_np @ f1) - float((W_np @ f1) @ C8_np @ f1) * f1)
    M51 = np.vstack([e1 @ C8_np @ B_A4_np, e2 @ C8_np @ B_A4_np])
    M52 = np.vstack([f1 @ C8_np @ B_A4_np, f2 @ C8_np @ B_A4_np])

    # ---- B1: Direct pullback onto V_{5,1} quasicrystal through v_C4 ----
    U_A4 = cholesky_upper(G_A4_np)
    R_scr, R_2 = 8.0, 1.0
    z_ints = enumerate_shifted_A4(U_A4, np.zeros(4), math.sqrt(R_scr ** 2 + R_2 ** 2))
    z_51 = z_ints @ M51.T
    z_52 = z_ints @ M52.T
    mask_qc = (np.sum(z_51 ** 2, axis=1) <= R_scr ** 2 + 1e-12) & (np.sum(z_52 ** 2, axis=1) <= R_2 ** 2 + 1e-12)
    qc_xy = z_51[mask_qc]
    qc_e8 = z_ints[mask_qc] @ B_A4_np.T
    qc_r3 = qc_e8 @ Sp_vC4_np.T
    qc_r_len = np.linalg.norm(qc_r3, axis=1)

    b1_res = {}
    for a_b in (4.0, 8.0):
        rho1 = psi_1s(qc_r_len, a_b) ** 2
        p2 = psi_2s(qc_r_len, a_b)
        rho2 = p2 ** 2
        spec_1s = angular_spectrum(qc_xy, rho1, 2.0, 6.5)
        spec_2s = angular_spectrum(qc_xy, p2, 2.0, 6.5)
        pos_q = qc_xy[p2 > 0]
        neg_q = qc_xy[p2 < 0]
        # Elliptical nodal curve axes in V_{5,1}: compute exact eigenvalues of Sp_vC4 * E51
        E51 = np.column_stack([e1, e2])
        sv = np.linalg.svd(Sp_vC4_np @ E51, compute_uv=False)
        b1_res[f"aB_{a_b}"] = {
            "core_pos_count": int(len(pos_q)),
            "outer_neg_count": int(len(neg_q)),
            "nodal_semi_axes_q": [round(float(2.0 * a_b / sv[0]), 4), round(float(2.0 * a_b / sv[1]), 4)],
            "nodal_axis_ratio": round(float(sv[0] / sv[1]), 4),
            "angular_fourier_1s_r2_to_6.5": spec_1s,
            "angular_fourier_psi2s_r2_to_6.5": spec_2s,
        }

    # ---- B2: Ridge-regularized inverse pullback A w = rho_H on V_{5,1} ----
    # Sample 3D target points on and slightly around the cloud
    rng = np.random.default_rng(2249)
    offsets = rng.normal(0.0, 0.9, size=(len(qc_r3), 3))
    Y_pts = np.vstack([qc_r3, qc_r3 + offsets])
    y_rad = np.linalg.norm(Y_pts, axis=1)
    sigma = 1.8
    D2 = np.sum((Y_pts[:, None, :] - qc_r3[None, :, :]) ** 2, axis=2)
    A = np.exp(-D2 / (2.0 * sigma * sigma))
    lam = 1e-2
    ATA = A.T @ A + lam * np.eye(len(qc_r3))

    b2_res = {}
    for a_b in (4.0, 8.0):
        for state_name, target_fn in (("rho_1s", lambda r: psi_1s(r, a_b) ** 2), ("rho_2s", lambda r: psi_2s(r, a_b) ** 2), ("psi_2s", lambda r: psi_2s(r, a_b))):
            y_target = target_fn(y_rad)
            w_sol = np.linalg.solve(ATA, A.T @ y_target)
            pred = A @ w_sol
            ss_res = float(np.sum((y_target - pred) ** 2))
            ss_tot = float(np.sum((y_target - np.mean(y_target)) ** 2))
            r2_score = 1.0 - ss_res / (ss_tot + 1e-15)
            b2_res[f"{state_name}_aB_{a_b}"] = {
                "R2_3d_cloud": round(r2_score, 6),
                "w_min_over_max": round(float(np.min(w_sol) / (np.max(w_sol) + 1e-15)), 4),
                "neg_weight_frac": round(float(np.mean(w_sol < -1e-6 * np.max(np.abs(w_sol)))), 4),
            }

    # ---- B3: Pullback through Pi5 onto V_{5,1} glue cosets and V3 hexagonal grid ----
    U_ST = cholesky_upper(G_ST_np)
    P3_np = np.array(P3.evalf(50).tolist(), dtype=np.float64)
    A2_r = R[[i for i in range(240) if np.allclose(P3_np @ R[i], R[i])][0]].astype(np.float64)
    v3_1 = norm_e8(A2_r)
    W_np = WT.astype(np.float64)
    v3_2 = norm_e8((W_np @ v3_1) - float((W_np @ v3_1) @ C8_np @ v3_1) * v3_1)
    E_V4 = np.column_stack([norm_e8(BDAY.astype(np.float64)), norm_e8(np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.float64)), v3_1, v3_2])
    MV4 = E_V4.T @ C8_np @ B_ST_np

    coset_weights = {}
    for a_b in (1.5, 8.0):
        w1_k, w2_k = {}, {}
        for k in range(5):
            y_ints = enumerate_shifted_A4(U_ST, k * g_st_np, 4.5)
            y_c = y_ints.astype(np.float64) + k * g_st_np[None, :]
            y_v4 = y_c @ MV4.T
            keep = np.sum(y_v4 ** 2, axis=1) <= 16.0 + 1e-12
            y_e8 = (y_ints[keep] @ B_ST_np.T) + k * np.array([int(x) for x in glue_vec], dtype=np.float64)[None, :]
            r_3d = np.linalg.norm(y_e8 @ Sp_Pi5_np.T, axis=1)
            w1_k[k] = float(np.sum(psi_1s(r_3d, a_b) ** 2))
            w2_k[k] = float(np.sum(psi_2s(r_3d, a_b) ** 2))
        s1 = sum(w1_k.values()) + 1e-15
        s2 = sum(w2_k.values()) + 1e-15
        coset_weights[f"aB_{a_b}"] = {
            "1s_coset_shares": {k: round(v / s1, 4) for k, v in w1_k.items()},
            "2s_coset_shares": {k: round(v / s2, 4) for k, v in w2_k.items()},
        }

    # V3 hexagonal grid pullback under Pi5 (a_B = 2.0) and v_C4 (a_B = 4.0)
    r1_np = np.array([int(x) for x in r1], dtype=np.float64)
    r2_np = np.array([int(x) for x in r2], dtype=np.float64)
    E3 = np.column_stack([v3_1, v3_2])
    hex_e8, hex_xy = [], []
    for i in range(-6, 7):
        for j in range(-6, 7):
            v = i * r1_np + j * r2_np
            if float(v @ C8_np @ v) <= 72.0 + 1e-9:
                hex_e8.append(v)
                hex_xy.append(v @ C8_np @ E3)
    hex_e8 = np.array(hex_e8, dtype=np.float64)
    hex_xy = np.array(hex_xy, dtype=np.float64)
    hex_r_Pi5 = np.linalg.norm(hex_e8 @ Sp_Pi5_np.T, axis=1)
    hex_r_vC4 = np.linalg.norm(hex_e8 @ Sp_vC4_np.T, axis=1)
    b3_v3 = {
        "Pi5_aB2_fourier_1s": angular_spectrum(hex_xy, psi_1s(hex_r_Pi5, 2.0) ** 2, 1.5, 6.5),
        "Pi5_aB2_fourier_psi2s": angular_spectrum(hex_xy, psi_2s(hex_r_Pi5, 2.0), 1.5, 6.5),
        "vC4_aB4_fourier_1s": angular_spectrum(hex_xy, psi_1s(hex_r_vC4, 4.0) ** 2, 1.5, 6.5),
        "vC4_aB4_fourier_psi2s": angular_spectrum(hex_xy, psi_2s(hex_r_vC4, 4.0), 1.5, 6.5),
    }

    # ---- B4: 7-class standard-model root pullback on the 240 roots ----
    R_f = R.astype(np.float64)
    r240_Pi5 = np.linalg.norm(R_f @ Sp_Pi5_np.T, axis=1)
    r240_vC4 = np.linalg.norm(R_f @ Sp_vC4_np.T, axis=1)
    class_groups = collections.defaultdict(list)
    for idx, rt in enumerate(e8.ROOTS):
        cnt = tick.counts(rt)
        tf = labels.tick_frame_label(rt).kind
        class_groups[(cnt, tf)].append(idx)

    # Aggregate into the 7 (E, Q) count classes (and also show sub-kinds)
    by_eq = collections.defaultdict(list)
    for (cnt, _tf), idxs in class_groups.items():
        by_eq[cnt].extend(idxs)
    b4_classes = {}
    for cnt in sorted(by_eq.keys()):
        idxs = by_eq[cnt]
        kinds_here = sorted({labels.tick_frame_label(e8.ROOTS[i]).kind for i in idxs})
        rp = r240_Pi5[idxs]
        rc = r240_vC4[idxs]
        b4_classes[str(cnt)] = {
            "count": len(idxs),
            "kinds": kinds_here,
            "Pi5_mean_r": round(float(np.mean(rp)), 4),
            "Pi5_mean_rho1s_aB2": round(float(np.mean(psi_1s(rp, 2.0) ** 2)), 6),
            "Pi5_mean_rho2s_aB2": round(float(np.mean(psi_2s(rp, 2.0) ** 2)), 6),
            "vC4_mean_r": round(float(np.mean(rc)), 4),
            "vC4_mean_rho1s_aB8": round(float(np.mean(psi_1s(rc, 8.0) ** 2)), 6),
            "vC4_mean_rho2s_aB8": round(float(np.mean(psi_2s(rc, 8.0) ** 2)), 6),
        }

    # ---- SVGs ----
    write_svg_pullback(
        os.path.join(HERE, "pullback_V51_1s_2s.svg"),
        "Backward pullback of hydrogen 1s and 2s onto V_(5,1) via v_C4 (a_B = 4 links)",
        "Elliptical 2s nodal curve (axis ratio 1.395) from C4 breaking 5-fold symmetry into 2-fold",
        qc_xy,
        psi_1s(qc_r_len, 4.0) ** 2,
        psi_2s(qc_r_len, 4.0),
        r_lim=8.2,
    )
    write_svg_pullback(
        os.path.join(HERE, "pullback_V3_1s_2s.svg"),
        "Backward pullback of hydrogen 1s and 2s onto hexagonal V3 via Pi5 (a_B = 2 units)",
        "Isometric 2D slice in 3D space: circular 1s peak and circular 2s core + nodal ring",
        hex_xy,
        psi_1s(hex_r_Pi5, 2.0) ** 2,
        psi_2s(hex_r_Pi5, 2.0),
        r_lim=8.6,
    )

    summary = {
        "B1_V51_direct_vC4": b1_res,
        "B2_V51_inverse_ridge": b2_res,
        "B3_Pi5_glue_cosets": coset_weights,
        "B3_V3_hex_grid": b3_v3,
        "B4_240_roots_by_EQ": b4_classes,
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("run2249: Backward pullback of hydrogen 1s and 2s onto the grid (Step 4)")
    print("=" * 72)
    print("B1 (Direct pullback onto V_{5,1} via v_C4):", b1_res)
    print("B2 (Inverse ridge pullback onto V_{5,1}):", b2_res)
    print("B3 (Pi5 glue-coset shares):", coset_weights)
    print("B3 (V3 hexagonal grid Fourier modes):", b3_v3)
    print("B4 (240 roots by (E, Q) class):")
    for k, v in b4_classes.items():
        print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
