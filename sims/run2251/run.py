"""run2251: Screen dynamics on E8: golden cat map Sigma = I + W + W^-1 vs bracket triangle.

Tests dynamical Rule 1 (Sigma unfolded on E8 and folded as a 4D golden cat map on V5/A4)
and control Rule 2 (E8 bracket triangle: two roots in, sum out) across:
  (a) decay of correlations in the hidden plane V_(5,2),
  (b) 3D shape evolution under Pi5 and v_C4 (whether the 4:1:1 cigar rounds off),
  (c) returns and periodic orbits (compared against W's period 30).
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


def inertia_metrics(pts: np.ndarray, weights: np.ndarray | None = None) -> dict:
    """Centered covariance eigenvalues, 3D axis ratios (lambda_1<=lambda_2<=lambda_3)/lambda_3, sphericity."""
    if len(pts) == 0:
        return {"evals": [0.0, 0.0, 0.0], "ratios": [0.0, 0.0, 0.0], "sphericity": 0.0, "rms": 0.0}
    if weights is None:
        w = np.ones(len(pts), dtype=np.float64) / len(pts)
    else:
        w = np.asarray(weights, dtype=np.float64)
        s = float(np.sum(w))
        if s < 1e-18:
            return {"evals": [0.0, 0.0, 0.0], "ratios": [0.0, 0.0, 0.0], "sphericity": 0.0, "rms": 0.0}
        w = w / s
    mean = np.sum(pts * w[:, None], axis=0)
    d = pts - mean[None, :]
    cov = (d * w[:, None]).T @ d
    vals = np.sort(np.maximum(np.linalg.eigvalsh(cov), 0.0))
    rms = float(math.sqrt(max(float(np.sum(w * np.sum(pts * pts, axis=1))), 0.0)))
    if vals[-1] < 1e-15:
        return {"evals": [0.0, 0.0, 0.0], "ratios": [0.0, 0.0, 0.0], "sphericity": 0.0, "rms": rms}
    ratios = [float(vals[0] / vals[-1]), float(vals[1] / vals[-1]), 1.0]
    sph = float((ratios[0] * ratios[1]) ** (1.0 / 3.0))
    return {
        "evals": [round(float(x), 6) for x in vals],
        "ratios": [round(float(x), 5) for x in ratios],
        "sphericity": round(sph, 5),
        "rms": round(rms, 5),
    }


def voronoi_reduce_A4(pts_v5: np.ndarray, lat_pool: np.ndarray) -> np.ndarray:
    """Shift V5 points into the A4 Voronoi cell around 0 using precomputed nearby A4 vectors."""
    # For each row x in pts_v5, subtract the nearest v in lat_pool in Euclidean R^8 norm
    # Batch in chunks for low memory
    out = np.empty_like(pts_v5)
    pool_n2 = np.sum(lat_pool * lat_pool, axis=1)[None, :]  # (1, M)
    chunk = 1000
    for start in range(0, len(pts_v5), chunk):
        end = min(start + chunk, len(pts_v5))
        x = pts_v5[start:end]
        d2 = np.sum(x * x, axis=1)[:, None] + pool_n2 - 2.0 * (x @ lat_pool.T)
        idx = np.argmin(d2, axis=1)
        out[start:end] = x - lat_pool[idx]
    return out


def build_voronoi_pool(B_A4_cart_orth: np.ndarray) -> np.ndarray:
    """Generate small integer combinations of A4 basis vectors covering first few shells."""
    vecs = []
    for n0 in range(-3, 4):
        for n1 in range(-3, 4):
            for n2 in range(-3, 4):
                for n3 in range(-3, 4):
                    if abs(n0) + abs(n1) + abs(n2) + abs(n3) <= 5:
                        vecs.append((n0, n1, n2, n3))
    Z = np.array(vecs, dtype=np.float64)
    return Z @ B_A4_cart_orth.T


def write_decay_svg(
    path: str,
    t_cat: list[int],
    hid_unfolded: list[float],
    box_torus: list[float],
    smooth_torus: list[float],
    phi_m2t: list[float],
    t_brk: list[int],
    quad_brk: list[float],
    two_sevenths_t: list[float],
    dipole_brk: list[float],
) -> None:
    """Plot log10 hidden-plane correlation decay for Rule 1 vs Rule 2."""
    W, H = 780, 440
    pl, pr, pt, pb = 72, 28, 52, 68
    pw, ph = W - pl - pr, H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15" font-weight="600" fill="#1a1a1a">Hidden-plane V_(5,2) correlation decay: Rule 1 (Sigma / cat map) vs Rule 2 (bracket)</text>',
        f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>',
    ]
    tmax = 15
    ymin, ymax = -6.5, 0.2
    x_px = lambda t: pl + (t / tmax) * pw
    y_px = lambda lv: pt + (ymax - max(min(lv, ymax), ymin)) / (ymax - ymin) * ph

    for lv in [0, -1, -2, -3, -4, -5, -6]:
        yy = y_px(lv)
        lines.append(f'<line x1="{pl}" y1="{yy:.1f}" x2="{pl+pw}" y2="{yy:.1f}" stroke="#eee9de" stroke-width="1"/>')
        lines.append(f'<text x="{pl-8}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">1e{lv}</text>')
    for t in range(0, tmax + 1, 3):
        xx = x_px(t)
        lines.append(f'<line x1="{xx:.1f}" y1="{pt}" x2="{xx:.1f}" y2="{pt+ph}" stroke="#eee9de" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{t}</text>')

    def poly(ts: list[int], vals: list[float], color: str, dash: str = "", width: float = 2.0) -> None:
        pts = []
        for t, v in zip(ts, vals):
            if t > tmax:
                break
            av = abs(v)
            if av < 1e-12:
                continue
            pts.append(f"{x_px(t):.1f},{y_px(math.log10(av)):.1f}")
        if pts:
            da = f' stroke-dasharray="{dash}"' if dash else ""
            lines.append(f'<polyline fill="none" stroke="{color}" stroke-width="{width}"{da} points="{" ".join(pts)}"/>')

    poly(t_cat, phi_m2t, "#555555", "5,4", 1.7)
    poly(t_cat, hid_unfolded, "#1d3557", "", 2.3)
    poly(t_cat, box_torus, "#2a9d8f", "", 2.1)
    poly(t_cat, smooth_torus, "#e76f51", "", 2.0)
    poly(t_brk, two_sevenths_t, "#888888", "2,3", 1.6)
    poly(t_brk, quad_brk, "#7b2cbf", "", 2.2)
    poly(t_brk, dipole_brk, "#b5651d", "6,3", 1.9)

    legend = [
        ("#555555", "5,4", "theory phi^(-2t) (~0.382^t)"),
        ("#1d3557", "", "Rule 1A unfolded <|x_(5,2)|^2>"),
        ("#2a9d8f", "", "Rule 1B torus disc-box |C(t)|"),
        ("#e76f51", "", "Rule 1B torus cos(2pi c0) |C(t)|"),
        ("#888888", "2,3", "theory (2/7)^t (~0.286^t)"),
        ("#7b2cbf", "", "Rule 2A sym cloud quad var dev"),
        ("#b5651d", "6,3", "Rule 2A dipole cap |<x_(5,2)>|"),
    ]
    lx, ly = pl + pw - 238, pt + 14
    lines.append(f'<rect x="{lx-8}" y="{ly-10}" width="236" height="{len(legend)*18+12}" fill="#ffffff" fill-opacity="0.92" stroke="#ddd"/>')
    for idx, (col, dsh, lab) in enumerate(legend):
        yy = ly + 4 + idx * 18
        da = f' stroke-dasharray="{dsh}"' if dsh else ""
        lines.append(f'<line x1="{lx}" y1="{yy}" x2="{lx+22}" y2="{yy}" stroke="{col}" stroke-width="2.1"{da}/>')
        lines.append(f'<text x="{lx+28}" y="{yy+3.5}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">{lab}</text>')

    lines.append(f'<text x="{pl+pw/2}" y="{H-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">step t</text>')
    lines.append(f'<text x="18" y="{pt+ph/2}" text-anchor="middle" transform="rotate(-90 18 {pt+ph/2})" font-family="system-ui, sans-serif" font-size="12" fill="#333">normalized correlation / deviation (log10)</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_shape_svg(
    path: str,
    ts: list[int],
    pi5_sigma: list[list[float]],
    vc4_sigma: list[list[float]],
    vc4_torus: list[list[float]],
    pi5_brk: list[list[float]],
    vc4_brk: list[list[float]],
) -> None:
    """Plot 3D inertia ratios lambda_1/lambda_3 and lambda_2/lambda_3 over time t."""
    W, H = 780, 440
    pl, pr, pt, pb = 72, 28, 52, 68
    pw, ph = W - pl - pr, H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15" font-weight="600" fill="#1a1a1a">3D inertia axis ratios (lambda_1/lambda_3, lambda_2/lambda_3): cigar stays non-spherical</text>',
        f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>',
    ]
    tmax = 15
    x_px = lambda t: pl + (t / tmax) * pw
    y_px = lambda v: pt + (1.05 - v) / 1.08 * ph

    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = y_px(yv)
        lines.append(f'<line x1="{pl}" y1="{yy:.1f}" x2="{pl+pw}" y2="{yy:.1f}" stroke="#eee9de" stroke-width="1"/>')
        lines.append(f'<text x="{pl-8}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{yv:.2f}</text>')
    for t in range(0, tmax + 1, 3):
        xx = x_px(t)
        lines.append(f'<line x1="{xx:.1f}" y1="{pt}" x2="{xx:.1f}" y2="{pt+ph}" stroke="#eee9de" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{t}</text>')

    def curve(rats: list[list[float]], idx: int, col: str, dash: str = "") -> None:
        pts = [f"{x_px(t):.1f},{y_px(rats[t][idx]):.1f}" for t in range(min(len(rats), tmax + 1))]
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.1"{da} points="{" ".join(pts)}"/>')

    curve(pi5_sigma, 0, "#1d3557", "")
    curve(pi5_sigma, 1, "#1d3557", "4,3")
    curve(vc4_sigma, 1, "#e63946", "")
    curve(vc4_torus, 0, "#2a9d8f", "")
    curve(vc4_torus, 1, "#2a9d8f", "4,3")
    curve(pi5_brk, 0, "#7b2cbf", "")
    curve(vc4_brk, 0, "#d97706", "")

    legend = [
        ("#1d3557", "", "Rule 1A Pi5 ratio1 (=ratio2 -> 0 at t=1)"),
        ("#e63946", "", "Rule 1A v_C4 ratio2 -> 0 (line along b)"),
        ("#2a9d8f", "", "Rule 1B torus Voronoi v_C4 ratio1 (~0.24)"),
        ("#2a9d8f", "4,3", "Rule 1B torus Voronoi v_C4 ratio2 (~0.84)"),
        ("#7b2cbf", "", "Rule 2A sym cloud Pi5 ratio1 (=ratio2 -> 0.25)"),
        ("#d97706", "", "Rule 2A sym cloud v_C4 ratio1 (-> 0.50)"),
    ]
    lx, ly = pl + pw - 266, pt + 14
    lines.append(f'<rect x="{lx-8}" y="{ly-10}" width="264" height="{len(legend)*18+12}" fill="#ffffff" fill-opacity="0.92" stroke="#ddd"/>')
    for idx, (col, dsh, lab) in enumerate(legend):
        yy = ly + 4 + idx * 18
        da = f' stroke-dasharray="{dsh}"' if dsh else ""
        lines.append(f'<line x1="{lx}" y1="{yy}" x2="{lx+22}" y2="{yy}" stroke="{col}" stroke-width="2.1"{da}/>')
        lines.append(f'<text x="{lx+28}" y="{yy+3.5}" font-family="system-ui, sans-serif" font-size="10" fill="#222">{lab}</text>')

    lines.append(f'<text x="{pl+pw/2}" y="{H-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">step t (isotropic sphere would be 1.00 : 1.00 : 1.00)</text>')
    lines.append(f'<text x="18" y="{pt+ph/2}" text-anchor="middle" transform="rotate(-90 18 {pt+ph/2})" font-family="system-ui, sans-serif" font-size="12" fill="#333">axis ratio relative to largest axis</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    rng = np.random.default_rng(20261211)

    # ---- 1. Exact operators from E8, W, C4 ----
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)
    BDAY = np.array(tick.day_vector(), dtype=np.int64)
    C4 = np.array(tick.turn_of_four().tolist(), dtype=np.int64)
    u2_vec = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)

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
    Sigma_s = sp.eye(8) + Ws + Winv
    K = (2 * (Ws + Winv) + sp.eye(8)) * P5
    s5 = sp.sqrt(5)
    P51 = sp.Rational(1, 2) * (P5 + K / s5)
    P52 = sp.Rational(1, 2) * (P5 - K / s5)

    b_s = col(BDAY)
    u2_s = col(u2_vec)
    assert sip(u2_s, u2_s) == 2
    assert Sigma_s * b_s == 3 * b_s
    assert Sigma_s * u2_s == -u2_s
    assert Sigma_s * P3 == sp.zeros(8, 8)
    assert (Sigma_s ** 2 - Sigma_s - sp.eye(8)) * P5 == sp.zeros(8, 8)
    assert Sigma_s.T * Cs == Cs * Sigma_s

    # A4 basis in V5 and A4^still in V4
    def find_A4(ri: list[int]) -> list[int]:
        for a in ri:
            for b_ in [x for x in ri if PR[a, x] == -1]:
                for c_ in [x for x in ri if PR[a, x] == 0 and PR[b_, x] == -1]:
                    for d_ in [x for x in ri if PR[a, x] == 0 and PR[b_, x] == 0 and PR[c_, x] == -1]:
                        return [a, b_, c_, d_]
        raise RuntimeError("No A4 found")

    movers = [i for i in range(240) if P5 * col(R[i]) == col(R[i])]
    still = [i for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)]
    B_A4 = sp.Matrix.hstack(*[col(R[i]) for i in find_A4(movers)])
    B_ST = sp.Matrix.hstack(*[col(R[i]) for i in find_A4(still)])
    G_A4 = B_A4.T * Cs * B_A4
    Sig_A4 = G_A4.inv() * B_A4.T * Cs * Sigma_s * B_A4
    assert Sig_A4.det() == 1
    assert all(x.q == 1 for x in Sig_A4)
    Sig_A4_np = np.array([[int(Sig_A4[i, j]) for j in range(4)] for i in range(4)], dtype=np.int64)

    # Glue vector for E8 / (A4^still + A4)
    B8 = sp.Matrix.hstack(B_ST, B_A4)
    glue_idx = next(
        i for i in range(240)
        if any(t.q == 5 for t in B8.inv() * col(R[i]))
        and sip(B_ST * (B8.inv() * col(R[i]))[:4, :], B_ST * (B8.inv() * col(R[i]))[:4, :]) == sp.Rational(4, 5)
    )
    glue_coords = B8.inv() * col(R[glue_idx])
    glue_a4_num = [int((5 * glue_coords[4 + j]) % 5) for j in range(4)]
    # Check Sig_A4 on glue generator mod 5
    glue_img_mod5 = ((Sig_A4_np @ np.array(glue_a4_num)) % 5).tolist()
    glue_mult = next(m for m in range(1, 5) if [(m * x) % 5 for x in glue_a4_num] == glue_img_mod5)
    assert glue_mult == 3
    glue_period = 4  # 3^4 = 81 = 1 mod 5

    # Pi5 and v_C4 -> 3D tau-space
    A2_idx = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    r1 = col(R[A2_idx[0]])
    r2w = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]
    BV4 = sp.Matrix.hstack(b_s, u2_s, r1, r2w)
    GV4 = BV4.T * Cs * BV4
    WV4 = sp.Matrix.hstack(*[GV4.inv() * (BV4.T * Cs * (Ws * BV4[:, j])) for j in range(4)])
    w0 = -sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])
    w3 = [WV4 ** j * w0 for j in range(3)]
    cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [
        sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]),
        sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0]),
    ]
    Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
    Pi5_s = Phi5.inv() * GV4.inv() * BV4.T * Cs
    vC4_s = sp.Matrix.vstack(*[(b_s.T * Cs * (sp.Matrix(C4.tolist()) ** j)) for j in range(4)])
    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_Pi5_s = (S2.T / 2) * Pi5_s
    Sp_vC4_s = (S2.T / 2) * vC4_s

    # Exact isotropic covariances
    G_Pi5 = Sp_Pi5_s * Cs.inv() * Sp_Pi5_s.T
    G_vC4 = Sp_vC4_s * Cs.inv() * Sp_vC4_s.T
    assert sorted([sp.Rational(x) for x in G_Pi5.eigenvals().keys()]) == [1, 4]
    assert sorted([sp.Rational(x) for x in G_vC4.eigenvals().keys()]) == [4, 8]

    # Float matrices
    C8_np = C8.astype(np.float64)
    # Symmetrized Cholesky factor L_e8 so |v|_{E8}^2 = |L_e8 v|_2^2
    L_e8 = np.linalg.cholesky(C8_np).T  # C8 = L_e8.T @ L_e8
    Sigma_np = np.array(Sigma_s.tolist(), dtype=np.int64)
    W_np = WT.copy()
    P51_np = np.array(P51.evalf(50).tolist(), dtype=np.float64)
    P52_np = np.array(P52.evalf(50).tolist(), dtype=np.float64)
    P3_np = np.array(P3.evalf(50).tolist(), dtype=np.float64)
    Sp_Pi5_np = np.array(Sp_Pi5_s.evalf(50).tolist(), dtype=np.float64)
    Sp_vC4_np = np.array(Sp_vC4_s.evalf(50).tolist(), dtype=np.float64)
    B_A4_np = np.array(B_A4.tolist(), dtype=np.float64)

    norm_e8 = lambda v: v / math.sqrt(float(v @ C8_np @ v))
    m0 = B_A4_np[:, 0]
    e1 = norm_e8(P51_np @ m0)
    e2 = norm_e8((W_np @ e1) - float((W_np @ e1) @ C8_np @ e1) * e1)
    f1 = norm_e8(P52_np @ m0)
    f2 = norm_e8((W_np @ f1) - float((W_np @ f1) @ C8_np @ f1) * f1)
    proj_51 = lambda X: np.column_stack([X @ (C8_np @ e1), X @ (C8_np @ e2)])
    proj_52 = lambda X: np.column_stack([X @ (C8_np @ f1), X @ (C8_np @ f2)])

    phi = (1.0 + math.sqrt(5.0)) / 2.0

    # ---- 2. Enumerate exact E8 ball |x|^2 <= 4 (2401 points) ----
    # Norm-4 vectors in E8 = {r_a + r_b : <r_a, r_b> == 0}
    ball_set = {tuple([0] * 8)}
    for r in R:
        ball_set.add(tuple(int(t) for t in r))
    ia, ib = np.where(PR == 0)
    sums = R[ia] + R[ib]
    for row in sums:
        ball_set.add(tuple(int(t) for t in row))
    ball_4 = np.array(sorted(ball_set), dtype=np.int64)
    assert len(ball_4) == 2401
    norms2_b4 = np.sum((ball_4 @ C8) * ball_4, axis=1)
    assert set(norms2_b4.tolist()) == {0, 2, 4}

    zero_b_mask = (R @ (C8 @ BDAY)) == 0
    R_zero_b = R[zero_b_mask]
    R_movers = R[movers]

    # Pick anisotropic root alpha0 with largest |P_{5,2} alpha0|^2
    r_52_n2 = np.sum(proj_52(R.astype(np.float64)) ** 2, axis=1)
    alpha0_idx = int(np.argmax(r_52_n2))
    cap57_mask = PR[:, alpha0_idx] >= 1
    assert int(np.sum(cap57_mask)) == 57

    # ---- 3. Rule 1A: Unfolded Sigma on E8 & W baseline ----
    def run_unfolded_sigma(X0: np.ndarray, steps: int = 15) -> list[dict]:
        X0_f = X0.astype(np.float64)
        h0 = proj_52(X0_f)
        v0 = float(np.mean(np.sum(h0 * h0, axis=1)))
        hist = []
        X = X0.astype(object)  # exact arbitrary-precision Python ints!
        S_obj = Sigma_np.astype(object)
        for t in range(steps + 1):
            Xf = np.array(X.tolist(), dtype=np.float64)
            ht = proj_52(Xf)
            vt = float(np.mean(np.sum(ht * ht, axis=1)))
            autocorr = float(np.mean(np.sum(h0 * ht, axis=1))) / v0
            pi5_m = inertia_metrics(Xf @ Sp_Pi5_np.T)
            vc4_m = inertia_metrics(Xf @ Sp_vC4_np.T)
            hist.append({
                "t": t,
                "hid_var_ratio": vt / v0,
                "hid_autocorr": autocorr,
                "theory_phi_m2t": phi ** (-2 * t),
                "theory_mphi_mt": (-phi) ** (-t),
                "Pi5": pi5_m,
                "vC4": vc4_m,
            })
            X = X @ S_obj.T
        return hist

    r1a_roots = run_unfolded_sigma(R, 15)
    r1a_ball4 = run_unfolded_sigma(ball_4, 15)
    r1a_zerob = run_unfolded_sigma(R_zero_b, 15)
    r1a_a4 = run_unfolded_sigma(R_movers, 15)

    # W^t baseline on 57-root anisotropic cap (t = 0..30)
    W_cap_hist = []
    Xc = R[cap57_mask].astype(np.float64)
    h0_c = proj_52(Xc)
    v0_c = float(np.mean(np.sum(h0_c * h0_c, axis=1)))
    Wt_f = W_np.astype(np.float64)
    X_cur = Xc.copy()
    for t in range(31):
        ht = proj_52(X_cur)
        vt = float(np.mean(np.sum(ht * ht, axis=1)))
        ac = float(np.mean(np.sum(h0_c * ht, axis=1))) / v0_c
        W_cap_hist.append({
            "t": t,
            "hid_var_ratio": round(vt / v0_c, 6),
            "hid_autocorr": round(ac, 6),
            "Pi5": inertia_metrics(X_cur @ Sp_Pi5_np.T),
            "vC4": inertia_metrics(X_cur @ Sp_vC4_np.T),
        })
        if t == 30:
            assert np.allclose(X_cur, Xc)
        X_cur = X_cur @ Wt_f.T
    # Check exact period 30 of W on all 240 roots
    assert np.array_equal(np.linalg.matrix_power(W_np, 30), np.eye(8, dtype=np.int64))

    # Return classification across all 240 roots and 2401 ball points under Sigma
    def classify_returns(X_int: np.ndarray) -> dict:
        counts = {"fixed_0": 0, "killed_t1": 0, "period_2": 0, "preperiodic_2": 0, "escapes": 0}
        for v in X_int:
            v1 = Sigma_np @ v
            v2 = Sigma_np @ v1
            if np.all(v == 0):
                counts["fixed_0"] += 1
            elif np.all(v1 == 0):
                counts["killed_t1"] += 1
            elif np.array_equal(v2, v):
                counts["period_2"] += 1
            elif np.array_equal(Sigma_np @ v2, v1):
                counts["preperiodic_2"] += 1
            else:
                counts["escapes"] += 1
        return counts

    ret_roots = classify_returns(R)
    ret_ball4 = classify_returns(ball_4)

    # ---- 4. Rule 1B: Folded golden cat map on T^4 = V_5 / A_4 ----
    # Low-discrepancy ensemble on T^4 with irrational offset to avoid rational torsion lock
    grid_n = 12
    axes_1d = (np.arange(grid_n, dtype=np.float64) + 0.5) / grid_n - 0.5
    g0, g1, g2, g3 = np.meshgrid(axes_1d, axes_1d, axes_1d, axes_1d, indexing="ij")
    irrat_off = np.array([math.sqrt(2), math.sqrt(3), math.sqrt(5), math.sqrt(7)]) * 1e-5
    C_unif = np.column_stack([g0.ravel(), g1.ravel(), g2.ravel(), g3.ravel()]) + irrat_off[None, :]
    C_unif = (C_unif + 0.5) % 1.0 - 0.5  # 20736 points

    # Voronoi pool for intrinsic V5 / A4 torus cell shape
    B_A4_orth = B_A4_np.T @ L_e8.T  # wait: |B_A4 c|_{E8}^2 = |L_e8 B_A4 c|_2^2
    B_A4_euc = L_e8 @ B_A4_np       # (8, 4)
    vor_pool = build_voronoi_pool(B_A4_euc)

    def eval_torus_observables(C_pts: np.ndarray) -> dict:
        X_e8 = C_pts @ B_A4_np.T
        h_52 = proj_52(X_e8)
        r_52 = np.linalg.norm(h_52, axis=1)
        f_smooth = np.cos(2.0 * math.pi * C_pts[:, 0])
        f_hid0 = h_52[:, 0]
        f_cone = r_52
        f_box = (r_52 <= 0.45).astype(np.float64)
        return {"smooth": f_smooth, "hid0": f_hid0, "cone": f_cone, "box": f_box, "h_52": h_52}

    obs0 = eval_torus_observables(C_unif)
    means0 = {k: float(np.mean(v)) for k, v in obs0.items() if k != "h_52"}
    vars0 = {k: float(np.var(v)) for k, v in obs0.items() if k != "h_52"}

    # Dual Fourier wavevector stretching under Sig_A4^T
    k_vecs = np.eye(4, dtype=np.int64)
    fourier_norms = []
    C_cur = C_unif.copy()
    Sig_f = Sig_A4_np.astype(np.float64)
    torus_autocorr = []
    for t in range(16):
        obs_t = eval_torus_observables(C_cur)
        entry = {"t": t, "phi_m2t": phi ** (-2 * t)}
        for k in ("smooth", "hid0", "cone", "box"):
            c_t = float(np.mean((obs_t[k] - means0[k]) * (obs0[k] - means0[k]))) / vars0[k]
            entry[k] = round(c_t, 6)
        # Dual k-vector norm squared ratio
        kn = np.mean(np.sum(k_vecs.astype(np.float64) ** 2, axis=1))
        entry["dual_k_rms"] = round(math.sqrt(float(kn)), 4)
        fourier_norms.append(float(kn))
        torus_autocorr.append(entry)
        C_cur = (C_cur @ Sig_f.T + 0.5) % 1.0 - 0.5
        k_vecs = k_vecs @ Sig_A4_np

    # Localized torus patch (4000 pts in [-0.08, 0.08]^4) mixing & 3D v_C4 shape
    C_patch = rng.uniform(-0.08, 0.08, size=(4000, 4))
    patch_hist = []
    # Reference uniform fundamental cell vs Voronoi cell under v_C4
    X_unif_e8 = C_unif @ B_A4_np.T
    torus_fund_vc4 = inertia_metrics(X_unif_e8 @ Sp_vC4_np.T)
    X_vor_euc = voronoi_reduce_A4(C_unif @ B_A4_euc.T, vor_pool)
    X_vor_e8 = np.linalg.solve(L_e8, X_vor_euc.T).T
    torus_vor_vc4 = inertia_metrics(X_vor_e8 @ Sp_vC4_np.T)
    torus_vor_h52_var0 = float(np.mean(np.sum(proj_52(X_vor_e8) ** 2, axis=1)))

    C_p = C_patch.copy()
    for t in range(16):
        Xp_fund = C_p @ B_A4_np.T
        Xp_vor_euc = voronoi_reduce_A4(C_p @ B_A4_euc.T, vor_pool)
        Xp_vor = np.linalg.solve(L_e8, Xp_vor_euc.T).T
        h52_vor_var = float(np.mean(np.sum(proj_52(Xp_vor) ** 2, axis=1)))
        patch_hist.append({
            "t": t,
            "vor_hid_var_ratio_to_unif": round(h52_vor_var / torus_vor_h52_var0, 5),
            "fund_vC4": inertia_metrics(Xp_fund @ Sp_vC4_np.T),
            "vor_vC4": inertia_metrics(Xp_vor @ Sp_vC4_np.T),
        })
        C_p = (C_p @ Sig_f.T + 0.5) % 1.0 - 0.5

    # Exact Pisano periods pi(N) on (1/N) A4 / A4
    pisano = {}
    for N in [2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20]:
        M_mod = Sig_A4_np % N
        cur = np.eye(4, dtype=np.int64) % N
        for k in range(1, 200):
            cur = (cur @ M_mod) % N
            if np.array_equal(cur, np.eye(4, dtype=np.int64) % N):
                pisano[str(N)] = k
                break

    # ---- 5. Rule 2A: Exact bilinear bracket triangle on 240 roots ----
    root_map = {tuple(int(x) for x in R[i]): i for i in range(240)}
    pairs: list[list[tuple[int, int]]] = [[] for _ in range(240)]
    ia_m1, ib_m1 = np.where(PR == -1)
    for a, b in zip(ia_m1.tolist(), ib_m1.tolist()):
        g = root_map[tuple(int(x) for x in (R[a] + R[b]))]
        pairs[g].append((a, b))
    assert all(len(lst) == 56 for lst in pairs)

    A_p1 = (PR == 1).astype(np.float64)
    adj_evals = np.linalg.eigvalsh(A_p1)
    u_vals, u_cnts = np.unique(np.round(adj_evals, 5), return_counts=True)
    adj_spec = {str(float(v)): int(c) for v, c in zip(u_vals, u_cnts)}
    assert adj_spec == {"-4.0": 84, "-2.0": 112, "8.0": 35, "28.0": 8, "56.0": 1}

    R_f = R.astype(np.float64)
    R_h52 = proj_52(R_f)
    R_h52_n2 = np.sum(R_h52 * R_h52, axis=1)
    R_pi5 = R_f @ Sp_Pi5_np.T
    R_vc4 = R_f @ Sp_vC4_np.T
    unif_p = np.full(240, 1.0 / 240.0)
    unif_h52_var = float(np.mean(R_h52_n2))

    # Build pure linearized eigenstates for exact rate checks
    ev_vals, ev_vecs = np.linalg.eigh(A_p1)
    idx_28 = np.where(np.isclose(ev_vals, 28.0))[0][0]
    idx_8 = np.where(np.isclose(ev_vals, 8.0))[0][0]
    mode_dip = ev_vecs[:, idx_28]
    mode_dip /= np.max(np.abs(mode_dip))
    mode_quad = ev_vecs[:, idx_8]
    mode_quad /= np.max(np.abs(mode_quad))

    # Symmetric 40-root anisotropic cloud (largest |P_{5,2} alpha|^2; symmetric under +-r)
    top_thr = np.sort(r_52_n2)[-40]
    sym40_mask = r_52_n2 >= top_thr - 1e-9
    p_sym40 = sym40_mask.astype(np.float64)
    p_sym40 /= np.sum(p_sym40)
    assert np.allclose(p_sym40 @ R_f, 0.0)

    # Nine-cell S_a: 8 directions + 72 directed differences
    # Pick one nine-cell (origin + 8 roots with mutual PR == +1)
    p0_roots = [i for i in range(240) if PR[0, i] == 1]
    nine_8 = [0]
    for cand in p0_roots:
        if all(PR[cand, prev] == 1 for prev in nine_8):
            nine_8.append(cand)
            if len(nine_8) == 8:
                break
    assert len(nine_8) == 8
    a8_edges = set()
    for a in nine_8:
        a8_edges.add(a)
        a8_edges.add(root_map[tuple(int(x) for x in (-R[a]))])
        for b in nine_8:
            if a != b:
                a8_edges.add(root_map[tuple(int(x) for x in (R[a] - R[b]))])
    assert len(a8_edges) == 72

    def bracket_step(p: np.ndarray) -> np.ndarray:
        nxt = np.zeros(240, dtype=np.float64)
        for g in range(240):
            nxt[g] = sum(p[a] * p[b] for a, b in pairs[g])
        s = float(np.sum(nxt))
        if s < 1e-18:
            return np.zeros(240, dtype=np.float64)
        return nxt / s

    def run_bracket_cloud(p0: np.ndarray, steps: int = 30) -> list[dict]:
        hist = []
        p = p0.copy()
        for t in range(steps + 1):
            alive = float(np.sum(p)) > 1e-12
            if not alive:
                hist.append({"t": t, "alive": False, "l2_unif": 0.0, "max_p": 0.0, "support": 0, "hid_var_dev": 0.0, "hid_dipole": 0.0, "Pi5": inertia_metrics(R_pi5[:0]), "vC4": inertia_metrics(R_vc4[:0])})
                continue
            dip_vec = p @ R_h52
            dip_norm = float(np.linalg.norm(dip_vec))
            h_var = float(np.sum(p * R_h52_n2) - dip_norm ** 2)
            l2_u = float(np.linalg.norm(p - unif_p))
            max_p = float(np.max(p))
            supp = int(np.sum(p > 1e-12))
            hist.append({
                "t": t,
                "alive": True,
                "l2_unif": round(l2_u, 8),
                "max_p": round(max_p, 6),
                "support": supp,
                "hid_var_dev": round(h_var - unif_h52_var, 8),
                "hid_dipole": round(dip_norm, 6),
                "Pi5": inertia_metrics(R_pi5, p),
                "vC4": inertia_metrics(R_vc4, p),
            })
            p = bracket_step(p)
        return hist

    p_cap57 = cap57_mask.astype(np.float64)
    p_cap57 /= np.sum(p_cap57)
    p_hemi = (PR[:, alpha0_idx] >= 0).astype(np.float64)
    p_hemi /= np.sum(p_hemi)
    p_a8 = np.zeros(240, dtype=np.float64)
    p_a8[list(a8_edges)] = 1.0 / 72.0
    p_nine8 = np.zeros(240, dtype=np.float64)
    p_nine8[nine_8] = 1.0 / 8.0
    p_pert_quad = np.full(240, 1.0 / 240.0) * (1.0 + 0.05 * mode_quad)
    p_pert_quad /= np.sum(p_pert_quad)
    p_pert_dip = np.full(240, 1.0 / 240.0) * (1.0 + 0.05 * mode_dip)
    p_pert_dip /= np.sum(p_pert_dip)

    brk_sym40 = run_bracket_cloud(p_sym40, 30)
    brk_cap57 = run_bracket_cloud(p_cap57, 30)
    brk_hemi = run_bracket_cloud(p_hemi, 30)
    brk_a8 = run_bracket_cloud(p_a8, 10)
    brk_nine8 = run_bracket_cloud(p_nine8, 3)
    brk_pert_quad = run_bracket_cloud(p_pert_quad, 15)
    brk_pert_dip = run_bracket_cloud(p_pert_dip, 30)

    # ---- 6. Rule 2B: Multi-step bracket lattice walk on Lambda_E8 ----
    # Precompute all 13440 ordered bracket pairs (a, b) with <a, b> = -1
    all_pair_a = ia_m1
    all_pair_b = ib_m1
    all_pair_g = np.array([root_map[tuple(int(x) for x in (R[a] + R[b]))] for a, b in zip(ia_m1, ib_m1)], dtype=np.int64)

    def run_bracket_walk(X_init: np.ndarray, p_root_sched: list[np.ndarray] | None, steps: int = 20) -> list[dict]:
        X = X_init.astype(np.float64).copy()
        n_w = len(X)
        hist = []
        for t in range(steps + 1):
            norm2 = np.sum((X @ C8_np) * X, axis=1)
            at_origin = int(np.sum(norm2 < 0.5))
            hist.append({
                "t": t,
                "mean_r2": round(float(np.mean(norm2)), 4),
                "origin_frac": round(at_origin / n_w, 5),
                "Pi5": inertia_metrics(X @ Sp_Pi5_np.T),
                "vC4": inertia_metrics(X @ Sp_vC4_np.T),
            })
            if t < steps:
                if p_root_sched is None:
                    pick = rng.integers(0, len(all_pair_g), size=n_w)
                    step_g = all_pair_g[pick]
                else:
                    pt = p_root_sched[min(t, len(p_root_sched) - 1)]
                    step_g = rng.choice(240, size=n_w, p=pt)
                X = X + R_f[step_g]
        return hist

    # Sample 4000 walkers from |x|^2 <= 4 ball, and step sym40-coupled walk
    idx_w = rng.integers(0, len(ball_4), size=4000)
    walk_iso = run_bracket_walk(ball_4[idx_w], None, 20)

    # Step walk_sym_coupled using p_sym40 trajectory!
    p_traj_sym = []
    p_tmp = p_sym40.copy()
    for _ in range(21):
        p_traj_sym.append(p_tmp)
        p_tmp = bracket_step(p_tmp)
    walk_sym_coupled = run_bracket_walk(R[sym40_mask][rng.integers(0, 40, size=4000)], p_traj_sym, 20)

    # ---- 7. Collect summary & write artifacts ----
    # Empirical decay rates (ratios at early reliable steps)
    r1a_ratio_1 = r1a_roots[1]["hid_var_ratio"] / r1a_roots[0]["hid_var_ratio"]
    brk_quad_ratio_t3_t2 = abs(brk_pert_quad[3]["l2_unif"]) / abs(brk_pert_quad[2]["l2_unif"])
    sym40_q_ratio_t3_t2 = abs(brk_sym40[3]["hid_var_dev"]) / abs(brk_sym40[2]["hid_var_dev"])

    # Prepare SVG data
    ts_15 = list(range(16))
    hid_unf = [row["hid_var_ratio"] for row in r1a_roots]
    box_tor = [row["box"] for row in torus_autocorr]
    smooth_tor = [row["smooth"] for row in torus_autocorr]
    phi_m2t = [phi ** (-2 * t) for t in ts_15]

    t_brk = list(range(16))
    q0 = max(abs(brk_sym40[0]["hid_var_dev"]), 1e-12)
    quad_brk = [abs(brk_sym40[t]["hid_var_dev"]) / q0 for t in t_brk]
    two7_t = [(2.0 / 7.0) ** t for t in t_brk]
    d0 = max(abs(brk_hemi[0]["hid_dipole"]), 1e-12)
    dip_brk = [abs(brk_hemi[t]["hid_dipole"]) / d0 for t in t_brk]

    write_decay_svg(
        os.path.join(HERE, "correlation_decay.svg"),
        ts_15, hid_unf, box_tor, smooth_tor, phi_m2t,
        t_brk, quad_brk, two7_t, dip_brk,
    )
    write_shape_svg(
        os.path.join(HERE, "shape_evolution_3d.svg"),
        ts_15,
        [r["Pi5"]["ratios"] for r in r1a_roots],
        [r["vC4"]["ratios"] for r in r1a_roots],
        [r["vor_vC4"]["ratios"] for r in patch_hist],
        [r["Pi5"]["ratios"] for r in brk_sym40[:16]],
        [r["vC4"]["ratios"] for r in brk_sym40[:16]],
    )

    out_data = {
        "rule1_algebra": {
            "Sigma_det_A4": int(Sig_A4.det()),
            "Sigma_A4_matrix": Sig_A4_np.tolist(),
            "glue_mult_mod5": glue_mult,
            "glue_period": glue_period,
            "pisano_periods": pisano,
            "static_isotropic_Pi5_evals": [1.0, 1.0, 4.0],
            "static_isotropic_vC4_evals": [4.0, 8.0, 8.0],
        },
        "rule1A_unfolded": {
            "return_counts_240_roots": ret_roots,
            "return_counts_2401_ball4": ret_ball4,
            "zero_b_root_count": int(len(R_zero_b)),
            "roots_steps": [
                {
                    "t": r["t"],
                    "hid_var_ratio": round(r["hid_var_ratio"], 8),
                    "hid_autocorr": round(r["hid_autocorr"], 8),
                    "Pi5_ratios": r["Pi5"]["ratios"],
                    "vC4_ratios": r["vC4"]["ratios"],
                }
                for r in r1a_roots
            ],
            "ball4_t0_t1_t5_t10": [
                {
                    "t": r["t"],
                    "hid_var_ratio": round(r["hid_var_ratio"], 8),
                    "Pi5_ratios": r["Pi5"]["ratios"],
                    "vC4_ratios": r["vC4"]["ratios"],
                }
                for r in [r1a_ball4[0], r1a_ball4[1], r1a_ball4[5], r1a_ball4[10]]
            ],
            "zerob_t0_t1_t5_t10": [
                {"t": r["t"], "Pi5_ratios": r["Pi5"]["ratios"], "vC4_ratios": r["vC4"]["ratios"]}
                for r in [r1a_zerob[0], r1a_zerob[1], r1a_zerob[5], r1a_zerob[10]]
            ],
            "W_cap57_baseline_t0_1_15_30": [W_cap_hist[t] for t in (0, 1, 15, 30)],
        },
        "rule1B_golden_cat_torus": {
            "autocorr": torus_autocorr[:10],
            "torus_uniform_fund_vC4": torus_fund_vc4,
            "torus_uniform_voronoi_vC4": torus_vor_vc4,
            "patch_mixing": patch_hist[:10],
        },
        "rule2A_bracket_roots": {
            "adj_p1_spectrum": adj_spec,
            "sym40_ratio_t3_t2": round(sym40_q_ratio_t3_t2, 6),
            "pert_quad_ratio_t3_t2": round(brk_quad_ratio_t3_t2, 6),
            "sym40": [brk_sym40[t] for t in (0, 1, 2, 3, 5, 10, 20, 30)],
            "cap57": [brk_cap57[t] for t in (0, 1, 2, 3, 5, 10, 20, 30)],
            "hemi": [brk_hemi[t] for t in (0, 1, 2, 3, 5, 10, 20, 30)],
            "pert_dip": [brk_pert_dip[t] for t in (0, 1, 2, 5, 10, 20, 30)],
            "a8_72": [brk_a8[t] for t in (0, 1, 5, 10)],
            "nine8": [brk_nine8[t] for t in (0, 1, 2)],
        },
        "rule2B_bracket_walk": {
            "iso_walk": [walk_iso[t] for t in (0, 1, 5, 10, 20)],
            "sym_coupled_walk": [walk_sym_coupled[t] for t in (0, 1, 5, 10, 20)],
        },
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)

    lines = [
        "run2251: Screen dynamics on E8: golden cat map Sigma = I + W + W^-1 vs bracket triangle",
        "=" * 84,
        f"Exact algebra: Sig_A4 det={int(Sig_A4.det())}, glue mult={glue_mult} mod 5 (period {glue_period}), zero-b roots={len(R_zero_b)}",
        f"Static isotropic E8 3D cov evals: Pi5={out_data['rule1_algebra']['static_isotropic_Pi5_evals']} (4:1:1 cigar), v_C4={out_data['rule1_algebra']['static_isotropic_vC4_evals']} (0.5:1:1)",
        "",
        "--- (c) Returns & Periodicity ---",
        f"  W baseline: W^30 = I on 240 roots; cap57 hides/returns identically at t=30 (var ratio {W_cap_hist[30]['hid_var_ratio']})",
        f"  Rule 1A (240 roots): {ret_roots}",
        f"  Rule 1A (2401 ball |x|^2<=4): {ret_ball4}",
        f"  Rule 1B (torus (1/N)A4/A4 Pisano periods): {pisano}",
        "",
        "--- (a) Hidden-plane V_(5,2) correlation decay ---",
        f"  phi^(-2) = {phi**(-2):.6f}, (2/7) = {2/7:.6f}",
        f"  Rule 1A unfolded roots step-1 var ratio = {r1a_ratio_1:.8f} (exact phi^-2 = {phi**-2:.8f})",
        "  Rule 1B torus autocorrelations (t=0..6):",
    ]
    for row in torus_autocorr[:7]:
        lines.append(
            f"    t={row['t']}: smooth={row['smooth']:+.5f}, hid0={row['hid0']:+.5f}, cone={row['cone']:+.5f}, "
            f"box={row['box']:+.5f}, phi^(-2t)={row['phi_m2t']:.5f}, |k|_rms={row['dual_k_rms']:.2f}"
        )
    lines.append("  Rule 2A bracket root clouds:")
    lines.append(f"    sym40 hid_var_dev decay ratio t=3/t=2: {sym40_q_ratio_t3_t2:.6f} (pert_quad ratio: {brk_quad_ratio_t3_t2:.6f}, theory 2/7 = {2/7:.6f})")
    for row in [brk_sym40[t] for t in (0, 1, 2, 5, 10, 30)]:
        lines.append(f"    sym40 t={row['t']:2d}: l2_unif={row['l2_unif']:.6f}, hid_var_dev={row['hid_var_dev']:+.6f}, Pi5={row['Pi5']['ratios']}, vC4={row['vC4']['ratios']}")
    for row in [brk_cap57[t] for t in (0, 1, 2, 5)]:
        lines.append(f"    cap57 t={row['t']:2d}: alive={row['alive']}, max_p={row['max_p']:.5f}, supp={row['support']:3d}, hid_dip={row['hid_dipole']:.5f}")
    for row in [brk_hemi[t] for t in (0, 1, 5, 10, 20, 30)]:
        lines.append(f"    hemi  t={row['t']:2d}: l2_unif={row['l2_unif']:.6f}, max_p={row['max_p']:.5f}, supp={row['support']:3d}, hid_dip={row['hid_dipole']:.5f}, Pi5={row['Pi5']['ratios']}, vC4={row['vC4']['ratios']}")
    for row in [brk_pert_dip[t] for t in (0, 1, 5, 10, 20, 30)]:
        lines.append(f"    pdip  t={row['t']:2d}: l2_unif={row['l2_unif']:.6f}, hid_dip={row['hid_dipole']:.5f}")
    lines.append(f"    nine-cell 8 roots: t=0 supp={brk_nine8[0]['support']} -> t=1 alive={brk_nine8[1]['alive']}")
    lines.append(f"    nine-cell 72-edge A8 subsystem: stays closed at support 72 for t=0..10 (l2_unif(10)={brk_a8[10]['l2_unif']:.6f})")
    lines.append("")
    lines.append("--- (b) 3D Shape Evolution (does 4:1:1 round off?) ---")
    for row in [r1a_roots[t] for t in (0, 1, 2, 5, 10)]:
        lines.append(f"  Rule 1A roots t={row['t']:2d}: Pi5={row['Pi5']['ratios']} (sph={row['Pi5']['sphericity']}), vC4={row['vC4']['ratios']} (sph={row['vC4']['sphericity']})")
    for row in [r1a_zerob[t] for t in (0, 1, 5, 10)]:
        lines.append(f"  Rule 1A zero-b t={row['t']:2d}: Pi5={row['Pi5']['ratios']}, vC4={row['vC4']['ratios']}")
    lines.append(f"  Rule 1B uniform torus fundamental cell vC4: {torus_fund_vc4['ratios']} (sph={torus_fund_vc4['sphericity']})")
    lines.append(f"  Rule 1B uniform torus Voronoi cell vC4:     {torus_vor_vc4['ratios']} (sph={torus_vor_vc4['sphericity']})")
    for row in [patch_hist[t] for t in (0, 1, 2, 4, 8, 15)]:
        lines.append(f"  Rule 1B patch t={row['t']:2d}: vor_hid_ratio={row['vor_hid_var_ratio_to_unif']:.4f}, vor_vC4={row['vor_vC4']['ratios']}")
    lines.append("  Rule 2B bracket walk (4000 walkers):")
    for row in [walk_iso[t] for t in (0, 1, 10, 20)]:
        lines.append(f"    iso_walk t={row['t']:2d}: <r^2>={row['mean_r2']:.2f}, orig={row['origin_frac']:.5f}, Pi5={row['Pi5']['ratios']}, vC4={row['vC4']['ratios']}")
    for row in [walk_sym_coupled[t] for t in (0, 1, 10, 20)]:
        lines.append(f"    sym_walk t={row['t']:2d}: <r^2>={row['mean_r2']:.2f}, orig={row['origin_frac']:.5f}, Pi5={row['Pi5']['ratios']}, vC4={row['vC4']['ratios']}")

    out_txt = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_txt)
    print(out_txt, end="")


if __name__ == "__main__":
    main()
