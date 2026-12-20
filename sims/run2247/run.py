"""run2247: the tick's five-fold eigenplane as a quasicrystal screen (Addendum 2).

Cut-and-project of E8's root lattice onto the tick's 72-degree eigenplane V_{5,1} inside V_5,
with a window in the complementary 6-space V_perp = V_4 + V_{5,2} (b, u2, V_3, and the 144-degree
conjugate plane V_{5,2}).

Exact SymPy proofs for projectors, A_4 + A_4^still glue group Z/5Z, and the integer inflation
matrix Sigma = (I + W + W^-1)|_{V_5}; exhaustive Cholesky sphere enumeration in NumPy; tests of
10-fold symmetry, aperiodicity, bond stars, Bragg diffraction, inflation, and window shifts;
standalone SVG outputs.
"""
from __future__ import annotations

import collections
import itertools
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

PHI = (1.0 + math.sqrt(5.0)) / 2.0


def cholesky_upper(G: np.ndarray) -> np.ndarray:
    """Upper triangular U such that G = U^T U (so x^T G x = ||U x||^2)."""
    L = np.linalg.cholesky(G)
    return L.T


def enumerate_shifted_A4(U: np.ndarray, shift: np.ndarray, r_max: float) -> np.ndarray:
    """Exhaustively enumerate all c = n + shift (n in Z^4) with ||U c||^2 <= r_max^2."""
    # Back-substitution bounds on n[3], n[2], n[1], n[0]
    r2 = r_max * r_max + 1e-12
    pts = []
    u33 = U[3, 3]
    c3_min = math.ceil(-r_max / u33 - shift[3] - 1e-12)
    c3_max = math.floor(r_max / u33 - shift[3] + 1e-12)
    for n3 in range(c3_min, c3_max + 1):
        c3 = n3 + shift[3]
        z3 = U[3, 3] * c3
        rem3 = r2 - z3 * z3
        if rem3 < -1e-12:
            continue
        rem3 = max(rem3, 0.0)
        s3 = math.sqrt(rem3)
        off2 = U[2, 3] * c3
        u22 = U[2, 2]
        n2_min = math.ceil((-s3 - off2) / u22 - shift[2] - 1e-12)
        n2_max = math.floor((s3 - off2) / u22 - shift[2] + 1e-12)
        for n2 in range(n2_min, n2_max + 1):
            c2 = n2 + shift[2]
            z2 = off2 + u22 * c2
            rem2 = rem3 - z2 * z2
            if rem2 < -1e-12:
                continue
            rem2 = max(rem2, 0.0)
            s2 = math.sqrt(rem2)
            off1 = U[1, 2] * c2 + U[1, 3] * c3
            u11 = U[1, 1]
            n1_min = math.ceil((-s2 - off1) / u11 - shift[1] - 1e-12)
            n1_max = math.floor((s2 - off1) / u11 - shift[1] + 1e-12)
            for n1 in range(n1_min, n1_max + 1):
                c1 = n1 + shift[1]
                z1 = off1 + u11 * c1
                rem1 = rem2 - z1 * z1
                if rem1 < -1e-12:
                    continue
                rem1 = max(rem1, 0.0)
                s1 = math.sqrt(rem1)
                off0 = U[0, 1] * c1 + U[0, 2] * c2 + U[0, 3] * c3
                u00 = U[0, 0]
                n0_min = math.ceil((-s1 - off0) / u00 - shift[0] - 1e-12)
                n0_max = math.floor((s1 - off0) / u00 - shift[0] + 1e-12)
                if n0_max >= n0_min:
                    for n0 in range(n0_min, n0_max + 1):
                        pts.append((n0, n1, n2, n3))
    if not pts:
        return np.zeros((0, 4), dtype=np.int64)
    return np.array(pts, dtype=np.int64)


def check_symmetry_and_aperiodicity(xy: np.ndarray, label: str) -> dict:
    """Check 5-fold (72 deg), 10-fold (36 deg) symmetry and aperiodicity."""
    if len(xy) == 0:
        return {}
    # Sort lexicographically for fast nearest-neighbor lookup (or use broadcasting for <= 2000 pts)
    def max_rot_err(deg: float) -> float:
        ang = math.radians(deg)
        c, s = math.cos(ang), math.sin(ang)
        R2 = np.array([[c, -s], [s, c]])
        rot = xy @ R2.T
        # Compute pairwise squared distances
        d2 = np.sum((rot[:, None, :] - xy[None, :, :]) ** 2, axis=2)
        return float(np.sqrt(np.min(d2, axis=1).max()))

    err_72 = max_rot_err(72.0)
    err_36 = max_rot_err(36.0)

    # Aperiodicity check: for any nonzero vector t = x_i - x_0 (x_i inside r<=3),
    # check fraction of inner points (r <= 4) whose shift x + t lies in xy
    inner = xy[np.linalg.norm(xy, axis=1) <= 4.0]
    cands = xy[(np.linalg.norm(xy, axis=1) > 0.1) & (np.linalg.norm(xy, axis=1) <= 3.0)]
    max_match_frac = 0.0
    for t in cands:
        shifted = inner + t[None, :]
        d2 = np.sum((shifted[:, None, :] - xy[None, :, :]) ** 2, axis=2)
        matched = np.sum(np.min(d2, axis=1) < 1e-12)
        frac = float(matched) / len(inner)
        if frac > max_match_frac:
            max_match_frac = frac

    return {
        "label": label,
        "count": int(len(xy)),
        "rot_72_max_err": err_72,
        "rot_36_max_err": err_36,
        "max_translation_match_frac_inner": max_match_frac,
    }


def bond_statistics(xy: np.ndarray, tol: float = 1e-4) -> dict:
    """Compute shortest inter-point distances and bond orientation histogram."""
    d2 = np.sum((xy[:, None, :] - xy[None, :, :]) ** 2, axis=2)
    np.fill_diagonal(d2, np.inf)
    d = np.sqrt(d2)
    # Quantize distances to 6 decimals to find shells
    upper = d[np.triu_indices(len(xy), k=1)]
    shells = collections.Counter(np.round(upper[upper < 2.2], 6))
    top_shells = sorted(shells.items())[:8]

    # Shortest distance and next shell
    min_d = top_shells[0][0]
    # Collect edges with length <= min_d * 1.65 (first two shells if close)
    # Specifically examine exact shortest shell (nearest neighbors)
    i_idx, j_idx = np.where((d < min_d + tol) & (np.arange(len(xy))[:, None] < np.arange(len(xy))[None, :]))
    vecs = xy[j_idx] - xy[i_idx]
    angles = np.degrees(np.arctan2(vecs[:, 1], vecs[:, 0])) % 180.0
    angle_hist = collections.Counter(round(float(a), 1) for a in angles)
    return {
        "shortest_shells_(len,count)": [(float(k), int(v)) for k, v in top_shells],
        "min_bond_len": float(min_d),
        "min_bond_angles_mod_180": dict(sorted(angle_hist.items())),
    }


def compute_diffraction(xy: np.ndarray, k_max: float = 18.0, n_grid: int = 241) -> tuple[np.ndarray, np.ndarray, np.ndarray, list[dict]]:
    """Compute 2D Bragg structure factor I(k) = |sum exp(i k.x)|^2 / N^2."""
    ks = np.linspace(-k_max, k_max, n_grid)
    kx, ky = np.meshgrid(ks, ks)
    K = np.stack([kx.ravel(), ky.ravel()], axis=1)
    N = len(xy)
    # Chunked computation to keep memory tiny
    I = np.empty(len(K), dtype=np.float64)
    chunk = 4096
    for start in range(0, len(K), chunk):
        Kc = K[start:start + chunk]
        ph = Kc @ xy.T
        re = np.cos(ph).sum(axis=1)
        im = np.sin(ph).sum(axis=1)
        I[start:start + chunk] = (re * re + im * im) / (N * N)
    I2d = I.reshape((n_grid, n_grid))

    # Find local maxima above 0.04 (excluding k=0)
    peaks = []
    for r in range(1, n_grid - 1):
        for c in range(1, n_grid - 1):
            val = I2d[r, c]
            if val < 0.04:
                continue
            patch = I2d[r - 1:r + 2, c - 1:c + 2]
            if val >= patch.max():
                rad = math.hypot(ks[c], ks[r])
                if rad > 0.5:
                    ang = math.degrees(math.atan2(ks[r], ks[c])) % 360.0
                    peaks.append({"kx": float(ks[c]), "ky": float(ks[r]), "r": float(rad), "deg": float(ang), "I": float(val)})
    peaks.sort(key=lambda p: -p["I"])
    return ks, ks, I2d, peaks


def write_svg_pattern(path: str, title: str, subtitle: str, pts_groups: list[tuple[np.ndarray, str, float, str]], bonds: np.ndarray | None = None, r_lim: float = 7.2) -> None:
    """Write a crisp standalone SVG of a 2D point set and optional bonds."""
    W, H = 760, 760
    pad = 60
    scale = (W - 2 * pad) / (2 * r_lim)
    cx, cy = W / 2.0, H / 2.0 + 14.0
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="28" text-anchor="middle" font-family="system-ui, sans-serif" font-size="16" font-weight="600" fill="#1a1a1a">{title}</text>',
        f'<text x="{W/2}" y="48" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">{subtitle}</text>',
        f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{r_lim*scale:.2f}" fill="none" stroke="#e4dfd5" stroke-width="1"/>',
    ]
    if bonds is not None and len(bonds) > 0:
        lines.append('<g stroke="#b8b0a2" stroke-width="0.9" stroke-opacity="0.75">')
        for x1, y1, x2, y2 in bonds:
            sx1, sy1 = cx + x1 * scale, cy - y1 * scale
            sx2, sy2 = cx + x2 * scale, cy - y2 * scale
            lines.append(f'<line x1="{sx1:.2f}" y1="{sy1:.2f}" x2="{sx2:.2f}" y2="{sy2:.2f}"/>')
        lines.append("</g>")
    for pts, color, rad, _lbl in pts_groups:
        lines.append(f'<g fill="{color}">')
        for x, y in pts:
            if math.hypot(x, y) <= r_lim:
                lines.append(f'<circle cx="{cx + x * scale:.2f}" cy="{cy - y * scale:.2f}" r="{rad:.2f}"/>')
        lines.append("</g>")
    # Legend at bottom
    lx = 60.0
    for pts, color, rad, lbl in pts_groups:
        lines.append(f'<circle cx="{lx:.1f}" cy="{H - 22}" r="4.5" fill="{color}"/>')
        lines.append(f'<text x="{lx + 10:.1f}" y="{H - 18}" font-family="system-ui, sans-serif" font-size="11.5" fill="#333333">{lbl}</text>')
        lx += 210.0
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_svg_diffraction(path: str, ks: np.ndarray, I2d: np.ndarray, rings: list[float]) -> None:
    """Write a standalone SVG showing 2D Bragg diffraction intensity."""
    W, H = 760, 760
    pad = 60
    k_max = float(ks[-1])
    scale = (W - 2 * pad) / (2 * k_max)
    cx, cy = W / 2.0, H / 2.0 + 12.0
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#0f1218"/>',
        f'<text x="{W/2}" y="28" text-anchor="middle" font-family="system-ui, sans-serif" font-size="16" font-weight="600" fill="#f0f0f0">2D Bragg diffraction on V_(5,1) (pure A4 window R_2 = 1)</text>',
        f'<text x="{W/2}" y="48" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#aab2c0">10-fold peak rings with radial ratio phi = (1 + sqrt(5))/2 = 1.6180</text>',
    ]
    for r in rings:
        lines.append(f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{r*scale:.2f}" fill="none" stroke="#2c3545" stroke-width="1" stroke-dasharray="4,4"/>')
    n = len(ks)
    for r in range(n):
        for c in range(n):
            v = float(I2d[r, c])
            if v > 0.012:
                rad = 1.6 + 6.5 * math.sqrt(min(v, 1.0))
                alpha = min(1.0, 0.25 + 0.75 * math.sqrt(v))
                sx = cx + float(ks[c]) * scale
                sy = cy - float(ks[r]) * scale
                lines.append(f'<circle cx="{sx:.2f}" cy="{sy:.2f}" r="{rad:.2f}" fill="#ffcf56" fill-opacity="{alpha:.2f}"/>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_svg_phason(path: str, unchanged: np.ndarray, disappeared: np.ndarray, appeared: np.ndarray, flips: list[tuple[float, float, float, float]], eps: float, r_lim: float = 6.8) -> None:
    """Write a standalone SVG showing local phason rearrangements under a V_{5,2} window shift."""
    W, H = 760, 760
    pad = 60
    scale = (W - 2 * pad) / (2 * r_lim)
    cx, cy = W / 2.0, H / 2.0 + 14.0
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="28" text-anchor="middle" font-family="system-ui, sans-serif" font-size="16" font-weight="600" fill="#1a1a1a">Local phason shifts on V_(5,1) for delta w = {eps} f_1 in V_(5,2)</text>',
        f'<text x="{W/2}" y="48" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">Grey: unchanged ({len(unchanged)}); Blue: left window ({len(disappeared)}); Red: entered ({len(appeared)}); Arrows: paired flips ({len(flips)})</text>',
        f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{r_lim*scale:.2f}" fill="none" stroke="#e4dfd5" stroke-width="1"/>',
    ]
    lines.append('<g fill="#9e9990">')
    for x, y in unchanged:
        if math.hypot(x, y) <= r_lim:
            lines.append(f'<circle cx="{cx + x * scale:.2f}" cy="{cy - y * scale:.2f}" r="2.2"/>')
    lines.append("</g>")
    lines.append('<g stroke="#222222" stroke-width="1.4" stroke-opacity="0.85">')
    for x1, y1, x2, y2 in flips:
        if math.hypot(x1, y1) <= r_lim and math.hypot(x2, y2) <= r_lim:
            lines.append(f'<line x1="{cx + x1 * scale:.2f}" y1="{cy - y1 * scale:.2f}" x2="{cx + x2 * scale:.2f}" y2="{cy - y2 * scale:.2f}"/>')
    lines.append("</g>")
    lines.append('<g fill="#2563eb">')
    for x, y in disappeared:
        if math.hypot(x, y) <= r_lim:
            lines.append(f'<circle cx="{cx + x * scale:.2f}" cy="{cy - y * scale:.2f}" r="3.6"/>')
    lines.append("</g>")
    lines.append('<g fill="#dc2626">')
    for x, y in appeared:
        if math.hypot(x, y) <= r_lim:
            lines.append(f'<circle cx="{cx + x * scale:.2f}" cy="{cy - y * scale:.2f}" r="3.6"/>')
    lines.append("</g>")
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    # ---- 1. Exact SymPy splitting of V_5, A_4 + A_4^still glue Z/5Z, and Sigma ----
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)

    Cs = sp.Matrix(C8.tolist())
    Ws = sp.Matrix(WT.tolist())
    col = lambda v: sp.Matrix([int(t) for t in v])
    sip = lambda u, v: (u.T * Cs * v)[0, 0]

    POW = [sp.eye(8)]
    for _ in range(30):
        POW.append(Ws * POW[-1])
    assert POW[30] == sp.eye(8)

    def poly(coef):
        M_mat = sp.zeros(8, 8)
        for t in range(30):
            M_mat += sp.Rational(coef(t), 30) * POW[t]
        return M_mat

    P1 = poly(lambda t: 1)
    P2 = poly(lambda t: (-1) ** t)
    P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
    P5 = poly(lambda t: 4 if t % 5 == 0 else -1)
    PV4 = P1 + P2 + P3
    assert P1 + P2 + P3 + P5 == sp.eye(8)

    Winv = POW[29]
    K = (2 * (Ws + Winv) + sp.eye(8)) * P5
    assert K * K == 5 * P5
    assert K.T * Cs == Cs * K

    s5 = sp.sqrt(5)
    P51 = sp.Rational(1, 2) * (P5 + K / s5)  # 72 deg (cos 72 = (sqrt(5)-1)/4)
    P52 = sp.Rational(1, 2) * (P5 - K / s5)  # 144 deg (cos 144 = -(sqrt(5)+1)/4)
    assert sp.simplify(P51 * P51 - P51) == sp.zeros(8, 8)
    assert sp.simplify(P52 * P52 - P52) == sp.zeros(8, 8)
    assert sp.simplify(P51 * P52) == sp.zeros(8, 8)
    assert sp.simplify(sp.trace(Ws * P51) - (s5 - 1) / 2) == 0
    assert sp.simplify(sp.trace(Ws * P52) + (s5 + 1) / 2) == 0

    # Find A_4 = Lambda_{E8} cap V_5 (20 movers) and A_4^still = Lambda_{E8} cap V_4 (20 still roots)
    def find_A4_simple(root_indices: list[int]) -> list[int]:
        assert len(root_indices) == 20
        for a in root_indices:
            nb = [b for b in root_indices if PR[a, b] == -1]
            for b in nb:
                cands_c = [c for c in root_indices if PR[a, c] == 0 and PR[b, c] == -1]
                for c in cands_c:
                    dands = [d for d in root_indices if PR[a, d] == 0 and PR[b, d] == 0 and PR[c, d] == -1]
                    if dands:
                        return [a, b, c, dands[0]]
        raise RuntimeError("No A4 simple system found")

    movers = [i for i in range(240) if P5 * col(R[i]) == col(R[i])]
    still = [i for i in range(240) if P5 * col(R[i]) == sp.zeros(8, 1)]
    a4_idx = find_A4_simple(movers)
    still_idx = find_A4_simple(still)

    B_A4 = sp.Matrix.hstack(*[col(R[i]) for i in a4_idx])       # 8 x 4
    B_ST = sp.Matrix.hstack(*[col(R[i]) for i in still_idx])    # 8 x 4
    G_A4 = B_A4.T * Cs * B_A4
    G_ST = B_ST.T * Cs * B_ST
    assert G_A4 == G_ST
    assert G_A4.det() == 5 and B_ST.T * Cs * B_A4 == sp.zeros(4, 4)

    # Glue group Lambda_E8 / (A4^still + A4) = Z/5Z: find a root generating it
    B8 = sp.Matrix.hstack(B_ST, B_A4)
    assert abs(B8.det()) == 5
    glue_vec = None
    for i in range(240):
        coeffs = B8.inv() * col(R[i])
        if any(c.q == 5 for c in coeffs):
            gst = B_ST * coeffs[:4, :]
            if sip(gst, gst) == sp.Rational(4, 5):
                glue_vec = col(R[i])
                break
    assert glue_vec is not None
    # Verify all 240 roots lie in the 5 cosets k * glue_vec mod (A4^still + A4)
    coset_counts_240 = collections.Counter()
    for i in range(240):
        v = col(R[i])
        found_k = None
        for k in range(5):
            if all(t.is_integer for t in B8.inv() * (v - k * glue_vec)):
                found_k = k
                break
        assert found_k is not None
        coset_counts_240[found_k] += 1

    # Decompose glue_vec = g_V4 + g_V5 in basis B_ST, B_A4 (as elements of A4_still* and A4*)
    g_coords = B8.inv() * glue_vec
    g_st_c = g_coords[:4, :]
    g_a4_c = g_coords[4:, :]
    assert all((5 * t).is_integer for t in g_coords)

    # Integer inflation matrix Sigma = (I + W + W^-1)|_{V_5} in B_A4 basis
    Sigma_8 = sp.eye(8) + Ws + Winv
    Sigma_A4 = B_A4.T * Cs * Sigma_8 * B_A4
    Sigma_mat = G_A4.inv() * Sigma_A4
    assert all(t.is_integer for t in Sigma_mat)
    assert Sigma_mat.det() == 1
    assert B_A4 * Sigma_mat == Sigma_8 * B_A4
    # Action on V_{5,1} and V_{5,2}
    phi_sym = (1 + s5) / 2
    assert sp.simplify(Sigma_8 * P51 - phi_sym * P51) == sp.zeros(8, 8)
    assert sp.simplify(Sigma_8 * P52 + (phi_sym - 1) * P52) == sp.zeros(8, 8)

    # Check Sigma action on glue cosets k * g_a4_c mod Z^4
    sg = Sigma_mat * g_a4_c
    sigma_coset_mult = None
    for m in range(5):
        if all(t.is_integer for t in (sg - m * g_a4_c)):
            sigma_coset_mult = m
            break
    assert sigma_coset_mult is not None

    # Exact V_{5,1}, V_{5,2} squared norms of all 240 roots (expressed in Q(sqrt(5)))
    root_p51_sq = collections.Counter()
    for i in range(240):
        v = col(R[i])
        nrm = sp.simplify(sip(v, P51 * v))
        root_p51_sq[str(nrm)] += 1

    # ---- 2. Orthonormal frames on V_{5,1}, V_{5,2}, V_4 (NumPy float64) ----
    # Choose canonical mover root m0 = B_A4[:, 0] so its V_{5,1} projection defines the +x axis
    P51_np = np.array(P51.evalf(50).tolist(), dtype=np.float64)
    P52_np = np.array(P52.evalf(50).tolist(), dtype=np.float64)
    C8_np = C8.astype(np.float64)
    W_np = WT.astype(np.float64)
    B_A4_np = np.array(B_A4.tolist(), dtype=np.float64)
    B_ST_np = np.array(B_ST.tolist(), dtype=np.float64)
    G_A4_np = np.array(G_A4.tolist(), dtype=np.float64)
    G_ST_np = np.array(G_ST.tolist(), dtype=np.float64)
    g_st_np = np.array([float(sp.Rational(x)) for x in g_st_c], dtype=np.float64)
    g_a4_np = np.array([float(sp.Rational(x)) for x in g_a4_c], dtype=np.float64)
    Sigma_np = np.array([[int(x) for x in Sigma_mat.row(r)] for r in range(4)], dtype=np.int64)

    def normalize_e8(v: np.ndarray) -> np.ndarray:
        return v / math.sqrt(float(v @ C8_np @ v))

    m0 = B_A4_np[:, 0]
    e1 = normalize_e8(P51_np @ m0)
    # Orthogonal partner via W (since W rotates by 72 deg): W e1 - cos(72) e1
    w_e1 = W_np @ e1
    e2 = normalize_e8(w_e1 - float(w_e1 @ C8_np @ e1) * e1)
    assert abs(float(e1 @ C8_np @ e2)) < 1e-13

    f1 = normalize_e8(P52_np @ m0)
    w_f1 = W_np @ f1
    f2 = normalize_e8(w_f1 - float(w_f1 @ C8_np @ f1) * f1)
    assert abs(float(f1 @ C8_np @ f2)) < 1e-13

    # Projection matrices 2 x 4 from A4-coordinates (c_a4) to (x1, x2) in V_{5,1} and (y1, y2) in V_{5,2}
    M51 = np.vstack([e1 @ C8_np @ B_A4_np, e2 @ C8_np @ B_A4_np])  # 2 x 4
    M52 = np.vstack([f1 @ C8_np @ B_A4_np, f2 @ C8_np @ B_A4_np])  # 2 x 4
    # Verify |M51 c|^2 + |M52 c|^2 == c^T G_A4 c
    assert np.max(np.abs((M51.T @ M51 + M52.T @ M52) - G_A4_np)) < 1e-12

    # Orthonormal basis of V_4 (b_hat, u2_hat, v3_1, v3_2)
    b_np = np.array(tick.day_vector(), dtype=np.float64)
    u2_np = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.float64)
    P3_np = np.array(P3.evalf(50).tolist(), dtype=np.float64)
    A2_r = R[[i for i in range(240) if np.allclose(P3_np @ R[i], R[i])][0]].astype(np.float64)
    v3_1 = normalize_e8(A2_r)
    w_v3 = W_np @ v3_1
    v3_2 = normalize_e8(w_v3 - float(w_v3 @ C8_np @ v3_1) * v3_1)
    E_V4 = np.column_stack([normalize_e8(b_np), normalize_e8(u2_np), v3_1, v3_2])  # 8 x 4
    assert np.max(np.abs(E_V4.T @ C8_np @ E_V4 - np.eye(4))) < 1e-12
    MV4 = E_V4.T @ C8_np @ B_ST_np  # 4 x 4: still-A4 coords -> V_4 orthonormal coords

    # ---- 3. Enumerate cut-and-project sets ----
    U_A4 = cholesky_upper(G_A4_np)
    U_ST = cholesky_upper(G_ST_np)

    def cut_and_project_E8(R_screen: float, R_perp: float, only_k0: bool = False,
                           shift_v52: np.ndarray | None = None,
                           shift_v4: np.ndarray | None = None) -> dict:
        sv52 = np.zeros(2) if shift_v52 is None else shift_v52
        sv4 = np.zeros(4) if shift_v4 is None else shift_v4
        R_perp_sq = R_perp * R_perp + 1e-12
        R_scr_sq = R_screen * R_screen + 1e-12

        # Enumerate V4 layers y_int + k*g_st_np within distance R_perp of sv4
        # Max |y| <= R_perp + |sv4|
        r_v4_bound = R_perp + float(np.linalg.norm(sv4)) + 0.05
        k_list = [0] if only_k0 else [0, 1, 2, 3, 4]

        all_xy = []
        all_perp = []
        all_k = []
        all_c4 = []  # integer vector n_a4 and coset k for exact inflation checks
        layer_counts = collections.Counter()
        v4_norms_present = collections.Counter()

        for k in k_list:
            y_ints = enumerate_shifted_A4(U_ST, k * g_st_np, r_v4_bound)
            if len(y_ints) == 0:
                continue
            y_c = y_ints.astype(np.float64) + k * g_st_np[None, :]
            y_v4 = y_c @ MV4.T  # N_y x 4
            d_v4_sq = np.sum((y_v4 - sv4[None, :]) ** 2, axis=1)
            keep_y = d_v4_sq <= R_perp_sq
            y_ints_k = y_ints[keep_y]
            y_v4_k = y_v4[keep_y]
            d_v4_sq_k = d_v4_sq[keep_y]
            if len(y_ints_k) == 0:
                continue

            # Max V_{5,2} radius across retained y in this coset
            max_r52 = max(math.sqrt(max(R_perp_sq - float(dsq), 0.0)) for dsq in d_v4_sq_k)
            r_52_bound = max_r52 + float(np.linalg.norm(sv52)) + 0.05
            r_a4_bound = math.sqrt(R_scr_sq + r_52_bound * r_52_bound)

            z_ints = enumerate_shifted_A4(U_A4, k * g_a4_np, r_a4_bound)
            if len(z_ints) == 0:
                continue
            z_c = z_ints.astype(np.float64) + k * g_a4_np[None, :]
            z_51 = z_c @ M51.T  # N_z x 2
            z_52 = z_c @ M52.T  # N_z x 2
            keep_z = (np.sum(z_51 ** 2, axis=1) <= R_scr_sq) & (np.sum((z_52 - sv52[None, :]) ** 2, axis=1) <= r_52_bound * r_52_bound + 1e-9)
            z_ints_f = z_ints[keep_z]
            z_51_f = z_51[keep_z]
            z_52_f = z_52[keep_z]
            d_52_sq_f = np.sum((z_52_f - sv52[None, :]) ** 2, axis=1)

            for yi, yv, d4sq in zip(y_ints_k, y_v4_k, d_v4_sq_k):
                rem_sq = R_perp_sq - float(d4sq)
                mask = d_52_sq_f <= rem_sq
                cnt = int(np.sum(mask))
                if cnt > 0:
                    layer_counts[k] += cnt
                    v4_norms_present[round(float(np.sum(yv ** 2)), 6)] += cnt
                    all_xy.append(z_51_f[mask])
                    all_perp.append(z_52_f[mask])
                    all_k.extend([k] * cnt)
                    for zi in z_ints_f[mask]:
                        # Store exact integer coords in E8 (via B_ST * yi + B_A4 * zi + k * glue_vec)
                        all_c4.append((k, tuple(int(t) for t in yi), tuple(int(t) for t in zi)))

        xy = np.vstack(all_xy) if all_xy else np.zeros((0, 2))
        perp52 = np.vstack(all_perp) if all_perp else np.zeros((0, 2))
        return {
            "xy": xy,
            "perp52": perp52,
            "k": np.array(all_k, dtype=np.int64),
            "exact_records": all_c4,
            "layer_counts_by_coset": dict(sorted(layer_counts.items())),
            "counts_by_v4_norm_sq": dict(sorted(v4_norms_present.items())),
        }

    # Build the three main datasets
    R_SCR = 7.5
    qc_A4 = cut_and_project_E8(R_SCR, 1.0, only_k0=True)
    qc_A4_r45 = cut_and_project_E8(R_SCR, math.sqrt(4.0 / 5.0), only_k0=True)
    qc_E8_ball1 = cut_and_project_E8(R_SCR, 1.0, only_k0=False)
    qc_E8_ball_lt45 = cut_and_project_E8(R_SCR, 0.89, only_k0=False)  # 0.89^2 = 0.7921 < 0.8 = 4/5
    qc_E8_ball_sqrt2 = cut_and_project_E8(5.5, math.sqrt(2.0), only_k0=False)

    assert qc_E8_ball_lt45["layer_counts_by_coset"] == {0: len(qc_E8_ball_lt45["xy"])}
    assert set(qc_E8_ball1["layer_counts_by_coset"].keys()) == {0, 1, 4}
    assert set(qc_E8_ball_sqrt2["layer_counts_by_coset"].keys()) == {0, 1, 2, 3, 4}

    # ---- 4. Symmetry, aperiodicity, bonds, diffraction ----
    sym_A4 = check_symmetry_and_aperiodicity(qc_A4["xy"], "Pure A4 (R2=1.0)")
    sym_E8_1 = check_symmetry_and_aperiodicity(qc_E8_ball1["xy"], "Full 6D E8 ball (R_perp=1.0)")
    assert sym_A4["rot_72_max_err"] < 1e-10 and sym_A4["rot_36_max_err"] < 1e-10
    assert sym_E8_1["rot_72_max_err"] < 1e-10 and sym_E8_1["rot_36_max_err"] < 1e-10

    bonds_A4 = bond_statistics(qc_A4["xy"])
    bonds_E8_1 = bond_statistics(qc_E8_ball1["xy"])

    # Deduplicate E8_ball_R1 in 2D screen coordinates to inspect distinct 2D points and nonzero bond lengths
    xy_e8 = qc_E8_ball1["xy"]
    unique_e8_2d = np.unique(np.round(xy_e8, 10), axis=0)
    bonds_E8_1_distinct2d = bond_statistics(unique_e8_2d)

    # Compute root-projection bonds (0.7435) and short bonds (0.4595) for SVG drawing of qc_A4
    xy_a4 = qc_A4["xy"]
    d2_a4 = np.sum((xy_a4[:, None, :] - xy_a4[None, :, :]) ** 2, axis=2)
    np.fill_diagonal(d2_a4, np.inf)
    d_a4 = np.sqrt(d2_a4)
    min_d = bonds_A4["min_bond_len"]
    root_d = bonds_A4["shortest_shells_(len,count)"][1][0]
    bi, bj = np.where((d_a4 < root_d + 1e-4) & (np.arange(len(xy_a4))[:, None] < np.arange(len(xy_a4))[None, :]))
    bond_segs = np.column_stack([xy_a4[bi], xy_a4[bj]])

    # Diffraction
    ks_x, ks_y, I2d, peaks = compute_diffraction(xy_a4, k_max=18.0, n_grid=241)
    # Cluster bright peaks by radius (round to 2 decimals)
    ring_peaks = collections.defaultdict(list)
    for p in peaks[:120]:
        ring_peaks[round(p["r"], 2)].append(p)
    # Group nearby radii within 0.25
    sorted_peaks = sorted(peaks, key=lambda p: p["r"])
    ring_clusters = []
    for p in sorted_peaks:
        if p["I"] < 0.05:
            continue
        if not ring_clusters or abs(p["r"] - ring_clusters[-1]["r_mean"]) > 0.35:
            ring_clusters.append({"rs": [p["r"]], "Is": [p["I"]], "r_mean": p["r"], "count": 1})
        else:
            cl = ring_clusters[-1]
            cl["rs"].append(p["r"])
            cl["Is"].append(p["I"])
            cl["r_mean"] = sum(cl["rs"]) / len(cl["rs"])
            cl["count"] += 1
    ring_summary = [
        {"r_mean": round(cl["r_mean"], 4), "max_I": round(max(cl["Is"]), 4), "peaks_in_ring": cl["count"]}
        for cl in ring_clusters if cl["count"] >= 5
    ]
    ring_ratios = [
        round(ring_summary[i + 1]["r_mean"] / ring_summary[i]["r_mean"], 4)
        for i in range(len(ring_summary) - 1)
    ]

    # Exact Bragg peak intensities at projected dual roots k_perp -> k_par = 2*pi * P51(dual)
    # Check exact ratio phi between consecutive bright Bragg vectors along the 0-deg ray
    # Shortest dual vector in A4* has c_a4 = (1,0,0,0) * G_A4^{-1}:
    G_A4_inv_np = np.linalg.inv(G_A4_np)
    # Dual vector of a4_0: k_0 = 2*pi * M51 @ G_A4_inv[:, 0], etc.
    # Actually generate all z* in A4* with |z*|^2 <= 4 and find strongest peaks along angle 0
    U_A4_inv = cholesky_upper(G_A4_inv_np)
    dual_pts = enumerate_shifted_A4(U_A4_inv, np.zeros(4), 3.0)
    dual_c = dual_pts @ G_A4_inv_np.T
    k_par_all = 2.0 * math.pi * (dual_c @ M51.T)
    k_perp_all = dual_c @ M52.T
    k_perp_len = np.linalg.norm(k_perp_all, axis=1)
    k_par_len = np.linalg.norm(k_par_all, axis=1)
    # Inspect ray along 18 deg (where main 10-fold Bragg rings lie) as well as 0 deg
    ray18_angle = math.radians(18.0)
    u18 = np.array([math.cos(ray18_angle), math.sin(ray18_angle)])
    proj_18 = k_par_all @ u18
    perp_18 = np.abs(k_par_all[:, 0] * (-u18[1]) + k_par_all[:, 1] * u18[0])
    mask_18 = (perp_18 < 1e-8) & (proj_18 > 0.1) & (k_perp_len < 1.8) & (k_par_len < 22.0)
    ray18 = sorted(
        [(float(k_par_len[i]), float(k_perp_len[i]),
          float(abs(np.sum(np.exp(1j * (xy_a4 @ k_par_all[i])))) ** 2 / len(xy_a4) ** 2))
         for i in np.where(mask_18)[0]],
        key=lambda t: t[0],
    )
    bright_ray18 = [t for t in ray18 if t[2] > 0.05]
    exact_ray18_ratios = [round(bright_ray18[i + 1][0] / bright_ray18[i][0], 10) for i in range(len(bright_ray18) - 1)]

    # ---- 5. Exact inflation verification ----
    # (a) Pure A4: Sigma(z) for all z with |P52(z)| <= 1/phi and |P51(z)| <= R_SCR/phi
    # Verify exact integer membership in qc_A4
    set_A4_int = {rec[2] for rec in qc_A4["exact_records"]}
    infl_A4_checked = 0
    infl_A4_matched = 0
    infl_A4_max_ratio_err = 0.0
    for xy_v, p52_v, rec in zip(qc_A4["xy"], qc_A4["perp52"], qc_A4["exact_records"]):
        if math.hypot(p52_v[0], p52_v[1]) <= (1.0 / PHI + 1e-11) and math.hypot(xy_v[0], xy_v[1]) <= (R_SCR / PHI - 1e-9):
            infl_A4_checked += 1
            z_new = tuple(int(t) for t in (Sigma_np @ np.array(rec[2], dtype=np.int64)))
            if z_new in set_A4_int:
                infl_A4_matched += 1
                r_old = math.hypot(xy_v[0], xy_v[1])
                if r_old > 1e-6:
                    c_new = np.array(z_new, dtype=np.float64)
                    xy_new = M51 @ c_new
                    ratio = math.hypot(xy_new[0], xy_new[1]) / r_old
                    infl_A4_max_ratio_err = max(infl_A4_max_ratio_err, abs(ratio - PHI))

    # (b) Full 6D E8 ball (R_perp = 1.0): apply Sigma^2 on V5 (and -I on V4, i.e. y -> -y sends k -> -k = 4k mod 5, matching Sigma^2(k) = 9k = 4k mod 5!)
    # Check both Sigma (on k=0 alone) and Sigma^2 (on ALL cosets k in {0,1,4} with |x_52| <= sqrt(1 - |y|^2)/phi^2)
    Sigma2_np = Sigma_np @ Sigma_np
    Sigma2_8 = Sigma_8 * Sigma_8
    # Note: for x = y + z in E8, apply Sigma_8^2 on V5 and -I on V4:
    # Check whether (-P_V4 + Sigma^2 P_V5) maps Lambda_E8 -> Lambda_E8!
    T_infl2_8 = -PV4 + (sp.eye(8) + Ws + Winv) ** 2 * P5
    assert all(t.is_integer for t in T_infl2_8)
    assert abs(T_infl2_8.det()) == 1
    T_infl2_np = np.array([[int(x) for x in T_infl2_8.row(r)] for r in range(8)], dtype=np.int64)

    glue_np = np.array([int(x) for x in glue_vec], dtype=np.int64)
    B_ST_int = np.array([[int(x) for x in B_ST.row(r)] for r in range(8)], dtype=np.int64)
    B_A4_int = np.array([[int(x) for x in B_A4.row(r)] for r in range(8)], dtype=np.int64)

    e8_set_ball1 = set()
    e8_vecs_ball1 = []
    for rec in qc_E8_ball1["exact_records"]:
        k, yi, zi = rec
        vec = B_ST_int @ np.array(yi, dtype=np.int64) + B_A4_int @ np.array(zi, dtype=np.int64) + k * glue_np
        vt = tuple(int(t) for t in vec)
        e8_set_ball1.add(vt)
        e8_vecs_ball1.append(vt)

    infl2_checked = 0
    infl2_matched = 0
    infl2_max_ratio_err = 0.0
    for xy_v, p52_v, vt in zip(qc_E8_ball1["xy"], qc_E8_ball1["perp52"], e8_vecs_ball1):
        # Compute V4 squared norm: total norm^2 in E8 minus |xy|^2 minus |p52|^2
        v_arr = np.array(vt, dtype=np.float64)
        e8_sq = float(v_arr @ C8_np @ v_arr)
        par_sq = xy_v[0] ** 2 + xy_v[1] ** 2
        p52_sq = p52_v[0] ** 2 + p52_v[1] ** 2
        v4_sq = e8_sq - par_sq - p52_sq
        # Shrunk window: v4_sq + (phi^4)*p52_sq <= 1? Wait: T_infl2 contracts V52 by 1/phi^2!
        # Wait: if input has v4_sq + p52_sq / phi^4 ... wait: to land inside v4_sq + (p52_sq/phi^4) <= 1,
        # we check input with v4_sq + p52_sq <= 1 where T_infl2 sends p52 -> p52/phi^2 (so output has LESS p52_sq!),
        # Wait: for self-similar deflation, input needs p52_sq <= (1 - v4_sq) / phi^4!
        if p52_sq <= (1.0 - v4_sq) / (PHI ** 4) + 1e-10 and math.sqrt(par_sq) <= (R_SCR / (PHI ** 2) - 1e-9):
            infl2_checked += 1
            v_new = tuple(int(t) for t in (T_infl2_np @ np.array(vt, dtype=np.int64)))
            if v_new in e8_set_ball1:
                infl2_matched += 1
                if par_sq > 1e-8:
                    vn_f = np.array(v_new, dtype=np.float64)
                    r_new = math.hypot(float(e1 @ C8_np @ vn_f), float(e2 @ C8_np @ vn_f))
                    infl2_max_ratio_err = max(infl2_max_ratio_err, abs(r_new / math.sqrt(par_sq) - PHI ** 2))

    # ---- 6. Window shift (phason) experiments ----
    def match_shift(base_xy: np.ndarray, shifted_xy: np.ndarray, r_check: float = 6.8) -> dict:
        b = base_xy[np.linalg.norm(base_xy, axis=1) <= r_check]
        s = shifted_xy[np.linalg.norm(shifted_xy, axis=1) <= r_check]
        d2 = np.sum((b[:, None, :] - s[None, :, :]) ** 2, axis=2)
        b_match = np.min(d2, axis=1) < 1e-10
        s_match = np.min(d2, axis=0) < 1e-10
        unchanged = b[b_match]
        disappeared = b[~b_match]
        appeared = s[~s_match]
        # Pair disappeared with appeared to inspect jump lengths
        flips = []
        jump_lens = collections.Counter()
        if len(disappeared) > 0 and len(appeared) > 0:
            fd = np.sqrt(np.sum((disappeared[:, None, :] - appeared[None, :, :]) ** 2, axis=2))
            used_a = set()
            pairs = sorted(
                [(float(fd[i, j]), i, j) for i in range(len(disappeared)) for j in range(len(appeared)) if fd[i, j] < 1.2],
                key=lambda t: t[0],
            )
            used_d = set()
            for dist, i, j in pairs:
                if i not in used_d and j not in used_a:
                    used_d.add(i)
                    used_a.add(j)
                    flips.append((float(disappeared[i, 0]), float(disappeared[i, 1]), float(appeared[j, 0]), float(appeared[j, 1])))
                    jump_lens[round(dist, 5)] += 1
        return {
            "base_count": int(len(b)),
            "shifted_count": int(len(s)),
            "unchanged": int(len(unchanged)),
            "disappeared": int(len(disappeared)),
            "appeared": int(len(appeared)),
            "paired_flips": len(flips),
            "jump_lengths": dict(sorted(jump_lens.items())),
            "_arrays": (unchanged, disappeared, appeared, flips),
        }

    phason_A4 = []
    phason_15_arrays = None
    for eps in (0.02, 0.05, 0.10, 0.15, 0.25, 0.40):
        sh = cut_and_project_E8(7.2, 1.0, only_k0=True, shift_v52=np.array([eps, 0.0]))
        m = match_shift(qc_A4["xy"], sh["xy"], r_check=6.8)
        if eps == 0.15:
            phason_15_arrays = m["_arrays"]
        phason_A4.append({"eps": eps, **{k: v for k, v in m.items() if k != "_arrays"}})

    phason_E8_v52 = []
    for eps in (0.05, 0.15, 0.30):
        sh = cut_and_project_E8(7.2, 1.0, only_k0=False, shift_v52=np.array([eps, 0.0]))
        m = match_shift(qc_E8_ball1["xy"], sh["xy"], r_check=6.8)
        phason_E8_v52.append({"eps": eps, **{k: v for k, v in m.items() if k != "_arrays"}})

    # Shift along V4 (b direction = E_V4[:,0], and a still-weight direction in V4)
    v4_shift_b = []
    for eps in (0.05, 0.15, 0.30, 0.50):
        sh = cut_and_project_E8(7.2, 1.0, only_k0=False, shift_v4=np.array([eps, 0.0, 0.0, 0.0]))
        v4_shift_b.append({"eps_b": eps, "total": int(len(sh["xy"])), "cosets": sh["layer_counts_by_coset"]})

    # Minimal still weight direction in V4 orthonormal coords
    g_v4_unit = (g_st_np @ MV4.T)
    g_v4_unit = g_v4_unit / np.linalg.norm(g_v4_unit)
    v4_shift_still = []
    for eps in (0.05, 0.15, 0.30, 0.50):
        sh = cut_and_project_E8(7.2, 1.0, only_k0=False, shift_v4=eps * g_v4_unit)
        v4_shift_still.append({"eps_still_weight": eps, "total": int(len(sh["xy"])), "cosets": sh["layer_counts_by_coset"]})

    # ---- 7. Generate 4 standalone SVG files ----
    write_svg_pattern(
        os.path.join(HERE, "screen_A4.svg"),
        "Five-fold quasicrystal on V_(5,1) (pure A4 cut, R_2 = 1.0)",
        f"{len(xy_a4)} points within R = {R_SCR}; bonds {root_d:.4f} (360 edges) and {min_d:.4f} (10 edges, ratio phi)",
        [(xy_a4, "#1d3557", 2.8, f"A4 slice (k=0): {len(xy_a4)} points")],
        bonds=bond_segs,
        r_lim=7.2,
    )
    k_arr = qc_E8_ball1["k"]
    xy_e8 = qc_E8_ball1["xy"]
    write_svg_pattern(
        os.path.join(HERE, "screen_E8_ball.svg"),
        "E8 covering-radius ball cut-and-project onto V_(5,1) (|x_perp| <= 1.0)",
        f"{len(xy_e8)} points total: k=0 slice ({np.sum(k_arr==0)}) plus k=+-1 cosets ({np.sum(k_arr!=0)}, |x_V4|^2 = 4/5)",
        [
            (xy_e8[k_arr == 0], "#1d3557", 2.8, f"k = 0 (x_V4 = 0): {int(np.sum(k_arr==0))} pts"),
            (xy_e8[k_arr == 1], "#c0392b", 2.2, f"k = 1 (|x_V4|^2=4/5): {int(np.sum(k_arr==1))} pts"),
            (xy_e8[k_arr == 4], "#2a9d8f", 2.2, f"k = 4 (|x_V4|^2=4/5): {int(np.sum(k_arr==4))} pts"),
        ],
        bonds=None,
        r_lim=7.2,
    )
    write_svg_diffraction(
        os.path.join(HERE, "diffraction_5fold.svg"),
        ks_x, I2d,
        [r["r_mean"] for r in ring_summary[:5]],
    )
    unch, dis, app, flp = phason_15_arrays
    write_svg_phason(os.path.join(HERE, "phason_shift.svg"), unch, dis, app, flp, eps=0.15)

    # ---- 8. Save results.json and print readable report ----
    results = {
        "exact_algebra": {
            "K_sq_equals_5P5": True,
            "P51_P52_orthogonal_idempotents": True,
            "G_A4_det": 5,
            "G_still_det": 5,
            "glue_group_E8_mod_A4plusA4": "Z/5Z",
            "coset_counts_among_240_roots": dict(sorted(coset_counts_240.items())),
            "Sigma_matrix_on_A4": [[int(x) for x in Sigma_mat.row(r)] for r in range(4)],
            "Sigma_det": int(Sigma_mat.det()),
            "Sigma_eigenvalues_V51_V52": ["phi (x2)", "-1/phi (x2)"],
            "Sigma_coset_multiplier_mod_5": int(sigma_coset_mult),
            "T_infl2_unimodular_on_E8": True,
            "roots_240_by_P51_sq_norm": dict(sorted(root_p51_sq.items())),
        },
        "datasets": {
            "A4_R2_1": {"count": int(len(qc_A4["xy"])), "cosets": qc_A4["layer_counts_by_coset"]},
            "A4_R2_sqrt4_5": {"count": int(len(qc_A4_r45["xy"])), "cosets": qc_A4_r45["layer_counts_by_coset"]},
            "E8_ball_lt4_5": {"count": int(len(qc_E8_ball_lt45["xy"])), "cosets": qc_E8_ball_lt45["layer_counts_by_coset"]},
            "E8_ball_R1": {
                "count": int(len(qc_E8_ball1["xy"])),
                "cosets": qc_E8_ball1["layer_counts_by_coset"],
                "v4_norms_sq": qc_E8_ball1["counts_by_v4_norm_sq"],
            },
            "E8_ball_sqrt2": {
                "count": int(len(qc_E8_ball_sqrt2["xy"])),
                "cosets": qc_E8_ball_sqrt2["layer_counts_by_coset"],
                "v4_norms_sq": qc_E8_ball_sqrt2["counts_by_v4_norm_sq"],
            },
        },
        "symmetry_and_aperiodicity": [sym_A4, sym_E8_1],
        "bonds_A4": bonds_A4,
        "bonds_E8_ball_R1_raw_with_multiplicity": bonds_E8_1,
        "bonds_E8_ball_R1_distinct_2d": bonds_E8_1_distinct2d,
        "E8_ball_R1_distinct_2d_count": int(len(unique_e8_2d)),
        "diffraction_A4": {
            "bright_rings_grid": ring_summary[:6],
            "ring_ratios_grid": ring_ratios[:5],
            "bright_peaks_ray18_exact_dual": [
                {"k_par": round(t[0], 6), "k_perp": round(t[1], 6), "I": round(t[2], 4)}
                for t in bright_ray18[:6]
            ],
            "exact_ray18_peak_ratios": exact_ray18_ratios[:5],
        },
        "inflation": {
            "pure_A4_Sigma_factor_phi": {
                "checked": infl_A4_checked,
                "matched": infl_A4_matched,
                "max_ratio_err_from_phi": infl_A4_max_ratio_err,
            },
            "full_E8_ball_R1_Tinfl2_factor_phi_sq": {
                "checked": infl2_checked,
                "matched": infl2_matched,
                "max_ratio_err_from_phi_sq": infl2_max_ratio_err,
            },
        },
        "window_shifts": {
            "A4_V52_phason": phason_A4,
            "E8_ball_R1_V52_phason": phason_E8_v52,
            "E8_ball_R1_V4_shift_along_b": v4_shift_b,
            "E8_ball_R1_V4_shift_along_still_weight": v4_shift_still,
        },
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print("run2247: Five-fold quasicrystal screen on V_(5,1) from W (Addendum 2)")
    print("=" * 72)
    print("Exact algebra:")
    print(f"  K^2 = 5*P5 verified; P51 (72 deg) and P52 (144 deg) swapped by sqrt(5) -> -sqrt(5).")
    print(f"  A4 = Lambda_E8 cap V5 (det 5), A4^still = Lambda_E8 cap V4 (det 5), glue E8/(A4^still+A4) = Z/5Z.")
    print(f"  240 roots by glue coset: {results['exact_algebra']['coset_counts_among_240_roots']}")
    print(f"  240 roots by |P51(r)|^2: {results['exact_algebra']['roots_240_by_P51_sq_norm']}")
    print(f"  Integer inflation Sigma = (I + W + W^-1)|_V5: det={Sigma_mat.det()}, coset multiplier={sigma_coset_mult} mod 5")
    print(f"  Sigma matrix on A4 basis: {results['exact_algebra']['Sigma_matrix_on_A4']}")
    print()
    print("Cut-and-project datasets:")
    for k, v in results["datasets"].items():
        print(f"  {k}: {v}")
    print()
    print("Symmetry & aperiodicity:")
    for s in results["symmetry_and_aperiodicity"]:
        print(" ", s)
    print()
    print("Bond statistics (pure A4):", bonds_A4)
    print(f"Bond statistics (E8 ball R=1, raw 711 pts -> {len(unique_e8_2d)} distinct 2D points):", bonds_E8_1_distinct2d)
    print()
    print("Diffraction (pure A4):")
    print("  Bright rings (grid):", ring_summary[:6], "ratios:", ring_ratios[:5])
    print("  Exact ray-18-deg dual peaks:", results["diffraction_A4"]["bright_peaks_ray18_exact_dual"])
    print("  Exact ray-18-deg ratios (compare phi = 1.6180339887):", exact_ray18_ratios[:5])
    print()
    print("Exact inflation checks:")
    print("  Pure A4 (Sigma, factor phi):", results["inflation"]["pure_A4_Sigma_factor_phi"])
    print("  Full E8 ball R=1 (Sigma^2 + (-PV4), factor phi^2):", results["inflation"]["full_E8_ball_R1_Tinfl2_factor_phi_sq"])
    print()
    print("Window shifts (V_{5,2} phasons vs V_4 shifts):")
    for row in phason_A4:
        print("  A4 V52 shift:", row)
    for row in phason_E8_v52:
        print("  E8 V52 shift:", row)
    for row in v4_shift_b:
        print("  E8 V4 shift (b):", row)
    for row in v4_shift_still:
        print("  E8 V4 shift (still weight):", row)


if __name__ == "__main__":
    main()
