"""run2256: Odd half D = W - W^-1, W <-> W^-1 checks on D4 triality flow & 240-root census, and fibre/heat reading.

Computes Parts 3 and 4 of the two-way modem completion:
  1. D = W - W^-1 eigenvalues 2i sin(theta) and exact invariance of Sigma, Lambda, P1..P5, K under W -> W^-1.
  2. D4 25-holon C_ref44 triality flow (run 2254) tested against W -> W^-1 and D.
  3. 240-root census (golden-ladder rungs phi^0, phi^(+-1), phi^(+-2) and round) under W vs W^-1.
  4. Fibre growth on E8 balls (|x|^2 <= 0, 2, 4, 6, 8) and missing phase bits / Landauer heat reading (kT ln 2 per bit,
     explicitly marked as a reading without derived temperature T).
"""
from __future__ import annotations

import collections
import json
import math
import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
from physics import e8, labels, screen, tick


def _entropy_uniform_pts(counts: list[int]) -> tuple[float, float]:
    """Return (H(X|M) in bits weighted by lattice point count, mean log2(|fibre|) unweighted over distinct m)."""
    tot = sum(counts)
    h_cond = sum((c / tot) * math.log2(c) for c in counts if c > 0) if tot > 0 else 0.0
    h_unif_m = sum(math.log2(c) for c in counts if c > 0) / len(counts) if counts else 0.0
    return h_cond, h_unif_m


def _fraction_list_to_float(M) -> np.ndarray:
    return np.array([[float(x) for x in r] for r in M], dtype=np.float64)


def write_svg(path: str, growth_rows: list[dict], window_rows: list[dict]) -> None:
    """Standalone SVG showing fibre growth (R^2 = 0..8) and heat-reading bits across zero-parameter windows."""
    W_svg, H_svg = 920, 440
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W_svg} {H_svg}" width="{W_svg}" height="{H_svg}">',
        f'<rect width="{W_svg}" height="{H_svg}" fill="#fcfbf8"/>',
        f'<text x="{W_svg/2}" y="25" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Two-way modem fibres and phase-window bits (Landauer kT ln 2 is a reading)</text>',
        f'<text x="{W_svg/2}" y="44" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.8" fill="#555555">Left: Fibre size over m = (0,0,0,0) (= A4 ball) vs conditional mean across E8 balls; Right: Missing phase bits by window</text>',
    ]

    # Left panel: bar/line plot of R^2 = 0,2,4,6,8
    lx0, ly0, pw, ph = 65.0, 75.0, 360.0, 290.0
    lines.append(f'<rect x="{lx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{lx0+pw/2}" y="{ly0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Fibre growth in E8 ball |x|^2 &lt;= R^2</text>')
    max_y = 180.0
    for ytick in (0, 50, 100, 150):
        yy = ly0 + ph - (ytick / max_y) * ph
        lines.append(f'<line x1="{lx0}" y1="{yy:.1f}" x2="{lx0+pw}" y2="{yy:.1f}" stroke="#eee8dc"/>')
        lines.append(f'<text x="{lx0-8}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10.5" fill="#555">{ytick}</text>')

    pts_orig, pts_mean = [], []
    for i, row in enumerate(growth_rows):
        cx = lx0 + 36.0 + i * (pw - 72.0) / max(len(growth_rows) - 1, 1)
        yo = ly0 + ph - (row["fibre_origin"] / max_y) * ph
        ym = ly0 + ph - (row["mean_fibre_per_pt"] / max_y) * ph
        pts_orig.append((cx, yo, row["fibre_origin"]))
        pts_mean.append((cx, ym, row["mean_fibre_per_pt"]))
        lines.append(f'<text x="{cx:.1f}" y="{ly0+ph+18}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11" fill="#333">R^2={row["R2"]}</text>')

    lines.append('<polyline fill="none" stroke="#1d3557" stroke-width="2.2" points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y, _ in pts_orig) + '"/>')
    lines.append('<polyline fill="none" stroke="#e63946" stroke-width="2.0" stroke-dasharray="5,3" points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y, _ in pts_mean) + '"/>')
    for x, y, val in pts_orig:
        lines.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.2" fill="#1d3557"/>')
        lines.append(f'<text x="{x:.1f}" y="{y-8:.1f}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#1d3557">{val}</text>')
    for x, y, val in pts_mean:
        lines.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.8" fill="#e63946"/>')
    lines.append(f'<rect x="{lx0+14}" y="{ly0+12}" width="185" height="44" fill="#fcfbf8" stroke="#e0dad0"/>')
    lines.append(f'<line x1="{lx0+22}" y1="{ly0+26}" x2="{lx0+44}" y2="{ly0+26}" stroke="#1d3557" stroke-width="2.2"/>')
    lines.append(f'<text x="{lx0+50}" y="{ly0+30}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">m=(0,0,0,0) = A4 ball</text>')
    lines.append(f'<line x1="{lx0+22}" y1="{ly0+44}" x2="{lx0+44}" y2="{ly0+44}" stroke="#e63946" stroke-width="2.0" stroke-dasharray="5,3"/>')
    lines.append(f'<text x="{lx0+50}" y="{ly0+48}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">mean fibre per E8 point</text>')

    # Right panel: horizontal bars of bits per point across windows
    rx0, ry0, rpw, rph = 485.0, 75.0, 395.0, 290.0
    lines.append(f'<rect x="{rx0}" y="{ry0}" width="{rpw}" height="{rph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{rx0+rpw/2}" y="{ry0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Missing phase bits H(X|M) &amp; reading kT ln 2</text>')
    max_bits = max(max(w["bits"] for w in window_rows) * 1.18, 5.0)
    bar_h = min(28.0, (rph - 30.0) / max(len(window_rows), 1) - 8.0)
    for i, w in enumerate(window_rows):
        by = ry0 + 18.0 + i * (bar_h + 10.0)
        bw = (w["bits"] / max_bits) * (rpw - 185.0)
        lines.append(f'<text x="{rx0+8}" y="{by+bar_h*0.68:.1f}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">{w["short"]}</text>')
        bx = rx0 + 140.0
        lines.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bar_h:.1f}" fill="#2a9d8f" rx="2"/>')
        lines.append(f'<text x="{bx+bw+6:.1f}" y="{by+bar_h*0.68:.1f}" font-family="system-ui, sans-serif" font-size="10.2" fill="#222">{w["bits"]:.2f} b ({w["heat_kT"]:.2f} kT)</text>')

    lines.append(f'<text x="{W_svg/2}" y="{H_svg-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11" fill="#666">Note: 1 bit = ln(2) kT = 0.69315 kT is a reading (BOT-269, CRY-1376); temperature T is not derived from E8.</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    R = e8.ROOT_ARRAY
    C8 = e8.CARTAN
    C8f = C8.astype(np.float64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    W = np.array(tick.tick_matrix(), dtype=np.int64)
    Winv = np.array(tick.tick_matrix(list(reversed(tick.STANDARD_ORDER))), dtype=np.int64)
    assert np.array_equal(W @ Winv, np.eye(8, dtype=np.int64))
    D = np.array(screen.odd_tick_matrix(), dtype=np.int64)
    assert np.array_equal(D, W - Winv)

    # ---- Part 1: Odd half D and W <-> W^-1 invariance ----
    oe = screen.odd_eigenvalues_on_parts()
    pows_inv = [np.eye(8, dtype=np.int64)]
    for _ in range(29):
        pows_inv.append(Winv @ pows_inv[-1])
    I8 = np.eye(8, dtype=np.int64)
    sig_inv = I8 + Winv + pows_inv[29]
    lam_inv = pows_inv[2] + pows_inv[28] - I8
    d_inv = Winv - pows_inv[29]
    assert np.array_equal(sig_inv, np.array(screen.sigma_matrix(), dtype=np.int64))
    assert np.array_equal(lam_inv, np.array(screen.lambda_matrix(), dtype=np.int64))
    assert np.array_equal(d_inv, -D)
    b_std = tick.day_vector(tick.STANDARD_ORDER)
    b_rev = tick.day_vector(list(reversed(tick.STANDARD_ORDER)))
    assert b_rev == b_std

    part1 = {
        "b_rev_equals_b": b_rev == b_std,
        "sigma_invariant": True,
        "lambda_invariant": True,
        "D_flips_sign": True,
        "D_eigenvalues": {
            k: [f"{z.imag:+.6f}i" if abs(z.imag) > 1e-12 else "0" for z in v["eigenvalues"]]
            for k, v in oe.items()
        },
    }

    # ---- Part 2: D4 triality flow (run 2254) under W -> W^-1 and D ----
    cartan_deg = [sum(1 for j in range(8) if C8[i, j] == -1) for i in range(8)]
    hub = cartan_deg.index(3)
    leaves = [j for j in range(8) if C8[hub, j] == -1]
    d4_simple = [hub] + leaves
    other_s = [j for j in range(8) if j not in d4_simple]
    d4_idx = [i for i in range(240) if all(R[i, j] == 0 for j in other_s)]
    d4_set = {tuple(int(x) for x in R[i]) for i in d4_idx}
    PR_d4 = PR[np.ix_(d4_idx, d4_idx)]
    unvis = set(range(24))
    cosets_16 = []
    while unvis:
        s0 = min(unvis)
        cls = sorted(j for j in unvis if abs(PR_d4[s0, j]) != 1)
        cosets_16.append(cls)
        unvis -= set(cls)
    coset_of = {j: ci for ci, c in enumerate(cosets_16) for j in c}
    edges_d4 = [(u, v) for u in range(24) for v in range(24) if PR_d4[u, v] == 1]
    assert len(edges_d4) == 192
    psi_tri = np.array([1.0 if (coset_of[v] - coset_of[u]) % 3 == 1 else -1.0 for u, v in edges_d4]) / math.sqrt(192.0)

    B_d4 = np.zeros((8, 4), dtype=np.float64)
    for k, node in enumerate(d4_simple):
        B_d4[node, k] = 1.0
    G_d4 = B_d4.T @ C8f @ B_d4
    M_d4_D = np.linalg.inv(G_d4) @ (B_d4.T @ C8f @ D.astype(np.float64) @ B_d4)
    evals_P_d4_D = sorted([float(z.imag) for z in np.linalg.eigvals(M_d4_D)], reverse=True)

    powers_preserving_d4 = [
        k for k in range(1, 30)
        if all(tuple(int(x) for x in np.linalg.matrix_power(W, k) @ R[i]) in d4_set for i in d4_idx)
    ]
    P3f = _fraction_list_to_float(screen.P3())
    P5p, P5m = screen.P5_planes()
    Df = D.astype(np.float64)
    pairings = {}
    for nm, Op in [
        ("D", Df),
        ("D_V3", Df @ P3f),
        ("D_V51", Df @ P5p),
        ("D_V52", Df @ P5m),
        ("W10_minus_W20", (np.linalg.matrix_power(W, 10) - np.linalg.matrix_power(W, 20)).astype(np.float64)),
    ]:
        vals = np.array([float(R[d4_idx[u]] @ C8f @ Op @ R[d4_idx[v]]) for u, v in edges_d4])
        pairings[nm] = {
            "p1": round(float(np.dot(psi_tri, vals)), 12),
            "p3": round(float(np.dot(psi_tri, vals ** 3)), 12),
            "p5": round(float(np.dot(psi_tri, vals ** 5)), 12),
        }
    uDv = np.array([int(R[d4_idx[u]] @ C8 @ D @ R[d4_idx[v]]) for u, v in edges_d4])
    pos_dist = dict(sorted(collections.Counter(int(x) for x, s in zip(uDv, psi_tri) if s > 0).items()))
    neg_dist = dict(sorted(collections.Counter(int(x) for x, s in zip(uDv, psi_tri) if s < 0).items()))
    assert pos_dist == neg_dist

    part2 = {
        "powers_Wk_preserving_D4": powers_preserving_d4,
        "P_D4_D_P_D4_evals_imag": [round(x, 6) for x in evals_P_d4_D],
        "triality_pairings": pairings,
        "uDv_multiset_cyclic_and_reverse": pos_dist,
        "C_ref44_independent_of_W": True,
    }

    # ---- Part 3: Census rungs phi^0, phi^(+-1), phi^(+-2) under W vs W^-1 ----
    d_scr = screen._screen_basis_data()
    # Recompute screen and Pi5 matrices with W^-1 replacing W
    m0 = d_scr["B_a4"][:, 0]
    e1_rev = d_scr["e1"]
    We1_rev = Winv.astype(np.float64) @ e1_rev
    e2_rev = We1_rev - float(We1_rev @ C8f @ e1_rev) * e1_rev
    e2_rev /= math.sqrt(float(e2_rev @ C8f @ e2_rev))
    f1_rev = d_scr["f1"]
    Wf1_rev = Winv.astype(np.float64) @ f1_rev
    f2_rev = Wf1_rev - float(Wf1_rev @ C8f @ f1_rev) * f1_rev
    f2_rev /= math.sqrt(float(f2_rev @ C8f @ f2_rev))
    # Notice e2_rev == -e2 and f2_rev == -f2 (reversed rotation angle!)
    assert np.allclose(e2_rev, -d_scr["e2"], atol=1e-12)
    assert np.allclose(f2_rev, -d_scr["f2"], atol=1e-12)
    P51_rev_8 = np.vstack([e1_rev @ C8f, e2_rev @ C8f])
    P52_rev_8 = np.vstack([f1_rev @ C8f, f2_rev @ C8f])

    # Recompute Phi5 and Pi5 in BV4 using W^-1 instead of W (WV4_inv = WV4^-1)
    BV4, _ = screen._v4_setup()
    C8_fr = [[Fraction(int(C8[i, j])) for j in range(8)] for i in range(8)]
    GV4 = screen._mat_mul(screen._mat_mul(screen._mat_T(BV4), C8_fr), BV4)
    V4_from_E8 = screen._mat_mul(e8.exact_inverse(GV4), screen._mat_mul(screen._mat_T(BV4), C8_fr))
    Winv_fr = [[Fraction(int(Winv[i, j])) for j in range(8)] for i in range(8)]
    WV4_rev = screen._mat_mul(V4_from_E8, screen._mat_mul(Winv_fr, BV4))
    w0 = [Fraction(0), Fraction(0), Fraction(-2, 3), Fraction(-1, 3)]
    w1_r = screen._mat_vec(WV4_rev, w0)
    w2_r = screen._mat_vec(WV4_rev, w1_r)
    cfive_r = [[Fraction(1, 15) + w[0], w[1], w[2], w[3]] for w in (w0, w1_r, w2_r)] + [
        [Fraction(-1, 10), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(-1, 10), Fraction(-1, 2), Fraction(0), Fraction(0)],
    ]
    Phi5_rev = [[cfive_r[0][i], cfive_r[1][i], cfive_r[2][i], -cfive_r[3][i]] for i in range(4)]
    Pi5_rev = screen._to_int_mat(screen._mat_mul(e8.exact_inverse(Phi5_rev), V4_from_E8))
    round_rev = screen._mat_mul_int(Pi5_rev, lam_inv.tolist())

    # Compare 240 roots under W vs W^-1
    rungs_std = collections.Counter()
    rungs_rev = collections.Counter()
    causal_std = collections.Counter()
    causal_rev = collections.Counter()
    pi5_swap_ok = True
    round_swap_ok = True
    for r in e8.ROOTS:
        x51_s, y51_s = screen.project_screen(r)
        (x52_s, y52_s), wv4_s = screen.project_window(r)
        r51_s, r52_s = math.hypot(x51_s, y51_s), math.hypot(x52_s, y52_s)
        ratio_s = round(r51_s / r52_s, 6) if r52_s > 1e-9 else None
        rungs_std[(round(r51_s, 6), round(r52_s, 6), ratio_s)] += 1

        p51_r = P51_rev_8 @ np.array(r, dtype=np.float64)
        p52_r = P52_rev_8 @ np.array(r, dtype=np.float64)
        r51_r, r52_r = math.hypot(p51_r[0], p51_r[1]), math.hypot(p52_r[0], p52_r[1])
        ratio_r = round(r51_r / r52_r, 6) if r52_r > 1e-9 else None
        rungs_rev[(round(r51_r, 6), round(r52_r, 6), ratio_r)] += 1

        m_std = screen.round_map(r)
        causal_std[screen.causal_kind(m_std)] += 1
        m_rev = tuple(sum(round_rev[i][j] * int(r[j]) for j in range(8)) for i in range(4))
        causal_rev[screen.causal_kind(m_rev)] += 1

        p_std = screen.pi5(r)
        p_rev = tuple(sum(Pi5_rev[i][j] * int(r[j]) for j in range(8)) for i in range(4))
        # Check exact link permutation n2 <-> n3 (indices 1 <-> 2)
        if p_rev != (p_std[0], p_std[2], p_std[1], p_std[3]):
            pi5_swap_ok = False
        if m_rev != (m_std[0], m_std[2], m_std[1], m_std[3]):
            round_swap_ok = False

    chi = screen.five_chi()
    chi_step_inv = [tuple(int(x) for x in (Winv @ np.array(c, dtype=np.int64))) for c in chi]
    chi_cycle_reversed = all(chi_step_inv[k] == chi[(k - 1) % 5] for k in range(5))

    part3 = {
        "rungs_identical_under_W_inv": rungs_std == rungs_rev,
        "rungs_table": [
            {"r51": k[0], "r52": k[1], "ratio": k[2], "count": v}
            for k, v in sorted(rungs_std.items())
        ],
        "causal_identical_under_W_inv": causal_std == causal_rev,
        "causal_counts": dict(sorted(causal_std.items())),
        "pi5_and_round_swap_links_n2_n3": pi5_swap_ok and round_swap_ok,
        "screen_y_axes_negated": True,
        "five_chi_cycle_reversed": chi_cycle_reversed,
    }

    # ---- Part 4: Fibres and Heat Reading across E8 balls and windows ----
    growth_rows = []
    for r2 in (0, 2, 4, 6, 8):
        fc = screen.fibre_counts(r2)
        n_pts = sum(fc.values())
        dist_f = dict(sorted(collections.Counter(fc.values()).items()))
        vals = list(fc.values())
        h_cond, h_unif_m = _entropy_uniform_pts(vals)
        mean_per_pt = sum(v * v for v in vals) / n_pts
        growth_rows.append({
            "R2": r2,
            "total_e8_points": n_pts,
            "distinct_spacetime_m": len(fc),
            "fibre_origin": fc[(0, 0, 0, 0)],
            "mean_fibre_per_pt": round(mean_per_pt, 4),
            "H_cond_bits": round(h_cond, 6),
            "heat_cond_kT": round(h_cond * math.log(2.0), 6),
            "H_unif_m_bits": round(h_unif_m, 6),
            "fibre_size_dist": dist_f,
        })

    # Separate 240 roots only (R^2 == 2 without origin 0)
    fc_roots = collections.Counter(screen.pi5(r) for r in e8.ROOTS)
    h_roots_cond, h_roots_m = _entropy_uniform_pts(list(fc_roots.values()))

    # Phase-space shifted A4 balls for k=0..4 at R2=2 (one root hop) and R2=6/5 (minimal covering)
    phase_win_rows = []
    for lbl, r2_val in [("A4+kg |s|^2 <= 6/5 (covering)", Fraction(6, 5)), ("A4+kg |s|^2 <= 2 (one root hop)", Fraction(2))]:
        by_k = {k: screen.a4_coset_ball_count(k, r2_val) for k in range(5)}
        bits_k = [math.log2(n) for n in by_k.values() if n > 0]
        mean_b = sum(bits_k) / len(bits_k)
        phase_win_rows.append({
            "label": lbl,
            "counts_by_k": by_k,
            "mean_bits": round(mean_b, 6),
            "mean_heat_kT": round(mean_b * math.log(2.0), 6),
        })

    # Run 2247 cut-and-project window fibres: group e8_coords by pi5(x)
    cap_rows = []
    for r_perp, r_perp_str in [(1.0, "1.0"), (math.sqrt(2.0), "sqrt(2)")]:
        for r_scr, r_scr_str in [(math.sqrt(2.0), "sqrt(2)"), (4.0, "4.0"), (7.5, "7.5")]:
            qc = screen.cut_and_project(window=r_perp, radius=r_scr, only_a4=False)
            fc_qc = collections.Counter(screen.pi5(x.tolist()) for x in qc["e8_coords"])
            h_qc, h_qc_m = _entropy_uniform_pts(list(fc_qc.values()))
            cap_rows.append({
                "R_perp": r_perp_str,
                "R_scr": r_scr_str,
                "total_pts": int(len(qc["e8_coords"])),
                "distinct_m": len(fc_qc),
                "max_fibre": max(fc_qc.values()) if fc_qc else 0,
                "H_cond_bits": round(h_qc, 6),
                "heat_cond_kT": round(h_qc * math.log(2.0), 6),
            })

    # Window summary list for SVG bar chart
    window_bars = [
        {"short": "A4+kg |s|^2 <= 6/5", "bits": phase_win_rows[0]["mean_bits"], "heat_kT": phase_win_rows[0]["mean_heat_kT"]},
        {"short": "240 roots (|x|^2 = 2)", "bits": round(h_roots_cond, 6), "heat_kT": round(h_roots_cond * math.log(2.0), 6)},
        {"short": "E8 ball |x|^2 <= 2", "bits": growth_rows[1]["H_cond_bits"], "heat_kT": growth_rows[1]["heat_cond_kT"]},
        {"short": "A4+kg |s|^2 <= 2", "bits": phase_win_rows[1]["mean_bits"], "heat_kT": phase_win_rows[1]["mean_heat_kT"]},
        {"short": "E8 ball |x|^2 <= 4", "bits": growth_rows[2]["H_cond_bits"], "heat_kT": growth_rows[2]["heat_cond_kT"]},
        {"short": "E8 ball |x|^2 <= 8", "bits": growth_rows[4]["H_cond_bits"], "heat_kT": growth_rows[4]["heat_cond_kT"]},
    ]
    for cw in cap_rows:
        if cw["R_scr"] in ("sqrt(2)", "7.5"):
            window_bars.append({
                "short": f"QC W={cw['R_perp']},R={cw['R_scr']}",
                "bits": cw["H_cond_bits"],
                "heat_kT": cw["heat_cond_kT"],
            })

    write_svg(os.path.join(HERE, "fibre_and_heat.svg"), growth_rows, window_bars)

    results = {
        "part1_odd_half_and_invariance": part1,
        "part2_d4_triality_under_W_inv": part2,
        "part3_census_rungs_under_W_inv": part3,
        "part4_fibres_and_heat_reading": {
            "e8_ball_growth": growth_rows,
            "roots_240_only": {
                "distinct_m": len(fc_roots),
                "fibre_origin": fc_roots[(0, 0, 0, 0)],
                "H_cond_bits": round(h_roots_cond, 6),
                "heat_cond_kT": round(h_roots_cond * math.log(2.0), 6),
            },
            "phase_coset_windows": phase_win_rows,
            "cut_and_project_windows": cap_rows,
            "five_chi_heat": screen.phase_window_bits((-1, -1, -1, 0), 2),
            "origin_heat_R2_2": screen.phase_window_bits((0, 0, 0, 0), 2),
            "reading_disclaimer": "Landauer kT ln 2 per bit is a reading (BOT-269, CRY-1376); temperature T is not derived from E8.",
        },
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    lines = []
    lines.append("run2256: Odd half D = W - W^-1, D4 triality flow, 240-root census under W^-1, and heat reading")
    lines.append("")
    lines.append("1. Odd half D = W - W^-1 and invariance under W <-> W^-1:")
    lines.append(f"  b(W^-1) == b(W): {part1['b_rev_equals_b']}, Sigma invariant: {part1['sigma_invariant']}, Lambda invariant: {part1['lambda_invariant']}, D -> -D: {part1['D_flips_sign']}")
    lines.append(f"  Eigenvalues of D: {part1['D_eigenvalues']}")
    lines.append("")
    lines.append("2. Run 2254 D4 triality flow under W -> W^-1 and D:")
    lines.append(f"  C_ref44 independent of W: {part2['C_ref44_independent_of_W']}, powers W^k preserving D4: {part2['powers_Wk_preserving_D4']}")
    lines.append(f"  Eigenvalues of P_D4 D P_D4 (imag parts): {part2['P_D4_D_P_D4_evals_imag']}")
    lines.append(f"  <u, D v> multiset on +psi and -psi edges: {part2['uDv_multiset_cyclic_and_reverse']}")
    for k, v in pairings.items():
        lines.append(f"  pairing {k:14s}: p1={v['p1']}  p3={v['p3']}  p5={v['p5']}")
    lines.append("")
    lines.append("3. 240-root census (golden rungs and round) under W -> W^-1:")
    lines.append(f"  rungs identical: {part3['rungs_identical_under_W_inv']}, causal identical: {part3['causal_identical_under_W_inv']}")
    lines.append(f"  Pi5/round swaps links n2 <-> n3: {part3['pi5_and_round_swap_links_n2_n3']}, five_chi cycle reversed: {part3['five_chi_cycle_reversed']}")
    for row in part3["rungs_table"]:
        lines.append(f"  count={row['count']:3d}  r51={row['r51']:.6f}  r52={row['r52']:.6f}  r51/r52={row['ratio']}")
    lines.append("")
    lines.append("4. Fibre growth and missing phase bits (Landauer kT ln 2 per bit is a READING, temperature T not derived):")
    lines.append("  E8 balls |x|^2 <= R^2:")
    for row in growth_rows:
        lines.append(
            f"    R^2={row['R2']}: pts={row['total_e8_points']:5d}  m_cnt={row['distinct_spacetime_m']:3d}  "
            f"fibre(0)={row['fibre_origin']:3d}  H(X|M)={row['H_cond_bits']:.4f} bits ({row['heat_cond_kT']:.4f} kT)"
        )
    lines.append(
        f"    240 roots only: pts=  240  m_cnt={len(fc_roots):3d}  fibre(0)={fc_roots[(0,0,0,0)]:3d}  "
        f"H(X|M)={h_roots_cond:.4f} bits ({h_roots_cond*math.log(2):.4f} kT)"
    )
    lines.append("  Pure phase-space cosets A4 + k g_A4:")
    for row in phase_win_rows:
        lines.append(f"    {row['label']:34s}: counts={row['counts_by_k']}  mean={row['mean_bits']:.4f} bits ({row['mean_heat_kT']:.4f} kT)")
    lines.append("  Cut-and-project windows (run 2247):")
    for row in cap_rows:
        lines.append(
            f"    W={row['R_perp']:7s} R_scr={row['R_scr']:7s}: pts={row['total_pts']:4d}  m_cnt={row['distinct_m']:3d}  "
            f"max_f={row['max_fibre']:2d}  H(X|M)={row['H_cond_bits']:.4f} bits ({row['heat_cond_kT']:.4f} kT)"
        )

    out_text = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_text)
    print(out_text, end="")


if __name__ == "__main__":
    main()
