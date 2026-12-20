"""run2258: Base-layer (alpha, omega) field, local bit price eps_loc = eps * omega / alpha, and gradient attraction.

Tests whether the harmonic field (alpha, omega) with alpha + omega = 1 around a body gives
a 1/r potential from the gradient of eps_loc(r), compares signs and O(u^2) terms against
gravity's N - 1 and kernel -g K(r), checks particle universality (electron, neutrino, W), and
runs atom.net_atom(potential='base_layer').
"""
from __future__ import annotations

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
from physics import atom, config, gravity, info


def write_svg(path: str, rs: np.ndarray, cont: dict, bcc: dict) -> None:
    """Standalone SVG comparing delta_eps_loc, V_free, and gravity's |N - 1| across radius."""
    W_svg, H_svg = 900, 430
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W_svg} {H_svg}" width="{W_svg}" height="{H_svg}">',
        f'<rect width="{W_svg}" height="{H_svg}" fill="#fcfbf8"/>',
        f'<text x="{W_svg/2}" y="25" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Base-layer (alpha, omega) field and local bit price eps_loc = eps * omega / alpha</text>',
        f'<text x="{W_svg/2}" y="44" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.8" fill="#555555">Left: log-log 1/r scaling of delta_eps_loc and -V_free; Right: Short-range ratio (2u/(1-u)) vs gravity (2u/(1+u))</text>',
    ]

    # Left panel: log10(r) in [0.5, 1.5], log10(val) in [-3.5, 0.0]
    lx0, ly0, pw, ph = 68.0, 75.0, 355.0, 285.0
    lines.append(f'<rect x="{lx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{lx0+pw/2}" y="{ly0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">1/r falloff of delta_eps_loc &amp; -V_free (u = M/(2r))</text>')
    lx = lambda r: lx0 + (math.log10(r) - 0.5) / 1.0 * pw
    ly = lambda v: ly0 + ph - (math.log10(max(v, 1e-12)) + 3.0) / 3.0 * ph
    for lv in (-3, -2, -1, 0):
        yy = ly0 + ph - (lv + 3.0) / 3.0 * ph
        lines.append(f'<line x1="{lx0}" y1="{yy:.1f}" x2="{lx0+pw}" y2="{yy:.1f}" stroke="#eee8dc"/>')
        lines.append(f'<text x="{lx0-7}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10.5" fill="#555">{lv}</text>')
    for lr in (0.6, 1.0, 1.4):
        xx = lx0 + (lr - 0.5) / 1.0 * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{ly0}" x2="{xx:.1f}" y2="{ly0+ph}" stroke="#f3efe6"/>')
        lines.append(f'<text x="{xx:.1f}" y="{ly0+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#555">{lr:.1f}</text>')

    series = [
        (-cont["V_free"], "#1d3557", "-V_free = H_e (eps_loc - eps) [continuum]"),
        (-bcc["V_free"], "#2a9d8f", "-V_free [BCC u = q K(r)]"),
        (cont["delta_eps_loc"], "#e63946", "delta_eps_loc = eps_loc - eps"),
    ]
    for idx, (vals, col, lbl) in enumerate(series):
        pts = " ".join(f"{lx(float(r)):.1f},{ly(float(v)):.1f}" for r, v in zip(rs, vals))
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.1" points="{pts}"/>')
        lines.append(f'<line x1="{lx0+12}" y1="{ly0+22+idx*18}" x2="{lx0+34}" y2="{ly0+22+idx*18}" stroke="{col}" stroke-width="2.1"/>')
        lines.append(f'<text x="{lx0+40}" y="{ly0+26+idx*18}" font-family="system-ui, sans-serif" font-size="10.2" fill="#222">{lbl}</text>')

    # Right panel: ratio (eps_loc/eps - 1) / (1 - N) = (1+u)/(1-u) vs r (showing O(u^2) enhancement)
    rx0, ry0, rpw, rph = 490.0, 75.0, 365.0, 285.0
    lines.append(f'<rect x="{rx0}" y="{ry0}" width="{rpw}" height="{rph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{rx0+rpw/2}" y="{ry0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Core excess ratio (2u/(1-u)) / (2u/(1+u))</text>')
    rx = lambda r: rx0 + (float(r) - float(rs[0])) / (float(rs[-1]) - float(rs[0])) * rpw
    ry = lambda y: ry0 + rph - ((y - 0.99) / 0.14) * rph
    y1 = ry(1.0)
    lines.append(f'<line x1="{rx0}" y1="{y1:.1f}" x2="{rx0+rpw}" y2="{y1:.1f}" stroke="#bbb" stroke-dasharray="4,3"/>')
    ratio_c = cont["delta_eps_loc"] / (-cont["V_gravity_unit"])
    ratio_b = bcc["delta_eps_loc"] / (-bcc["V_gravity_unit"])
    pts_c = " ".join(f"{rx(r):.1f},{ry(float(y)):.1f}" for r, y in zip(rs, ratio_c))
    pts_b = " ".join(f"{rx(r):.1f},{ry(float(y)):.1f}" for r, y in zip(rs, ratio_b))
    lines.append(f'<polyline fill="none" stroke="#1d3557" stroke-width="2.2" points="{pts_c}"/>')
    lines.append(f'<polyline fill="none" stroke="#2a9d8f" stroke-width="2.2" points="{pts_b}"/>')
    lines.append(f'<text x="{rx0+rpw/2}" y="{ry0+rph+18}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11" fill="#444">radius r (links)</text>')
    lines.append(f'<text x="{rx0+16}" y="{ry0+24}" font-family="system-ui, sans-serif" font-size="10.5" fill="#1d3557">continuum u = M/(2r) (M=0.2)</text>')
    lines.append(f'<text x="{rx0+16}" y="{ry0+42}" font-family="system-ui, sans-serif" font-size="10.5" fill="#2a9d8f">BCC u = q K(r) (q=0.2)</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    config.reset()
    Kinf, _ = atom.kernel_table()
    rs = np.arange(4, 30, 2, dtype=np.float64)
    ks = np.array([float(Kinf[int(r), 0, 0]) for r in rs], dtype=np.float64)

    M = 0.2
    q = 0.2
    eps = 1.0

    cont = info.base_layer_potential(r=rs, particle="electron", eps=eps, profile="harmonic_continuum", source_strength=M)
    bcc = info.base_layer_potential(K_val=ks, particle="electron", eps=eps, profile="harmonic_bcc", source_strength=q)

    # Check exact agreement with gravity.py clock
    max_grav_err = max(
        abs(float(cont["N"][i]) - float(gravity.clock(Fraction(1, 5), Fraction(int(rs[i])))))
        for i in range(len(rs))
    )
    assert max_grav_err < 1e-13

    mask = rs >= 8.0
    slope_cont_eps, int_cont_eps = np.polyfit(np.log(rs[mask]), np.log(cont["delta_eps_loc"][mask]), 1)
    slope_cont_v, int_cont_v = np.polyfit(np.log(rs[mask]), np.log(-cont["V_free"][mask]), 1)
    slope_bcc_eps, int_bcc_eps = np.polyfit(np.log(rs[mask]), np.log(bcc["delta_eps_loc"][mask]), 1)
    slope_bcc_v, int_bcc_v = np.polyfit(np.log(rs[mask]), np.log(-bcc["V_free"][mask]), 1)

    # Universality check across electron, proton, neutrino, W
    univ = {}
    for pt in ("electron", "proton", "neutrino", "W"):
        p_res = info.base_layer_potential(K_val=ks, particle=pt, eps=eps, profile="harmonic_bcc", source_strength=q)
        univ[pt] = {
            "H_bits": round(float(p_res["H_bits"]), 6),
            "V_free_r_4": round(float(p_res["V_free"][0]), 6),
            "V_write_r_4": round(float(p_res["V_write"][0]), 6),
        }

    # Compare atom.net_atom between kernel and base_layer at L=64
    levels_kernel = atom.net_atom(L=64, k=8, potential="kernel")
    with config.override(net_potential="base_layer", eps=1.0):
        levels_base = atom.net_atom(L=64, k=8)
        levels_base_raw = atom.net_atom_raw(L=64, k=8)

    write_svg(os.path.join(HERE, "base_layer_gradient.svg"), rs, cont, bcc)

    results = {
        "max_clock_diff_vs_gravity_py": max_grav_err,
        "continuum_M_0_2": {
            "delta_eps_slope": round(float(slope_cont_eps), 5),
            "delta_eps_prefactor": round(math.exp(float(int_cont_eps)), 5),
            "exact_asymp_delta_eps_pref": round(eps * M, 5),
            "V_free_slope": round(float(slope_cont_v), 5),
            "V_free_prefactor": round(math.exp(float(int_cont_v)), 5),
            "exact_asymp_V_free_pref": round(float(cont["H_bits"]) * eps * M, 5),
            "r4_V_free": round(float(cont["V_free"][0]), 6),
            "r4_V_write": round(float(cont["V_write"][0]), 6),
            "r4_gravity_H_times_Nminus1": round(float(cont["H_bits"] * cont["V_gravity_unit"][0]), 6),
        },
        "bcc_q_0_2": {
            "u_at_origin": round(q * float(Kinf[0, 0, 0]), 6),
            "delta_eps_slope": round(float(slope_bcc_eps), 5),
            "V_free_slope": round(float(slope_bcc_v), 5),
            "V_free_prefactor": round(math.exp(float(int_bcc_v)), 5),
            "exact_asymp_V_free_pref": round(2.0 * float(bcc["H_bits"]) * eps * q / math.pi, 5),
            "g_eff_leading": round(2.0 * float(bcc["H_bits"]) * eps * q, 6),
            "r4_V_free": round(float(bcc["V_free"][0]), 6),
            "r4_gravity_H_times_Nminus1": round(float(bcc["H_bits"] * bcc["V_gravity_unit"][0]), 6),
        },
        "universality": univ,
        "nu_to_e_ratio": round(math.log2(20.0) / math.log2(5.0), 6),
        "net_atom_comparison_L64": {
            "kernel": levels_kernel[:5],
            "base_layer_norm": levels_base[:5],
            "base_layer_raw": levels_base_raw[:5],
        },
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    lines = []
    lines.append("run2258: Base-layer (alpha, omega) field and eps_loc = eps * omega / alpha gradient")
    lines.append("")
    lines.append(f"1. Exact match to gravity.clock(M, rho): max |N_info - N_grav| = {max_grav_err:.2e}")
    lines.append("")
    lines.append("2. Radial scaling (r >= 8, eps = 1.0):")
    lines.append(
        f"  Continuum u=M/(2r) (M={M}): delta_eps_loc slope={results['continuum_M_0_2']['delta_eps_slope']}  "
        f"pref={results['continuum_M_0_2']['delta_eps_prefactor']} (asymp {results['continuum_M_0_2']['exact_asymp_delta_eps_pref']})"
    )
    lines.append(
        f"    V_free = -H_e (eps_loc - eps): slope={results['continuum_M_0_2']['V_free_slope']}  "
        f"pref={results['continuum_M_0_2']['V_free_prefactor']} (asymp {results['continuum_M_0_2']['exact_asymp_V_free_pref']})"
    )
    lines.append(
        f"  BCC u=q*K(r) (q={q}, u(0)={results['bcc_q_0_2']['u_at_origin']}): delta_eps_loc slope={results['bcc_q_0_2']['delta_eps_slope']}  "
        f"V_free slope={results['bcc_q_0_2']['V_free_slope']}  g_eff={results['bcc_q_0_2']['g_eff_leading']}"
    )
    lines.append(
        f"    r=4 comparison: V_free={results['bcc_q_0_2']['r4_V_free']} vs H_e*(N-1)={results['bcc_q_0_2']['r4_gravity_H_times_Nminus1']}"
    )
    lines.append("")
    lines.append(f"3. Universality across particles (BCC q=0.2, nu/e = {results['nu_to_e_ratio']}):")
    for pt, d in univ.items():
        lines.append(f"  {pt:10s}: H={d['H_bits']:.6f} bits  V_free(4)={d['V_free_r_4']:.6f}  V_write(4)={d['V_write_r_4']:.6f}")
    lines.append("")
    lines.append("4. atom.net_atom at L=64:")
    lines.append(f"  kernel     (E/E1c): {[(round(e, 4), c) for e, c in levels_kernel[:5]]}")
    lines.append(f"  base_layer (E/E1c): {[(round(e, 4), c) for e, c in levels_base[:5]]}")
    lines.append(f"  base_layer (raw E): {[(round(e, 6), c) for e, c in levels_base_raw[:5]]}")

    out_text = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_text)
    print(out_text, end="")


if __name__ == "__main__":
    main()
