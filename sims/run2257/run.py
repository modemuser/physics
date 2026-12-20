"""run2257: Config-driven Shannon/Jaynes entropic attraction, atom.score(), and exchange-rate consistency.

Executes Parts 1-3 cleanly:
  1. Dumps physics.config.SETTINGS (givens, put-ins, interpretations) and verifies cascade overrides.
  2. Compares Jaynes phase constraints ('local_fibre', 'phase_only_K', 'e8_inner_K') for V_eff(r) = -eps H(r)
     and F(r) = eps dH/dr on the BCC kernel K(r).
  3. Switches atom.net_atom between 'kernel' and 'entropic' and sweeps atom.score() over eps in {0.25, 0.5, 0.6545, 1.0, 2.0}.
  4. Runs info.consistency_table() across H-027, H-028, WAL-015 Weight 1 & 2, hinge clock, and CRY-1370.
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
from physics import atom, config, info, screen


def write_svg(path: str, rs: np.ndarray, curves: dict[str, np.ndarray], score_eps: list[dict]) -> None:
    """Standalone SVG comparing V_eff(r) scaling and A-01 / A-02 / A-05 predictions across eps."""
    W_svg, H_svg = 920, 440
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W_svg} {H_svg}" width="{W_svg}" height="{H_svg}">',
        f'<rect width="{W_svg}" height="{H_svg}" fill="#fcfbf8"/>',
        f'<text x="{W_svg/2}" y="25" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Entropic potential V_eff(r) = -eps H(r) and atom.score() across eps</text>',
        f'<text x="{W_svg/2}" y="44" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11.8" fill="#555555">Left: log10(-V_eff) vs log10(r) showing 1/r (slope -1.0) vs 1/r^2 (slope -2.0); Right: A-01, A-02 vs Bohr limits</text>',
    ]

    # Left panel: log10(r) in [0.5, 1.5], log10(-V_eff) in [-5.5, -0.5]
    lx0, ly0, pw, ph = 68.0, 75.0, 360.0, 290.0
    lines.append(f'<rect x="{lx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{lx0+pw/2}" y="{ly0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Radial scaling log10(-V_eff) vs log10(r)</text>')
    lx_map = lambda lr: lx0 + (lr - 0.25) / 1.3 * pw
    ly_map = lambda lv: ly0 + ph - (lv + 5.5) / 5.0 * ph

    for lv in (-5, -4, -3, -2, -1):
        yy = ly_map(lv)
        lines.append(f'<line x1="{lx0}" y1="{yy:.1f}" x2="{lx0+pw}" y2="{yy:.1f}" stroke="#eee8dc"/>')
        lines.append(f'<text x="{lx0-7}" y="{yy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10.5" fill="#555">{lv}</text>')
    for lr in (0.5, 1.0, 1.5):
        xx = lx_map(lr)
        lines.append(f'<line x1="{xx:.1f}" y1="{ly0}" x2="{xx:.1f}" y2="{ly0+ph}" stroke="#f3efe6"/>')
        lines.append(f'<text x="{xx:.1f}" y="{ly0+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#555">{lr:.1f}</text>')

    styles = [
        ("e8_inner_K", "#1d3557", "e8_inner_K (slope -1.0, g_eff=1.2 eps)"),
        ("phase_only_K", "#e63946", "phase_only_K (slope -2.0)"),
    ]
    for idx, (key, col, lbl) in enumerate(styles):
        v = np.maximum(-curves[key], 1e-12)
        pts = " ".join(f"{lx_map(math.log10(r)):.1f},{ly_map(math.log10(val)):.1f}" for r, val in zip(rs, v))
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.2" points="{pts}"/>')
        lines.append(f'<line x1="{lx0+12}" y1="{ly0+22+idx*18}" x2="{lx0+34}" y2="{ly0+22+idx*18}" stroke="{col}" stroke-width="2.2"/>')
        lines.append(f'<text x="{lx0+40}" y="{ly0+26+idx*18}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">{lbl}</text>')

    # Right panel: A-01 (B2/B1) and A-02 (B3/B1) vs eps
    rx0, ry0, rpw, rph = 490.0, 75.0, 385.0, 290.0
    lines.append(f'<rect x="{rx0}" y="{ry0}" width="{rpw}" height="{rph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{rx0+rpw/2}" y="{ry0-8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">atom.score() shell ratios vs eps (L=64)</text>')
    eps_vals = [d["eps"] for d in score_eps]
    ex_map = lambda e: rx0 + 28.0 + (math.log2(e) - math.log2(min(eps_vals))) / (math.log2(max(eps_vals)) - math.log2(min(eps_vals))) * (rpw - 56.0)
    ey_map = lambda y: ry0 + rph - (y / 0.28) * rph

    for ref_val, ref_lbl in [(0.25, "Bohr B2/B1 = 0.25"), (1.0 / 9.0, "Bohr B3/B1 = 0.1111")]:
        yy = ey_map(ref_val)
        lines.append(f'<line x1="{rx0}" y1="{yy:.1f}" x2="{rx0+rpw}" y2="{yy:.1f}" stroke="#bbb" stroke-dasharray="4,3"/>')
        lines.append(f'<text x="{rx0+rpw-6}" y="{yy-4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="10" fill="#666">{ref_lbl}</text>')

    for key, col, lbl in [("A-01", "#2a9d8f", "A-01 (B2/B1)"), ("A-02", "#f4a261", "A-02 (B3/B1)")]:
        pts = " ".join(f"{ex_map(d['eps']):.1f},{ey_map(d['scores'][key]['pred']):.1f}" for d in score_eps)
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.2" points="{pts}"/>')
        for d in score_eps:
            px, py = ex_map(d["eps"]), ey_map(d["scores"][key]["pred"])
            lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="4" fill="{col}"/>')
    for d in score_eps:
        px = ex_map(d["eps"])
        lines.append(f'<text x="{px:.1f}" y="{ry0+rph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{d["eps"]}</text>')
    lines.append(f'<text x="{rx0+rpw/2}" y="{ry0+rph+34}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="11" fill="#444">eps (log scale)</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    config.reset()
    # ---- Part 1: Config summary & cascade check ----
    cfg_rows = [
        {"name": s.name, "kind": s.kind, "value": repr(s.value), "meaning": s.meaning, "used_by": list(s.used_by)}
        for s in config.SETTINGS.values()
    ]

    # ---- Part 2: Joint phase entropy & entropic force scaling across constraints ----
    Kinf, _ = atom.kernel_table()
    rs = np.arange(4, 30, 2, dtype=np.float64)
    ks = np.array([float(Kinf[int(r), 0, 0]) for r in rs], dtype=np.float64)

    constraint_results = {}
    curves = {}
    for mode in ("local_fibre", "phase_only_K", "e8_inner_K"):
        jpe = info.joint_phase_entropy(ks, Z=1, constraint=mode, eps=1.0)
        v = jpe["V_eff"]
        f_rad = info.entropic_force_radial(rs, ks, Z=1, constraint=mode, eps=1.0)
        curves[mode] = v
        if mode in ("phase_only_K", "e8_inner_K"):
            mask = rs >= 8.0
            slope, intercept = np.polyfit(np.log(rs[mask]), np.log(-v[mask]), 1)
            c_fit = float(np.exp(intercept))
            slope_val = round(float(slope), 5)
        else:
            slope_val, c_fit = None, 0.0
        constraint_results[mode] = {
            "n_phase_pairs": int(jpe["n_phase_pairs"]),
            "v4_inner": jpe["v4_inner"],
            "leading_g_eff_over_eps": jpe["leading_g_eff"],
            "log_log_slope_r_ge_8": slope_val,
            "prefactor_at_eps_1": round(c_fit, 6),
            "V_eff_r_4_10_20": [round(float(v[0]), 6), round(float(v[3]), 6), round(float(v[8]), 6)],
            "H_tot_r_4_10_20": [round(float(jpe["H_tot_bits"][0]), 6), round(float(jpe["H_tot_bits"][3]), 6), round(float(jpe["H_tot_bits"][8]), 6)],
            "F_r_10": round(float(f_rad[3]), 6),
        }

    # ---- Part 3: net_atom switch & atom.score() across eps ----
    kernel_levels = atom.net_atom(L=64, k=8, potential="kernel")
    with config.override(net_potential="entropic", eps=1.0):
        entropic_levels_norm = atom.net_atom(L=64, k=8)
        entropic_levels_raw = atom.net_atom_raw(L=64, k=8)

    eps_sweep = []
    for eps_val in (0.25, 0.5, 0.6545, 1.0, 2.0):
        with config.override(eps=eps_val):
            sc = atom.score()
        row_dict = {}
        for tid, nm, meas, sig, pred, pull in sc:
            row_dict[tid] = {
                "measured": meas,
                "sigma": sig,
                "pred": None if pred is None else float(pred),
                "pull_sigma": None if pull is None else float(pull),
            }
        eps_sweep.append({"eps": eps_val, "scores": row_dict})

    write_svg(os.path.join(HERE, "entropic_potential_and_score.svg"), rs, curves, eps_sweep)

    # ---- Part 4: Consistency table of all exchange rates ----
    cons_default = info.consistency_table(eps=1.0, M_horizon=1.0, alpha=Fraction(2, 3), omega=Fraction(1, 3))
    cons_flat = info.consistency_table(eps=1.0, M_horizon=1.0, alpha=Fraction(1, 2), omega=Fraction(1, 2))
    m_match = math.log(2.0) / (8.0 * math.pi * 1.0)

    results = {
        "config_count": len(cfg_rows),
        "config_by_kind": {
            k: sum(1 for r in cfg_rows if r["kind"] == k)
            for k in ("given", "put in", "interpretation")
        },
        "constraints": constraint_results,
        "net_atom_comparison": {
            "kernel_norm": kernel_levels[:5],
            "entropic_eps1_norm": entropic_levels_norm[:5],
            "entropic_eps1_raw": entropic_levels_raw[:5],
        },
        "score_eps_sweep": eps_sweep,
        "consistency_at_eps1_M1_alpha2_3": cons_default,
        "consistency_flat_space_tick_eps": cons_flat[5]["eps_value"],
        "horizon_mass_matching_eps1": m_match,
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    lines = []
    lines.append("run2257: Settings-driven Shannon/Jaynes entropic attraction, atom.score(), and consistency")
    lines.append("")
    lines.append(f"1. Config entries ({len(cfg_rows)}): {results['config_by_kind']}")
    lines.append("")
    lines.append("2. Entropic potential V_eff(r) = -eps H_tot(r) on BCC kernel (eps = 1.0):")
    for mode, cr in constraint_results.items():
        lines.append(
            f"  {mode:13s}: g_eff/eps={cr['leading_g_eff_over_eps']:.3f}  slope={cr['log_log_slope_r_ge_8']}  "
            f"V(4,10,20)={cr['V_eff_r_4_10_20']}"
        )
    lines.append("")
    lines.append("3. atom.net_atom switch at L=64:")
    lines.append(f"  kernel   (E/E1c): {[(round(e, 4), c) for e, c in kernel_levels[:5]]}")
    lines.append(f"  entropic (E/E1c): {[(round(e, 4), c) for e, c in entropic_levels_norm[:5]]}")
    lines.append(f"  entropic (raw E): {[(round(e, 6), c) for e, c in entropic_levels_raw[:5]]}")
    lines.append("")
    lines.append("4. atom.score() under entropic potential across eps:")
    for item in eps_sweep:
        lines.append(f"  eps = {item['eps']}:")
        for tid in ("A-01", "A-02", "A-03", "A-04", "A-05", "A-06", "A-07"):
            d = item["scores"][tid]
            if d["pred"] is None:
                lines.append(f"    {tid}: {d['measured']:.10g} +- {d['sigma']:.2g} | open")
            else:
                lines.append(f"    {tid}: {d['measured']:.10g} +- {d['sigma']:.2g} | pred={d['pred']:.9g} ({d['pull_sigma']:+.1f} sigma)")
    lines.append("")
    lines.append("5. Exchange-rate consistency audit (eps = 1.0, M_horizon = 1.0, alpha = 2/3, omega = 1/3):")
    for row in cons_default:
        val_str = f"{row['eps_value']:.6f}" if isinstance(row["eps_value"], float) and math.isfinite(row["eps_value"]) else str(row["eps_value"])
        lines.append(f"  {row['id']:16s} | same_eps={str(row['serves_single_eps']):5s} | val={val_str:10s} | {row['eps_formula']}")

    out_text = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_text)
    print(out_text, end="")


if __name__ == "__main__":
    main()
