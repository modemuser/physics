"""Run 2262: The Boltzmann Run - atom as constructions seen as an average [CRY-NEW-24, CRY-NEW-25].

Usage:
    PYTHONPATH=src/python .venv/bin/python sims/run2262/run.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import time
from typing import Any

from physics import boltzmann, config

HERE = Path(__file__).resolve().parent


def _write_svg(
    out_path: Path,
    walk_res: dict[str, Any],
    j_res: dict[str, Any],
    modem_res: dict[str, Any],
    p2_res: dict[str, Any],
) -> None:
    """Render a 4-panel SVG summary of the Boltzmann/Jaynes 1s and 2p run."""
    w, h = 1120, 760
    parts: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        '<rect width="100%" height="100%" fill="#0f1419"/>',
        '<style>',
        'text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", monospace; fill: #e6edf3; }',
        '.title { font-size: 18px; font-weight: 700; }',
        '.sub { font-size: 13px; font-weight: 600; fill: #9ecbff; }',
        '.lbl { font-size: 11px; fill: #c9d1d9; }',
        '.muted { font-size: 10px; fill: #8b949e; }',
        '.axis { stroke: #444c56; stroke-width: 1; }',
        '.grid { stroke: #22272e; stroke-width: 1; stroke-dasharray: 2,3; }',
        '</style>',
        f'<text x="24" y="30" class="title">Run 2262: Atom as Discrete Constructions Seen as an Average (L={j_res["L"]}, a_B={j_res["a_B"]})</text>',
    ]

    # Panel 1: Radial shell per-site probability (top-left: x=30..530, y=55..365)
    p1x, p1y, p1w, p1h = 65, 80, 460, 250
    parts.append('<rect x="24" y="50" width="520" height="320" rx="8" fill="#161b22" stroke="#30363d"/>')
    parts.append('<text x="40" y="72" class="sub">1. Radial profile per site (first 12 shells, log10 p)</text>')
    shells = j_res["2a_fixed_r"]["shell_profile_first_12"]
    r_max = max(float(s["r"]) for s in shells)
    log_min, log_max = -4.2, -0.5

    def _px1(rv: float) -> float:
        return p1x + (rv / max(r_max, 1e-6)) * p1w

    def _py1(pv: float) -> float:
        lv = max(log_min, min(log_max, math.log10(max(pv, 1e-12))))
        return p1y + p1h - ((lv - log_min) / (log_max - log_min)) * p1h

    for yv in (-4, -3, -2, -1):
        yy = _py1(10.0 ** yv)
        parts.append(f'<line x1="{p1x}" y1="{yy:.1f}" x2="{p1x+p1w}" y2="{yy:.1f}" class="grid"/>')
        parts.append(f'<text x="{p1x-8}" y="{yy+4:.1f}" text-anchor="end" class="muted">1e{yv}</text>')
    for rv in (0, 2, 4, 6):
        xx = _px1(float(rv))
        parts.append(f'<line x1="{xx:.1f}" y1="{p1y}" x2="{xx:.1f}" y2="{p1y+p1h}" class="grid"/>')
        parts.append(f'<text x="{xx:.1f}" y="{p1y+p1h+16}" text-anchor="middle" class="muted">{rv}</text>')
    parts.append(f'<line x1="{p1x}" y1="{p1y}" x2="{p1x}" y2="{p1y+p1h}" class="axis"/>')
    parts.append(f'<line x1="{p1x}" y1="{p1y+p1h}" x2="{p1x+p1w}" y2="{p1y+p1h}" class="axis"/>')

    pts_1s = " ".join(f'{_px1(float(s["r"])):.1f},{_py1(float(s["p_1s_per_site"])):.1f}' for s in shells)
    pts_jay = " ".join(f'{_px1(float(s["r"])):.1f},{_py1(float(s["p_jaynes_per_site"])):.1f}' for s in shells)
    parts.append(f'<polyline fill="none" stroke="#58a6ff" stroke-width="2.5" points="{pts_1s}"/>')
    parts.append(f'<polyline fill="none" stroke="#f78166" stroke-width="2.2" stroke-dasharray="6,3" points="{pts_jay}"/>')
    for s in shells:
        parts.append(f'<circle cx="{_px1(float(s["r"])):.1f}" cy="{_py1(float(s["p_1s_per_site"])):.1f}" r="3.2" fill="#58a6ff"/>')
        parts.append(f'<circle cx="{_px1(float(s["r"])):.1f}" cy="{_py1(float(s["p_jaynes_per_site"])):.1f}" r="3.0" fill="#f78166"/>')
    parts.append('<rect x="330" y="92" width="180" height="44" rx="4" fill="#0f1419" stroke="#30363d"/>')
    parts.append('<line x1="340" y1="108" x2="365" y2="108" stroke="#58a6ff" stroke-width="2.5"/>')
    parts.append('<text x="372" y="112" class="lbl">net Coulomb 1s</text>')
    parts.append('<line x1="340" y1="126" x2="365" y2="126" stroke="#f78166" stroke-width="2.2" stroke-dasharray="6,3"/>')
    parts.append('<text x="372" y="130" class="lbl">Jaynes exp(-lam r)</text>')

    # Panel 2: Overlap with 1s across models/measures (top-right)
    parts.append('<rect x="564" y="50" width="532" height="320" rx="8" fill="#161b22" stroke="#30363d"/>')
    parts.append('<text x="580" y="72" class="sub">2. Amplitude overlap F = sum sqrt(p * p_1s)</text>')
    bars: list[tuple[str, float, str]] = [
        ("walk_30_fwd (plain)", float(walk_res["summaries"]["fwd_step_n"]["overlap_1s"]), "#8b949e"),
        ("walk_30_sym (plain)", float(walk_res["summaries"]["sym_step_n"]["overlap_1s"]), "#8b949e"),
        ("walk_day_fwd (plain)", float(walk_res["summaries"]["fwd_day_avg"]["overlap_1s"]), "#a371f7"),
        ("walk_day_sym (plain)", float(walk_res["summaries"]["sym_day_avg"]["overlap_1s"]), "#a371f7"),
        ("Jaynes uniform <r>", float(j_res["2d_measures"]["uniform"]["resolved_lam"]["overlap_1s"]), "#58a6ff"),
        ("Jaynes + walk_day_fwd", float(j_res["2d_measures"]["walk_day_fwd"]["resolved_lam"]["overlap_1s"]), "#3fb950"),
        ("Jaynes + walk_day_sym", float(j_res["2d_measures"]["walk_day_sym"]["resolved_lam"]["overlap_1s"]), "#3fb950"),
        ("Quantum T_walk + lam r", float(j_res["2c_walk_energy_plus_r"]["quantum_linear_hamiltonian"]["overlap_1s"]), "#f0883e"),
    ]
    bx0, by0, bw_max = 755, 95, 290
    for idx, (label, val, col) in enumerate(bars):
        yy = by0 + idx * 32
        parts.append(f'<text x="{bx0-8}" y="{yy+14}" text-anchor="end" class="lbl">{label}</text>')
        parts.append(f'<rect x="{bx0}" y="{yy+2}" width="{bw_max * val:.1f}" height="16" rx="3" fill="{col}"/>')
        parts.append(f'<text x="{bx0 + bw_max * val + 6:.1f}" y="{yy+14}" class="lbl">{val:.4f}</text>')

    # Panel 3: Four lens cosets across a_B (bottom-left)
    parts.append('<rect x="24" y="390" width="520" height="346" rx="8" fill="#161b22" stroke="#30363d"/>')
    parts.append('<text x="40" y="412" class="sub">3. Lens coset (0,0) vs others across a_B (explains 0.342 / 0.219)</text>')
    p3x, p3y, p3w, p3h = 65, 435, 455, 250
    scaling = modem_res["coset_scaling_with_a_B"]
    parts.append(f'<line x1="{p3x}" y1="{p3y}" x2="{p3x}" y2="{p3y+p3h}" class="axis"/>')
    parts.append(f'<line x1="{p3x}" y1="{p3y+p3h}" x2="{p3x+p3w}" y2="{p3y+p3h}" class="axis"/>')

    def _px3(ab: float) -> float:
        return p3x + ((ab - 1.5) / 7.0) * p3w

    def _py3(wt: float) -> float:
        return p3y + p3h - ((wt - 0.10) / 0.45) * p3h

    for wref in (0.20, 0.25, 0.35, 0.45):
        yy = _py3(wref)
        parts.append(f'<line x1="{p3x}" y1="{yy:.1f}" x2="{p3x+p3w}" y2="{yy:.1f}" class="grid"/>')
        parts.append(f'<text x="{p3x-8}" y="{yy+4:.1f}" text-anchor="end" class="muted">{wref:.2f}</text>')
    c_00 = " ".join(f'{_px3(float(r["a_B"])):.1f},{_py3(float(r["cosets_1s_full"]["(0, 0)"])):.1f}' for r in scaling)
    c_01 = " ".join(f'{_px3(float(r["a_B"])):.1f},{_py3(float(r["cosets_1s_full"]["(0, 1)"])):.1f}' for r in scaling)
    c_no0 = " ".join(f'{_px3(float(r["a_B"])):.1f},{_py3(float(r["cosets_1s_no_origin"]["(0, 0)"])):.1f}' for r in scaling)
    parts.append(f'<polyline fill="none" stroke="#f78166" stroke-width="2.5" points="{c_00}"/>')
    parts.append(f'<polyline fill="none" stroke="#3fb950" stroke-width="2.2" stroke-dasharray="5,3" points="{c_no0}"/>')
    parts.append(f'<polyline fill="none" stroke="#58a6ff" stroke-width="2.2" points="{c_01}"/>')
    for r in scaling:
        xx = _px3(float(r["a_B"]))
        parts.append(f'<text x="{xx:.1f}" y="{p3y+p3h+18}" text-anchor="middle" class="muted">a_B={r["a_B"]:.0f}</text>')
        parts.append(f'<circle cx="{xx:.1f}" cy="{_py3(float(r["cosets_1s_full"]["(0, 0)"])):.1f}" r="3.5" fill="#f78166"/>')
        parts.append(f'<circle cx="{xx:.1f}" cy="{_py3(float(r["cosets_1s_no_origin"]["(0, 0)"])):.1f}" r="3.2" fill="#3fb950"/>')
        parts.append(f'<circle cx="{xx:.1f}" cy="{_py3(float(r["cosets_1s_full"]["(0, 1)"])):.1f}" r="3.2" fill="#58a6ff"/>')
    parts.append('<rect x="295" y="445" width="220" height="62" rx="4" fill="#0f1419" stroke="#30363d"/>')
    parts.append('<line x1="305" y1="461" x2="330" y2="461" stroke="#f78166" stroke-width="2.5"/><text x="336" y="465" class="lbl">1s coset (0,0) full</text>')
    parts.append('<line x1="305" y1="479" x2="330" y2="479" stroke="#3fb950" stroke-width="2.2" stroke-dasharray="5,3"/><text x="336" y="483" class="lbl">1s (0,0) without r=0</text>')
    parts.append('<line x1="305" y1="497" x2="330" y2="497" stroke="#58a6ff" stroke-width="2.2"/><text x="336" y="501" class="lbl">1s coset (0,1)/(1,0)/(1,1)</text>')

    # Panel 4: 2p candidate comparison table (bottom-right)
    parts.append('<rect x="564" y="390" width="532" height="346" rx="8" fill="#161b22" stroke="#30363d"/>')
    parts.append('<text x="580" y="412" class="sub">4. Second constraint candidates for 2p shapes and 1:3</text>')
    cands = p2_res["candidates"]
    rows = [
        ("dipole <x_a>", "6", "NO", "NO", "NO", "fails (single side)"),
        ("quadrupole + <ln r>", "3", "density", "NO", "NO", f"partial (F={cands['quadrupole']['three_constraint_r_lnr_cos2']['overlap_2px_density']:.3f})"),
        ("screen V5 phase", "5", "NO", "NO", "NO", "fails (Z_5 at m=(1,1,1,0))"),
        ("tick odd half D", "2", "NO", "NO", "NO", "fails (0 on lepton axis)"),
        ("quantum L^2 / parity", "3", "YES", "YES", "NO", f"2p OK (F={cands['angular_momentum']['min_subspace_overlap']:.3f})"),
    ]
    parts.append('<text x="580" y="446" class="muted">Candidate</text>')
    parts.append('<text x="735" y="446" class="muted">Deg</text>')
    parts.append('<text x="780" y="446" class="muted">2p</text>')
    parts.append('<text x="835" y="446" class="muted">Sign</text>')
    parts.append('<text x="885" y="446" class="muted">1:3</text>')
    parts.append('<text x="925" y="446" class="muted">Outcome</text>')
    parts.append('<line x1="580" y1="454" x2="1080" y2="454" class="axis"/>')
    for idx, (cname, deg, p2s, sgn, d13, note) in enumerate(rows):
        yy = 482 + idx * 46
        parts.append(f'<text x="580" y="{yy}" class="lbl">{cname}</text>')
        parts.append(f'<text x="735" y="{yy}" class="lbl">{deg}</text>')
        parts.append(f'<text x="780" y="{yy}" class="lbl">{p2s}</text>')
        parts.append(f'<text x="835" y="{yy}" class="lbl">{sgn}</text>')
        parts.append(f'<text x="885" y="{yy}" class="lbl">{d13}</text>')
        parts.append(f'<text x="925" y="{yy}" class="lbl">{note}</text>')
        parts.append(f'<line x1="580" y1="{yy+14}" x2="1080" y2="{yy+14}" class="grid"/>')

    parts.append('</svg>')
    out_path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def main() -> None:
    t_all = time.perf_counter()
    print("=== RUN 2262: THE BOLTZMANN RUN (ATOM AS CONSTRUCTIONS SEEN AS AN AVERAGE) ===", flush=True)

    # Part 1: Machine-side link-walk constructions
    t0 = time.perf_counter()
    walk_res = boltzmann.link_walk_counts(L=40, n_steps=30, a_B=4.0)
    dt1 = time.perf_counter() - t0
    print(f"L={walk_res['L']}, a_B={walk_res['a_B']}, day_period={walk_res['n_steps']}\n", flush=True)
    print(f"--- 1. MACHINE-SIDE LINK-WALK CONSTRUCTIONS (NO FORCE PUT IN) [wall time: {dt1:.2f}s] ---", flush=True)
    print(
        f"exact fwd n=4 return-to-origin: {walk_res['exact_fwd_return_n4']:.6f} "
        f"(expected 24/256 = {walk_res['exact_fwd_return_n4_expected']:.6f})",
        flush=True,
    )
    print(f"exact sym n=6 binomial formula match: {walk_res['sym_binomial_n6_exact_match']}", flush=True)
    ref_1s = walk_res["p_1s_reference"]
    print(
        f"net Coulomb 1s reference: <r>={ref_1s['mean_r']:.6f}, <r^2>={ref_1s['mean_r2']:.6f}, "
        f"p(0)={ref_1s['p_origin']:.6f}, H={ref_1s['entropy_bits']:.4f} bits",
        flush=True,
    )
    for k in ("fwd_step_n", "fwd_day_avg", "fwd_day_raw_counts", "sym_step_n", "sym_day_avg", "sym_day_raw_counts"):
        s = walk_res["summaries"][k]
        g_str = f", F_gauss={s['overlap_gaussian']:.6f}" if "overlap_gaussian" in s else ""
        print(
            f"  {s['name']:18s}: <r>={s['mean_r']:7.4f}, rms={s['rms_r']:7.4f}, "
            f"p(0)={s['p_origin']:.6f}, F_1s={s['overlap_1s']:.6f}, TV={s['tv_1s']:.6f}, "
            f"H={s['entropy_bits']:.4f}{g_str}",
            flush=True,
        )
    print(flush=True)

    # Part 2: Observer Jaynes weightings
    t0 = time.perf_counter()
    j_res = boltzmann.jaynes_1s_comparison(L=40, a_B=4.0)
    with config.override(jaynes_1s_target="bohr_ruler"):
        j_bohr = boltzmann.jaynes_1s_comparison(L=40, a_B=4.0)
    dt2 = time.perf_counter() - t0
    print(f"--- 2. OBSERVER JAYNES WEIGHTINGS (physics.info) [wall time: {dt2:.2f}s] ---", flush=True)
    j2a = j_res["2a_fixed_r"]["matched_1s"]
    print(
        f"(2a) Fixed <r>=r_1s ({j_res['r_mean_1s']:.6f}): lambda={j2a['lambda']:.6f} "
        f"(vs 2/a_B={j2a['two_over_aB']:.6f}), p_jay(0)={j2a['p_origin']:.6f} vs p_1s(0)={j2a['p_1s_origin']:.6f}, "
        f"F_1s={j2a['overlap_1s']:.6f}, TV={j2a['tv_1s']:.6f}, H_jay={j2a['entropy_bits']:.4f} > H_1s={j2a['entropy_1s_bits']:.4f}",
        flush=True,
    )
    jb = j_bohr["2a_fixed_r"]["bohr_ruler"]
    print(
        f"(2a) Fixed <r>=3/2 a_B ({j_bohr['r_mean_bohr_3_2_aB']:.6f}): lambda={jb['lambda']:.6f}, "
        f"p_jay(0)={jb['p_origin']:.6f}, F_1s={jb['overlap_1s']:.6f}, TV={jb['tv_1s']:.6f}",
        flush=True,
    )
    print("  First 10 radial shells (1s vs Jaynes matched_<r>):", flush=True)
    for sh in j_res["2a_fixed_r"]["shell_profile_first_12"][:10]:
        print(
            f"    r^2={sh['r2']:2d} (r={sh['r']:5.3f}, n={sh['site_count']:2d}): "
            f"p1s/site={sh['p_1s_per_site']:.6f}, pjay/site={sh['p_jaynes_per_site']:.6f}, "
            f"ratio={sh['ratio_1s_over_jaynes']:.4f}",
            flush=True,
        )

    print("(2b) Fixed <1/r> or <K> alone normalizability (infinite 3D normalizable = False):", flush=True)
    for row in j_res["2b_fixed_invr"]["finite_box_scan"]:
        print(
            f"    L={row['L']:2d} (N={row['n_sites']:5d}): beta=1 Z_K={row['fixed_beta1_Z_K']:9.2f}, "
            f"Z/N={row['fixed_beta1_Z_over_N']:.5f}, P(r>a_B)={row['fixed_beta1_prob_outside_aB']:.5f}; "
            f"target_<K>: beta={row['target_K_beta']:8.3f}, p(0)={row['target_K_p_origin']:.5f}, F_1s={row['target_K_overlap_1s']:.5f}",
            flush=True,
        )

    j2c = j_res["2c_walk_energy_plus_r"]
    ql = j2c["quantum_linear_hamiltonian"]
    print(
        f"(2c) Walk energy + <r>: semiclassical spatial diff={j2c['semiclassical_spatial_diff_from_2a']:.1f}; "
        f"quantum H=T_walk+lam*r: lam={ql['lambda_lin']:.6f}, p(0)={ql['p_origin']:.6f}, "
        f"F_1s={ql['overlap_1s']:.6f}, TV_1s={ql['tv_1s']:.6f}, F_2a={ql['overlap_2a']:.6f}",
        flush=True,
    )
    for tname, trow in j2c["thermal_density_matrix"].items():
        print(f"    thermal {tname}: p(0)={trow['p_origin']:.6f}, <r>={trow['mean_r']:.4f}, F_1s={trow['overlap_1s']:.6f}", flush=True)

    print("(2d) Construction count C(x) prior vs uniform measure:", flush=True)
    for m_name, m_dat in j_res["2d_measures"].items():
        rl = m_dat["resolved_lam"]
        fl = m_dat["fixed_lam"]
        print(
            f"    {m_name:14s} | resolved lam={rl['lambda']:.5f}: p(0)={rl['p_origin']:.5f}, F_1s={rl['overlap_1s']:.6f}, TV={rl['tv_1s']:.6f} "
            f"| fixed lam: <r>={fl['mean_r']:.4f}, p(0)={fl['p_origin']:.5f}, F_1s={fl['overlap_1s']:.6f}",
            flush=True,
        )
    print(flush=True)

    # Part 3: Through the modem & four lens cosets
    t0 = time.perf_counter()
    modem_res = boltzmann.modem_ensemble_audit(L=40, a_B_list=(2.0, 4.0, 6.0, 8.0))
    dt3 = time.perf_counter() - t0
    print(f"--- 3. THROUGH THE MODEM & FOUR LENS COSETS [wall time: {dt3:.2f}s] ---", flush=True)
    print(
        f"All 8 single null links realized by 9-cell triangles (10 roots each): {modem_res['all_8_null_links_realized']}",
        flush=True,
    )
    print(
        f"Discrete 4-holon core + link-chain holds member-by-member across all 5 layers: "
        f"{modem_res['member_audit']['all_layers_hold_member_by_member']}",
        flush=True,
    )
    for smp in modem_res["member_audit"]["samples"]:
        print(
            f"    site={str(smp['bcc_site']):12s}, m={str(smp['target_m']):14s}, coset={smp['coset']}, "
            f"steps={smp['n_link_steps']:2d}, roots={smp['total_discrete_roots']:2d}, holds={smp['layers_hold']}",
            flush=True,
        )
    print("  1s lens-coset scaling with a_B (full vs excluding origin (0,0,0)):", flush=True)
    for row in modem_res["coset_scaling_with_a_B"]:
        w1 = row["cosets_1s_full"]
        wn = row["cosets_1s_no_origin"]
        print(
            f"    a_B={row['a_B']:.1f}, p1s(0)={row['p_1s_origin']:.5f} | "
            f"full (0,0)={w1['(0, 0)']:.5f} others=({w1['(0, 1)']:.5f}, {w1['(1, 0)']:.5f}, {w1['(1, 1)']:.5f}) | "
            f"no-origin (0,0)={wn['(0, 0)']:.5f}, excess={row['excess_1s_no0_00_over_avg_other']:+.5f}",
            flush=True,
        )
    print("  a_B=4.0 first shells by coset (showing origin + small-shell coset counts):", flush=True)
    for sh in modem_res["shell_coset_breakdown_aB4"][:7]:
        w_fmt = {k: round(v, 5) for k, v in sh["coset_1s_weights"].items()}
        print(
            f"    r^2={sh['r2']:2d} (n={sh['total_sites']:2d}): counts={sh['coset_counts']}, "
            f"weights={w_fmt}",
            flush=True,
        )
    print(flush=True)

    # Part 4: Second constraints for 2p and 1:3 degeneracy
    t0 = time.perf_counter()
    p2_res = boltzmann.jaynes_2p_candidates(L=40, a_B=4.0)
    dt4 = time.perf_counter() - t0
    print(f"--- 4. SECOND CONSTRAINTS FOR 2p AND 1:3 DEGENERACY [wall time: {dt4:.2f}s] ---", flush=True)
    for cname in ("dipole", "quadrupole", "screen_phase", "tick_sense", "angular_momentum"):
        cd = p2_res["candidates"][cname]
        print(f"  [{cname}] deg={cd['degeneracy']}, 2p_shape={cd['gives_2p_shape']}, 1:3={cd['gives_1_3_degeneracy']} | {cd['verdict']}", flush=True)
    ang = p2_res["candidates"]["angular_momentum"]
    print(f"    angular_momentum svd overlaps with net 2p: {[round(x, 6) for x in ang['subspace_overlap_svds_with_coulomb_2p']]}", flush=True)
    print(f"    H_lin eigenvalues 0..5: {[round(x, 6) for x in ang['lin_energies_0_to_5']]} (parities={ang['lin_parities_0_to_5']})", flush=True)
    print(f"    net Coulomb 1s, 2s, 2p energies: {[round(x, 6) for x in ang['coulomb_net_energies_1s_2s_2p']]}", flush=True)
    print(flush=True)

    # Part 5: Claims table
    table = boltzmann.claims_table(walk_res, j_res, modem_res, p2_res)
    print("--- 5. CLAIMS TABLE (COMPUTED VS READING, PUT-INS) ---", flush=True)
    for row in table:
        print(f"  [{row['status']:8s}] {row['claim']} (put-ins: {', '.join(row['put_ins'])})", flush=True)
    print(f"\nTotal wall time: {time.perf_counter() - t_all:.2f}s", flush=True)

    # Save JSON without giant numpy arrays
    walk_clean = {k: v for k, v in walk_res.items() if k != "arrays"}
    payload = {
        "link_walk_counts": walk_clean,
        "jaynes_1s_matched": j_res,
        "jaynes_1s_bohr_ruler": j_bohr,
        "modem_ensemble_audit": modem_res,
        "jaynes_2p_candidates": p2_res,
        "claims_table": table,
    }
    (HERE / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    _write_svg(HERE / "boltzmann_atom.svg", walk_res, j_res, modem_res, p2_res)


if __name__ == "__main__":
    main()
