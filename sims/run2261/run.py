"""Run 2261: Minimal viable hydrogen (top down) and scale-ratio audit [CRY-NEW-22, CRY-NEW-23].

Builds hydrogen on the observer side, carries it down through all five pipeline layers reporting
every break and what it asks for, runs a 1-day (30-tick) round-trip, and tests unrounded
Lambda/Sigma scale ratios against alpha^-1 and m_p/m_e plus proton V3 triangle scaling.
Writes out.txt, results.json, and mva_carrydown_scale.svg.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Any

from physics import config, hydrogen


HERE = Path(__file__).resolve().parent


def _json_clean(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}" if obj.denominator != 1 else str(obj.numerator)
    if isinstance(obj, tuple):
        return [_json_clean(x) for x in obj]
    if isinstance(obj, list):
        return [_json_clean(x) for x in obj]
    if isinstance(obj, dict):
        return {str(k): _json_clean(v) for k, v in obj.items()}
    return obj


def _make_svg(
    mva: hydrogen.MinimalAtom,
    audit: dict[str, Any],
    scale: dict[str, Any],
) -> str:
    """Render 3-panel SVG: (1) Proton V3 triangle, (2) 5-layer carry-down audit, (3) Scale ratio misses."""
    lines: list[str] = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1110" height="370" viewBox="0 0 1110 370">',
        '<style>',
        '  text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; fill: #1b222c; }',
        '  .title { font-size: 14px; font-weight: 700; }',
        '  .sub { font-size: 11px; fill: #4a5568; }',
        '  .mono { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11px; }',
        '</style>',
        '<rect x="0" y="0" width="1110" height="370" fill="#fbfcfe"/>',
    ]

    # Panel 1: Proton V3 equilateral triangle & gluon exchanges
    lines.append('<rect x="16" y="16" width="346" height="338" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="32" y="40" class="title">1. Proton Colour Singlet on V3</text>')
    lines.append('<text x="32" y="57" class="sub">sum(P3) = 0 -> lepton axis; 3 pairwise gluon brackets</text>')
    cx, cy, rad = 189.0, 175.0, 82.0
    angles = (-math.pi / 2.0, -math.pi / 2.0 + 2.0 * math.pi / 3.0, -math.pi / 2.0 + 4.0 * math.pi / 3.0)
    pts = [(cx + rad * math.cos(a), cy + rad * math.sin(a)) for a in angles]
    cols = ["#dc2626", "#16a34a", "#2563eb"]
    q_labels = ["q0: Q(-1/3)", "q1: ubar(2/3)", "q2: ubar(2/3)"]
    lines.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{rad:.1f}" fill="none" stroke="#e2e8f0" stroke-dasharray="4,4"/>')
    for i in range(3):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % 3]
        lines.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="#475569" stroke-width="2.2"/>')
        mx, my = 0.5 * (x1 + x2), 0.5 * (y1 + y2)
        lines.append(f'<text x="{mx:.1f}" y="{my - 5:.1f}" text-anchor="middle" style="font-size:10px;fill:#64748b">+/-g</text>')
    lines.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="5" fill="#0f172a"/>')
    lines.append(f'<text x="{cx + 8:.1f}" y="{cy + 4:.1f}" class="sub">P3=0</text>')
    for i, (px, py) in enumerate(pts):
        lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="12" fill="{cols[i]}"/>')
        ly = py - 18 if i == 0 else py + 24
        lines.append(f'<text x="{px:.1f}" y="{ly:.1f}" text-anchor="middle" class="mono">{q_labels[i]}</text>')
    lines.append(f'<text x="32" y="315" class="mono">round(sum) = {mva.proton_m}, s_perp = {mva.proton.s_perp():.1f}</text>')
    lines.append('<text x="32" y="333" class="mono">R0 = sqrt(2/3), side = sqrt(2); tick W turns 120 deg</text>')

    # Panel 2: 5-layer carry-down audit
    lines.append('<rect x="382" y="16" width="346" height="338" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="398" y="40" class="title">2. Top-Down Carry-Down Audit</text>')
    lines.append('<text x="398" y="57" class="sub">Quantum 1s/2p (left) vs Discrete 4-holon core (right)</text>')
    layers: list[dict[str, Any]] = audit["layers"]
    for idx, l in enumerate(layers):
        y = 92 + idx * 48
        q_ok = str(l["quantum_1s_2p"]).startswith("holds")
        c_ok = l["discrete_4holon"] == "holds"
        lines.append(f'<rect x="398" y="{y - 18}" width="110" height="32" rx="4" fill="#f1f5f9" stroke="#cbd5e1"/>')
        lines.append(f'<text x="453" y="{y + 2}" text-anchor="middle" class="mono">{l["layer"]}</text>')
        q_col = "#16a34a" if q_ok else "#dc2626"
        q_lbl = "HOLDS*" if q_ok else "BREAKS"
        lines.append(f'<rect x="520" y="{y - 18}" width="92" height="32" rx="4" fill="{q_col}" opacity="0.88"/>')
        lines.append(f'<text x="566" y="{y + 2}" text-anchor="middle" style="fill:#ffffff;font-size:11px;font-weight:700">{q_lbl}</text>')
        c_col = "#16a34a" if c_ok else "#dc2626"
        lines.append(f'<rect x="622" y="{y - 18}" width="90" height="32" rx="4" fill="{c_col}" opacity="0.88"/>')
        lines.append(f'<text x="667" y="{y + 2}" text-anchor="middle" style="fill:#ffffff;font-size:11px;font-weight:700">4-HOLON OK</text>')
    lines.append('<text x="398" y="330" class="sub">*First break for 1s/2p: lens^-1 (4 cosets needed); *projection^-1</text>')
    lines.append('<text x="398" y="344" class="sub">holds pointwise for integer m, then breaks at demod/machine.</text>')

    # Panel 3: Scale ratios from Lambda & Sigma vs targets
    lines.append('<rect x="748" y="16" width="346" height="338" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="764" y="40" class="title">3. One-Scale Test: Single-k Ratio Misses</text>')
    lines.append('<text x="764" y="57" class="sub">Lambda (8.78% cov) &amp; Lambda+Sigma (16.55% cov in 1..10^4)</text>')

    a_best = scale["alpha_inv_comparison"]["lambda_plus_sigma_best"]
    m_best = scale["mp_me_comparison"]["lambda_plus_sigma_best"]
    sh = scale["shared_k_best"]
    rows_p3 = [
        ("Target alpha^-1", "137.0360", "#0f172a"),
        (f"  L-only k={scale['alpha_inv_comparison']['lambda_only_best']['k']} ((2phi^2)^k)",
         f"{scale['alpha_inv_comparison']['lambda_only_best']['value']:.2f} ({scale['alpha_inv_comparison']['lambda_only_best']['rel_error']:+.2%}) MISS", "#dc2626"),
        (f"  L+S k={a_best['k']} ({a_best['form']})",
         f"{a_best['value']:.2f} ({a_best['rel_error']:+.2%}) MISS", "#dc2626"),
        ("Target m_p/m_e", "1836.1527", "#0f172a"),
        (f"  L-only/L+S k={m_best['k']} ({m_best['form']})",
         f"{m_best['value']:.2f} ({m_best['rel_error']:+.2%}) MISS", "#dc2626"),
        (f"Best shared k={sh['k']}",
         f"{sh['alpha_form']}={sh['alpha_val']:.1f}, {sh['mp_me_form']}={sh['mp_me_val']:.1f} MISS", "#b45309"),
    ]
    for idx, (lbl, val_txt, col) in enumerate(rows_p3):
        y = 95 + idx * 36
        lines.append(f'<text x="764" y="{y}" class="mono">{lbl}</text>')
        lines.append(f'<text x="764" y="{y + 15}" class="mono" style="fill:{col};font-weight:700">{val_txt}</text>')
    lines.append('<text x="764" y="325" class="sub">Triangle R(k)/L_e = (sqrt(5)/3)*2^k (exact -2 vs 1 lens step)</text>')
    lines.append('</svg>')
    return "\n".join(lines) + "\n"


def main() -> int:
    lines: list[str] = []

    def log(s: str = "") -> None:
        print(s)
        lines.append(s)

    log("=== RUN 2261: Minimal Viable Hydrogen (Top Down) & Scale Ratios ===")

    # Part 1: Parts & observer-side 1s, 2p states
    singlet_counts = hydrogen.Proton.all_singlet_counts()
    mva = hydrogen.build_minimal_atom(L=40, proton_combo="ubar+ubar+Q")
    p = mva.proton
    p_tick1 = p.tick_step(1)
    exchanges = p.allowed_gluon_exchanges()
    ex_checks: list[dict[str, Any]] = []
    for i, j, g in exchanges:
        p_after = p.gluon_exchange(i, j, g)
        ex_checks.append({
            "pair": (i, j),
            "sum_preserved": p_after.sum_root_vector() == p.sum_root_vector(),
            "singlet_preserved": p_after.is_colour_singlet(),
            "colours_swapped": (
                p_after.colour_vectors()[i] == p.colour_vectors()[j]
                and p_after.colour_vectors()[j] == p.colour_vectors()[i]
            ),
        })

    log("\n[Part 1] Minimal Viable Hydrogen Parts & 1s/2p States (L=40, a_B=4.0, potential='coulomb')")
    log(f"  Electron: -chi_0 (ebar), m={mva.electron_m}, q=-1")
    log(f"  Proton singleton combinations (charge +1, P3 sum = 0):")
    for lbl, info_row in singlet_counts.items():
        log(f"    {lbl:24s}: ordered={info_row['ordered_count']:4d}, unordered={info_row['unordered_count']:3d}, round_m={info_row['round_m']}, on_axis={info_row['all_on_lepton_axis']}")
    log(f"  Canonical proton: kinds={p.kinds()}, charges={p.charges()}, sum_charge={p.total_charge()}, m={p.round_m()}, s_perp={p.s_perp()}")
    log(f"  Under 1 tick W: still_singlet={p_tick1.is_colour_singlet()}, charge={p_tick1.total_charge()}, s_perp={p_tick1.s_perp()}, P3_3tick_period={p.tick_step(3).colour_vectors() == p.colour_vectors()}")
    log(f"  Gluon bracket exchanges: {len(exchanges)} pairwise swaps (all singlet & kind/sum preserved={all(r['singlet_preserved'] and r['colours_swapped'] for r in ex_checks)})")
    log(f"  Lowest 5 Coulomb eigenvalues (E/E1c): {[round(x, 6) for x in mva.states['energies_E1c'][:5]]}")
    log(f"  Put-in ratios from config: alpha_em=1/{1.0/mva.alpha_em:.6f}, mass_ratio_mp_me={mva.mass_ratio_mp_me:.8f}, ruler a_B={mva.a_B:.1f} links")
    log(f"  Config entries used ({len(mva.config_used)}): {', '.join(mva.config_used)}")
    for cname in ("alpha_em", "mass_ratio_mp_me", "coulomb_attraction", "a_B"):
        st = config.setting(cname)
        log(f"    config[{cname!r}] ({st.kind}): {st.value}")

    # Part 2 & 4: Carry-down audit table & leads
    audit = hydrogen.carry_down_audit(mva)
    log("\n[Part 2 & 4] Top-Down Carry-Down Audit")
    log(f"  First break for quantum 1s/2p: {audit['first_break_layer']}")
    log(f"  Discrete 4-holon core holds all the way down: {audit['discrete_4holon_holds_all_the_way']}")
    log("  Layer             | Quantum 1s/2p         | 4-holon | Smallest break/check example")
    log("  ------------------+-----------------------+---------+-----------------------------")
    for l in audit["layers"]:
        ex_s = json.dumps(_json_clean(l["smallest_example"]))
        if len(ex_s) > 95:
            ex_s = ex_s[:92] + "..."
        log(f"  {l['layer']:17s} | {l['quantum_1s_2p']:21s} | {l['discrete_4holon']:7s} | {ex_s}")
    log("\n  Detailed layer metrics & Part 4 leads:")
    for l in audit["layers"]:
        log(f"  * {l['layer']}:")
        log(f"      invariant: {l['invariant']}")
        log(f"      details:   {json.dumps(_json_clean(l['details']))}")
        log(f"      example:   {json.dumps(_json_clean(l['smallest_example']))}")
        log(f"      asks for:  {l['lead']}")

    # Part 3: 1-day (30-tick) round-trip
    rt = hydrogen.tick_one_day_roundtrip(mva)
    log("\n[Part 3] One-Day (30-Tick) Machine Round-Trip")
    core_rt = rt["discrete_4holon_core"]
    q_rt = rt["quantum_1s_2p"]
    log(f"  Discrete 4-holon core: roots_preserved={core_rt['roots_preserved']}, singlet_preserved={core_rt['singlet_preserved']}, "
        f"e-_drift={core_rt['electron_day_drift_f']}, p(u+u+Q)_drift={core_rt['proton_u_u_Q_day_drift_f']} (net={core_rt['atom_u_u_Q_net_drift_f']}), "
        f"p(u+u+dbar)_drift={core_rt['proton_u_u_dbar_day_drift_f']} (net={core_rt['atom_u_u_dbar_net_drift_f']})")
    log(f"  Quantum 1s/2p (after Coulomb put-in): E_1s={q_rt['E_1s_raw']:.6f}, E_2p={q_rt['E_2p_raw']:.6f}, "
        f"stationary_ov_1s={q_rt['coulomb_overlap_1s']:.12f}, stationary_ov_2p={q_rt['coulomb_overlap_2p']:.12f}")
    log(f"  Without put-in Coulomb (free BCC walk 30 ticks): ov_1s={q_rt['free_walk_overlap_1s']:.6f}, "
        f"ov_2p={[round(x, 6) for x in q_rt['free_walk_overlap_2p']]}, <T>_1s={q_rt['free_walk_T_1s']:.6f}")

    # Part 5: Scale ratio audit (written a priori, look-elsewhere rate, then compared) & proton triangle
    sa = hydrogen.scale_ratio_audit()
    log("\n[Part 5] Scale Ratios from Lambda & Sigma (A Priori Forms, Look-Elsewhere Rate, Target Comparison)")
    log(f"  Lambda eigenvalue |.| on parts: {sa['lambda_eigenvalue_magnitudes']}")
    log(f"  Sigma eigenvalue  |.| on parts: {sa['sigma_eigenvalue_magnitudes']}")
    log(f"  Lambda-only 1-param forms ({len(sa['lambda_only_forms'])}): {sa['lambda_only_forms']}")
    log(f"  Lambda+Sigma 1-param forms ({len(sa['lambda_plus_sigma_forms'])}): {sa['lambda_plus_sigma_forms']}")
    le = sa["look_elsewhere_1_to_10000_within_1pct"]
    log(f"  Look-elsewhere hits in 1..10000 within 1%:")
    log(f"    Lambda-only:      {le['lambda_only']['hits']:4d}/10000 ({le['lambda_only']['fraction']*100:.2f}%) across {le['lambda_only']['candidate_values']} values")
    log(f"    Lambda+Sigma:     {le['lambda_plus_sigma']['hits']:4d}/10000 ({le['lambda_plus_sigma']['fraction']*100:.2f}%) across {le['lambda_plus_sigma']['candidate_values']} values")
    log(f"    2-param 2^a*phi^b:{le['two_param_2a_phib_reference']['hits']:4d}/10000 ({le['two_param_2a_phib_reference']['fraction']*100:.2f}%) across {le['two_param_2a_phib_reference']['candidate_values']} values (reference)")

    log("  Comparison against measured ratios (no exponent rounding):")
    log(f"    Targets: alpha^-1 = {sa['targets']['alpha_inv']:.9f}, m_p/m_e = {sa['targets']['mp_me']:.8f}")
    exp = sa["continuous_exponents_unrounded"]
    log(f"    Exact continuous exponents: log_phi(alpha^-1)={exp['alpha_inv_log_phi']:.4f}, log_2(alpha^-1)={exp['alpha_inv_log_2']:.4f}, log_phi(m_p/m_e)={exp['mp_me_log_phi']:.4f}, log_2(m_p/m_e)={exp['mp_me_log_2']:.4f}")
    for tgt_key, label in (("alpha_inv_comparison", "alpha^-1"), ("mp_me_comparison", "m_p/m_e")):
        row = sa[tgt_key]
        lb = row["lambda_only_best"]
        ab = row["lambda_plus_sigma_best"]
        log(f"    {label:8s} best Lambda-only : {lb['form']} at k={lb['k']} -> {lb['value']:.4f} (rel={lb['rel_error']:+.4%}, hit_1pct={lb['hit_1pct']})")
        log(f"    {label:8s} best Lambda+Sigma: {ab['form']} at k={ab['k']} -> {ab['value']:.4f} (rel={ab['rel_error']:+.4%}, hit_1pct={ab['hit_1pct']})")
    sh = sa["shared_k_best"]
    log(f"    Shared-k best (both targets): k={sh['k']}, alpha~{sh['alpha_form']}={sh['alpha_val']:.4f} ({sh['alpha_rel_error']:+.4%}), "
        f"m_p/m_e~{sh['mp_me_form']}={sh['mp_me_val']:.4f} ({sh['mp_me_rel_error']:+.4%}), hit_1pct={sh['hit_1pct']}")

    log("\n  Proton colour triangle size vs electron lepton axis across k lens steps (Lambda^k):")
    for tr in sa["triangle_vs_electron_axis_by_k"]:
        log(f"    k={int(tr['lens_steps']):+3d}: R(k)={tr['triangle_radius']:.6g}, side(k)={tr['triangle_side']:.6g}, "
            f"R/L_e={tr['radius_over_electron']:.6g}, side/L_e={tr['side_over_electron']:.6g}")

    out_text = "\n".join(lines) + "\n"
    (HERE / "out.txt").write_text(out_text, encoding="utf-8")
    (HERE / "mva_carrydown_scale.svg").write_text(_make_svg(mva, audit, sa), encoding="utf-8")

    results: dict[str, Any] = {
        "part_1": {
            "singlet_counts": singlet_counts,
            "canonical_proton": {
                "kinds": p.kinds(),
                "charges": p.charges(),
                "total_charge": p.total_charge(),
                "round_m": p.round_m(),
                "s_perp": p.s_perp(),
                "tick_1_singlet": p_tick1.is_colour_singlet(),
                "num_gluon_exchanges": len(exchanges),
            },
            "states_summary": {
                "L": mva.states["L"],
                "a_B": mva.a_B,
                "alpha_em": mva.alpha_em,
                "mass_ratio_mp_me": mva.mass_ratio_mp_me,
                "energies_E1c": mva.states["energies_E1c"][:5],
                "config_used": mva.config_used,
            },
        },
        "part_2_and_4": audit,
        "part_3": rt,
        "part_5": sa,
    }
    (HERE / "results.json").write_text(json.dumps(_json_clean(results), indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
