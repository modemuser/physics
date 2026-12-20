"""Run 2260: Three-signature pipeline (E8 / E9 / E12), CPT binary flips, Weyl -1 storeys, and electric BitStream force.

Reads strictly from src/python/physics modules and config; writes out.txt, results.json, and pipeline_cpt_electric.svg.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Any

from physics import atom, config, e8, info, pipeline, screen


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
    obs_atom: pipeline.ObservedAtom,
    cs: dict[int, bool],
) -> str:
    """Render 3-panel SVG: (1) View-only 3D atom, (2) signed BitStream interactions, (3) W(E_n) chirality storeys."""
    lines: list[str] = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="360" viewBox="0 0 1080 360">',
        '<style>',
        '  text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; fill: #1b222c; }',
        '  .title { font-size: 14px; font-weight: 700; }',
        '  .sub { font-size: 11px; fill: #4a5568; }',
        '  .lbl { font-size: 11px; }',
        '  .mono { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11px; }',
        '</style>',
        '<rect x="0" y="0" width="1080" height="360" fill="#fbfcfe"/>',
    ]

    # Panel 1: View-only 3D ObservedAtom (project (sx, sy, sz) onto 2D isometric view)
    lines.append('<rect x="16" y="16" width="336" height="328" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="32" y="40" class="title">1. View-Only 3D Atom (ObservedAtom)</text>')
    lines.append('<text x="32" y="57" class="sub">No Machine/Modem internals exposed in View</text>')
    cx, cy, scale = 184.0, 192.0, 88.0

    def iso(pt: tuple[float, float, float]) -> tuple[float, float]:
        x, y, z = pt
        px = cx + scale * (0.866 * (x - y))
        py = cy - scale * (z - 0.35 * (x + y))
        return px, py

    ox, oy = iso((0.0, 0.0, 0.0))
    for axis_pt, lbl in (((1.1, 0.0, 0.0), "+x"), ((0.0, 1.1, 0.0), "+y"), ((0.0, 0.0, 1.1), "+z")):
        ax, ay = iso(axis_pt)
        lines.append(f'<line x1="{ox:.1f}" y1="{oy:.1f}" x2="{ax:.1f}" y2="{ay:.1f}" stroke="#cbd5e1" stroke-width="1.5"/>')
        lines.append(f'<text x="{ax + 4:.1f}" y="{ay + 4:.1f}" class="sub">{lbl}</text>')

    ex, ey = iso(obs_atom.electron_pos_3d)
    px, py = iso(obs_atom.proton_pos_3d)
    lines.append(f'<line x1="{px:.1f}" y1="{py:.1f}" x2="{ex:.1f}" y2="{ey:.1f}" stroke="#2563eb" stroke-width="2.5" stroke-dasharray="5,4"/>')
    lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="14" fill="#dc2626" opacity="0.9"/>')
    lines.append(f'<text x="{px:.1f}" y="{py + 4:.1f}" text-anchor="middle" style="fill:#ffffff;font-size:11px;font-weight:700">p+</text>')
    lines.append(f'<circle cx="{ex:.1f}" cy="{ey:.1f}" r="11" fill="#2563eb" opacity="0.9"/>')
    lines.append(f'<text x="{ex:.1f}" y="{ey + 4:.1f}" text-anchor="middle" style="fill:#ffffff;font-size:11px;font-weight:700">e-</text>')
    lines.append(f'<text x="32" y="308" class="mono">e-: m={obs_atom.electron_m} q={obs_atom.electron_charge}</text>')
    lines.append(f'<text x="32" y="325" class="mono">p+: m={obs_atom.proton_m} |dr|={obs_atom.separation_3d:.4f}</text>')

    # Panel 2: Signed BitStream force
    lines.append('<rect x="372" y="16" width="336" height="328" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="388" y="40" class="title">2. BitStream Sign Force (Q = -dc/6 + p2/30)</text>')
    lines.append('<text x="388" y="57" class="sub">240/240 match; sin^2 theta_W = 3/8 (T3^2=1/2, Y^2=5/6)</text>')
    bar_items = [
        ("e- vs p+ (Q prod = -1)", -1.0, "#16a34a"),
        ("e- vs e+ (Q prod = -1)", -1.0, "#16a34a"),
        ("W+ vs W- (Q prod = -1)", -1.0, "#16a34a"),
        ("e- vs nu (Q prod =  0)", 0.0, "#64748b"),
        ("e- vs e- (Q prod = +1)", 1.0, "#dc2626"),
        ("p+ vs p+ (Q prod = +1)", 1.0, "#dc2626"),
    ]
    mid_x = 590.0
    lines.append(f'<line x1="{mid_x:.1f}" y1="78" x2="{mid_x:.1f}" y2="295" stroke="#94a3b8" stroke-width="1.2"/>')
    for idx, (label, val, col) in enumerate(bar_items):
        y = 95 + idx * 34
        lines.append(f'<text x="388" y="{y + 4}" class="mono">{label}</text>')
        if val < 0:
            lines.append(f'<rect x="{mid_x - 62:.1f}" y="{y - 8}" width="62" height="14" rx="2" fill="{col}"/>')
        elif val > 0:
            lines.append(f'<rect x="{mid_x:.1f}" y="{y - 8}" width="62" height="14" rx="2" fill="{col}"/>')
        else:
            lines.append(f'<circle cx="{mid_x:.1f}" cy="{y - 1}" r="4" fill="{col}"/>')
    lines.append('<text x="528" y="316" class="sub">Attract (-)</text>')
    lines.append('<text x="615" y="316" class="sub">Repel (+)</text>')

    # Panel 3: -1 in W(E_n) chirality storeys
    lines.append('<rect x="728" y="16" width="336" height="328" rx="8" fill="#ffffff" stroke="#d9e2ec"/>')
    lines.append('<text x="744" y="40" class="title">3. Weyl -1 across E_n Storeys</text>')
    lines.append('<text x="744" y="57" class="sub">Chirality lives in middle storeys E_3..E_6</text>')
    for n in range(1, 9):
        bx = 752 + (n - 1) * 37
        has_minus_one = cs[n]
        fill = "#2563eb" if has_minus_one else "#f59e0b"
        h = 140 if has_minus_one else 84
        by = 235 - h
        lines.append(f'<rect x="{bx}" y="{by}" width="26" height="{h}" rx="4" fill="{fill}" opacity="0.88"/>')
        lines.append(f'<text x="{bx + 13}" y="255" text-anchor="middle" class="mono">E{n}</text>')
        tag = "-1 in W" if has_minus_one else "chiral"
        lines.append(f'<text x="{bx + 13}" y="{by - 6}" text-anchor="middle" style="font-size:9px">{tag}</text>')
    lines.append('<text x="744" y="295" class="mono">E1, E2, E7, E8: -1 in W(E_n) (non-chiral)</text>')
    lines.append('<text x="744" y="315" class="mono">E3, E4, E5, E6: -1 not in W(E_n) (chiral)</text>')
    lines.append('</svg>')
    return "\n".join(lines) + "\n"


def main() -> int:
    lines: list[str] = []

    def log(s: str = "") -> None:
        print(s)
        lines.append(s)

    log("=== RUN 2260: Pipeline (E8/E9/E12), Gravity vs Electric, CPT, Weyl -1 ===")

    # Part A: Pipeline types, 120 vs 240 BitStream, E9 delta killed, Census, View-only 3D atom, Bell
    mach = pipeline.Machine(roots=e8.ROOTS)
    stream = mach.emit(30)
    buckets_bits: dict[tuple[int, ...], list[int]] = {}
    keys_signed: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for idx, ch in enumerate(stream.channels):
        buckets_bits.setdefault(ch.bits, []).append(idx)
        keys_signed.add((ch.bits, ch.signs))
    opposite_pairs = all(
        len(idxs) == 2 and e8.ROOTS[idxs[1]] == e8.neg(e8.ROOTS[idxs[0]])
        for idxs in buckets_bits.values()
    )

    c9 = pipeline.Modem.e9_cartan()
    c9_det = screen.matrix_det([[Fraction(v) for v in row] for row in c9])
    delta = pipeline.Modem.delta_vector()
    proj_delta = pipeline.Modem.project_e9_to_e8(delta)

    view240 = pipeline.run_2255_census_via_pipeline()
    census = view240.census_summary()
    obs_atom = pipeline.ViewRecognizer().recognize_atom(view240)
    assert obs_atom is not None

    bell_nl = pipeline.pipeline_bell_chsh(local_factor=False)
    bell_loc = pipeline.pipeline_bell_chsh(local_factor=True)

    log("\n[Part A] Three-signature pipeline (Machine E8 / Modem E9 / View E12)")
    log(f"  Signatures: Machine={pipeline.Machine.SIGNATURE_TYPE}/{pipeline.Machine.STOREY}, "
        f"Modem={pipeline.Modem.SIGNATURE_TYPE}/{pipeline.Modem.STOREY}, "
        f"View={pipeline.View.SIGNATURE_TYPE}/{pipeline.View.STOREY} {pipeline.View.SIGNATURE}")
    log(f"  BitStream day distinct: plain 0/1={len(buckets_bits)} (all opposite pairs={opposite_pairs}), "
        f"(bits, signs)={len(keys_signed)}")
    log(f"  E9 Cartan det={c9_det}, delta={delta}, project_e9_to_e8(delta)={proj_delta}")
    log(f"  Census causal: {census['causal']}, shells={len(census['shells'])}")
    log(f"  View-only 3D ObservedAtom: e_m={obs_atom.electron_m}, p_m={obs_atom.proton_m}, "
        f"e_3d={obs_atom.electron_pos_3d}, p_3d={obs_atom.proton_pos_3d}, |dr|={obs_atom.separation_3d:.6f}, "
        f"q_e={obs_atom.electron_charge}, q_p={obs_atom.proton_charge}, attractive={obs_atom.attractive}")
    log(f"  Bell H-010/H-011: interval_ab={bell_nl['interval_ab']}, "
        f"non-local CHSH={bell_nl['chsh']:.12f} (Tsirelson={bell_nl['tsirelson_bound']:.12f}), "
        f"local-hidden CHSH={bell_loc['chsh']:.12f} (max={bell_loc['effective_max']:.1f})")

    # Part B: Gravity base layer config & unsigned stream statistics
    g_cfg = config.setting("gravity_base_field")
    st_eps1: dict[str, Any] = info.base_layer_statistics(r=[10.0], eps=1.0, profile="harmonic_continuum", source_strength=0.2)
    with config.override(eps=4.2):
        st_eps4: dict[str, Any] = info.base_layer_statistics(r=[10.0], eps=4.2, profile="harmonic_continuum", source_strength=0.2)
    pot_e: dict[str, Any] = info.base_layer_potential(K_val=[0.05], particle="electron", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    pot_p: dict[str, Any] = info.base_layer_potential(K_val=[0.05], particle="proton", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    pot_nu: dict[str, Any] = info.base_layer_potential(K_val=[0.05], particle="neutrino", eps=1.0, profile="harmonic_bcc", source_strength=0.2)

    log("\n[Part B] Gravity base layer (unsigned, two sides separated)")
    log(f"  config.gravity_base_field: force={g_cfg.value['force']}, unsigned={g_cfg.value['unsigned']}, alias_ok={config.get('base_field') == config.get('gravity_base_field')}")
    log(f"  machine inv_T_stream(r=10, eps=1 vs 4.2): {float(st_eps1['machine']['inv_T_stream'][0]):.12f} vs {float(st_eps4['machine']['inv_T_stream'][0]):.12f}")
    log(f"  observer eps_loc(r=10, eps=1 vs 4.2): {float(st_eps1['observer']['eps_loc'][0]):.12f} vs {float(st_eps4['observer']['eps_loc'][0]):.12f}")
    log(f"  unsigned base_layer V_free(K=0.05): electron={float(pot_e['V_free'][0]):.6f}, proton={float(pot_p['V_free'][0]):.6f}, nu={float(pot_nu['V_free'][0]):.6f}")

    # Part C: CPT three binary flips
    cpt = pipeline.cpt_audit()
    log("\n[Part C] C, P, T three binary flips")
    log(f"  C antiparticle matches: {cpt['C_antiparticle_matches']}/240")
    log(f"  P swaps n2<->n3={cpt['P_swaps_n2_n3']}, mirrors 3D space={cpt['P_mirrors_3d_space']}")
    log(f"  T flips time={cpt['T_flips_time']}, CPT restores time & proper 3D rot={cpt['CPT_restores_time_and_proper_3d_rot']}")
    log(f"  Census invariant under C={cpt['census_invariant_under_C']}, P={cpt['census_invariant_under_P']}, T={cpt['census_invariant_under_T']}, CPT={cpt['census_invariant_under_CPT']}, shells CPT={cpt['shells_invariant_under_CPT']}")
    log(f"  D4 25-holon bound state overlaps: C={cpt['D4_overlap_C']:+.6f}, P={cpt['D4_overlap_P']:+.6f}, T(edge_rev)={cpt['D4_overlap_T_edge_rev']:+.6f}, CPT(E8)={cpt['D4_overlap_CPT_e8']:+.6f}, eigenspace_ok={cpt['D4_eigenspace_preserved_under_all']}")

    # Part D: -1 in W(E_n) across Bourbaki nodes 1..8
    cs = e8.chiral_storeys()
    invs = {n: e8.dynkin_involution(n) for n in range(1, 9)}
    log("\n[Part D] Weyl -1 across Bourbaki storeys E_1..E_8")
    for n in range(1, 9):
        log(f"  E_{n}: minus_one_in_W={cs[n]!s:5s}, dynkin_involution={invs[n]}")

    # Part E: Signed BitStream electric force & atom.score(potential='electric')
    pa = pipeline.pipeline_pair_sign_analysis()
    lv_att = atom.net_atom(L=16, a_B=4.0, k=4, potential="electric", Z=1)
    lv_rep = atom.net_atom(L=16, a_B=4.0, k=4, potential="electric", Z=-1)
    score_rows = atom.score(potential="electric")

    log("\n[Part E] Signed BitStream electric charge & atom.score(potential='electric')")
    log(f"  Q = -dc/6 + p2/30 exact matches: {pa['matches_240']}/240")
    log(f"  Carrier norm^2: <T3,T3>={pa['t3_carrier_norm_sq']}, <Y,Y>={pa['y_carrier_norm_sq']}, sin^2(theta_W)={pa['weinberg_sin2_theta_W']}")
    log(f"  Raw sign dots: {pa['raw_sign_dots']}")
    for k_pair, info_p in pa["pair_products"].items():
        log(f"  Pair {k_pair:16s}: q1={info_p['q1']}, q2={info_p['q2']}, prod={info_p['product']}, {info_p['sign']}")
    log(f"  Small-box L=16 net_atom(potential='electric'): Z=+1 ground={lv_att[0][0]:.6f} (bound), Z=-1 ground={lv_rep[0][0]:.6f} (repulsive)")
    log("  atom.score(potential='electric', L=64, a_B=4.0, g=pi/4):")
    score_json: list[dict[str, Any]] = []
    for tid, desc, x_meas, s_err, pred, pull in score_rows:
        log(f"    {tid}: pred={pred} vs meas={x_meas} +- {s_err} (pull={pull})")
        score_json.append({
            "id": tid,
            "desc": desc,
            "measured": x_meas,
            "sigma": s_err,
            "pred": pred,
            "pull": pull,
        })

    out_text = "\n".join(lines) + "\n"
    (HERE / "out.txt").write_text(out_text, encoding="utf-8")
    (HERE / "pipeline_cpt_electric.svg").write_text(_make_svg(obs_atom, cs), encoding="utf-8")

    results: dict[str, Any] = {
        "part_a": {
            "plain_day_distinct": len(buckets_bits),
            "signed_day_distinct": len(keys_signed),
            "plain_buckets_are_opposite_pairs": opposite_pairs,
            "e9_det": c9_det,
            "project_e9_delta": proj_delta,
            "census": census,
            "observed_atom": {
                "electron_m": obs_atom.electron_m,
                "proton_m": obs_atom.proton_m,
                "electron_pos_3d": obs_atom.electron_pos_3d,
                "proton_pos_3d": obs_atom.proton_pos_3d,
                "separation_3d": obs_atom.separation_3d,
                "electron_charge": obs_atom.electron_charge,
                "proton_charge": obs_atom.proton_charge,
                "attractive": obs_atom.attractive,
            },
            "bell_nonlocal": bell_nl,
            "bell_local": bell_loc,
        },
        "part_b": {
            "gravity_base_field": g_cfg.value,
            "inv_T_stream_r10_eps1": float(st_eps1["machine"]["inv_T_stream"][0]),
            "inv_T_stream_r10_eps42": float(st_eps4["machine"]["inv_T_stream"][0]),
            "eps_loc_r10_eps1": float(st_eps1["observer"]["eps_loc"][0]),
            "eps_loc_r10_eps42": float(st_eps4["observer"]["eps_loc"][0]),
            "V_free_K005": {
                "electron": float(pot_e["V_free"][0]),
                "proton": float(pot_p["V_free"][0]),
                "neutrino": float(pot_nu["V_free"][0]),
            },
        },
        "part_c": cpt,
        "part_d": {
            "chiral_storeys": {str(k): v for k, v in cs.items()},
            "dynkin_involutions": {str(k): v for k, v in invs.items()},
        },
        "part_e": {
            "pair_sign_analysis": pa,
            "net_atom_L16_attractive_ground": lv_att[0][0],
            "net_atom_L16_repulsive_ground": lv_rep[0][0],
            "atom_score_electric": score_json,
        },
    }
    (HERE / "results.json").write_text(json.dumps(_json_clean(results), indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
