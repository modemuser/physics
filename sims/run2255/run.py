"""run2255: Image of all 240 E8 roots under round = Pi5 o Lambda and on the 5-fold screen V_(5,1) (Step 3).

Uses physics.screen and physics.labels (both old_label and tick_frame_label) to compute and tabulate:
  - round_map(r): Minkowski norm, causal kind (zero/null/time-like/space-like), own time T,
    3D space_tau vector, longitudinal projection along axis (1, 1, -1)/sqrt(3), transverse radius, coset in Z/2 x Z/2
  - 5-fold screen (V_(5,1)) radius/angle, window V_(5,2) radius/angle, V_4 norm
  - breakdown by kind, charge, generation (tick_frame_label and old_label), plus the five chi roots.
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
from physics import e8, labels, screen


def gen_family(g) -> str:
    if g is None:
        return "None"
    if isinstance(g, tuple):
        return f"tag_{g[0]}"
    return f"g_{g}"


def round6(x: float) -> float:
    return round(float(x), 6)


def write_svg_screen_roots(path: str, records: list[dict]) -> None:
    """Plot all 240 roots projected onto the 72-degree screen V_(5,1), coloured by tick_frame generation tag."""
    W, H = 820, 620
    cx, cy = 320.0, 310.0
    rmax = max(max(abs(r["x51"]), abs(r["y51"])) for r in records) * 1.15
    scale = 250.0 / max(rmax, 1.0)
    colors = {
        "tag_1": "#e63946",
        "tag_2": "#457b9d",
        "tag_r": "#2a9d8f",
        "None": "#4a4e69",
    }
    radii_unique = sorted({round(r["r51"], 4) for r in records if r["r51"] > 1e-6})
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="16" font-weight="600" fill="#1a1a1a">All 240 E8 roots on the 72-degree screen V_(5,1)</text>',
        f'<text x="{W/2}" y="46" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">Coloured by tick_frame_label generation tag (tag_1, tag_2, tag_r, None); rings mark exact root radii</text>',
    ]
    for rad in radii_unique:
        lines.append(f'<circle cx="{cx}" cy="{cy}" r="{rad*scale:.2f}" fill="none" stroke="#e0dad0" stroke-width="1" stroke-dasharray="3,3"/>')
    lines.append(f'<line x1="{cx-265}" y1="{cy}" x2="{cx+265}" y2="{cy}" stroke="#e5e0d5" stroke-width="1"/>')
    lines.append(f'<line x1="{cx}" y1="{cy-265}" x2="{cx}" y2="{cy+265}" stroke="#e5e0d5" stroke-width="1"/>')

    # Group coinciding points slightly or vary radius by layer
    for idx, r in enumerate(records):
        col = colors.get(r["tick_gen_fam"], "#333333")
        rad_pt = 6.2 if r["is_five_chi"] else (4.2 if r["tick_gen_fam"] != "None" else 3.3)
        stroke = ' stroke="#111111" stroke-width="1.4"' if r["is_five_chi"] else ' stroke="#ffffff" stroke-width="0.6"'
        sx = cx + r["x51"] * scale
        sy = cy - r["y51"] * scale
        lines.append(f'<circle cx="{sx:.2f}" cy="{sy:.2f}" r="{rad_pt:.1f}" fill="{col}" fill-opacity="0.82"{stroke}/>')

    # Legend on the right
    lx, ly = 615.0, 110.0
    lines.append(f'<text x="{lx}" y="{ly-18}" font-family="system-ui, sans-serif" font-size="13" font-weight="600" fill="#222">Tick-frame generation</text>')
    for i, (tag, lbl) in enumerate([
        ("tag_1", "tag_1 (generation '1')"),
        ("tag_2", "tag_2 (generation '2')"),
        ("tag_r", "tag_r (generation 'r')"),
        ("None", "None (gauge / singlet / X)"),
    ]):
        y = ly + i * 26
        lines.append(f'<circle cx="{lx+7}" cy="{y-4}" r="5" fill="{colors[tag]}"/>')
        lines.append(f'<text x="{lx+20}" y="{y}" font-family="system-ui, sans-serif" font-size="11.5" fill="#333">{lbl}</text>')
    y_chi = ly + 125
    lines.append(f'<circle cx="{lx+7}" cy="{y_chi-4}" r="6.2" fill="#e63946" stroke="#111111" stroke-width="1.4"/>')
    lines.append(f'<text x="{lx+20}" y="{y_chi}" font-family="system-ui, sans-serif" font-size="11.5" fill="#333">five chi (black rim)</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def write_svg_round_causal(path: str, records: list[dict]) -> None:
    """Plot own time T vs Minkowski norm and transverse spatial radius under round by SM kind (tick frame)."""
    W, H = 900, 460
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15.5" font-weight="600" fill="#1a1a1a">Image of all 240 roots under round = Pi_5 o Lambda (tick_frame_label)</text>',
        f'<text x="{W/2}" y="46" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#555555">Left: Own time T vs Minkowski norm; Right: Longitudinal axis (1,1,-1)/sqrt(3) vs transverse radius (leptons on y=0)</text>',
    ]
    kind_colors = {
        "gluon": "#6a4c93",
        "W": "#f4a261",
        "L": "#1d3557",
        "e^c": "#2a9d8f",
        "Lbar": "#457b9d",
        "ebar": "#52b788",
        "nu^c/singlet": "#8d99ae",
        "Q": "#e63946",
        "u^c": "#d62828",
        "d^c": "#b5179e",
        "Qbar": "#f77f00",
        "ubar(u)": "#d90429",
        "dbar": "#9d4edd",
        "X": "#5c4742",
    }

    # Left panel: T (x in [-4, 4]) vs norm (y in [-12, 12])
    lx0, ly0, pw, ph = 65.0, 75.0, 350.0, 310.0
    lines.append(f'<rect x="{lx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{lx0 + pw/2}" y="{ly0 - 8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Own time T vs Minkowski norm |m|^2</text>')
    # Zero lines
    x_map = lambda t: lx0 + (t + 4.0) / 8.0 * pw
    y_map = lambda nrm: ly0 + ph - (nrm + 12.0) / 24.0 * ph
    lines.append(f'<line x1="{lx0}" y1="{y_map(0):.1f}" x2="{lx0+pw}" y2="{y_map(0):.1f}" stroke="#bbb" stroke-dasharray="4,3"/>')
    lines.append(f'<line x1="{x_map(0):.1f}" y1="{ly0}" x2="{x_map(0):.1f}" y2="{ly0+ph}" stroke="#ccc"/>')

    seen_left = collections.Counter()
    for r in records:
        key = (r["T"], r["minkowski_norm"], r["tick_kind"])
        idx = seen_left[key]
        seen_left[key] += 1
        col = kind_colors.get(r["tick_kind"], "#333")
        # small deterministic jitter so distinct kinds at same (T, norm) show up
        off_x = ((hash(r["tick_kind"]) % 11) - 5) * 1.4
        sx = x_map(r["T"]) + off_x
        sy = y_map(r["minkowski_norm"])
        lines.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="3.6" fill="{col}" fill-opacity="0.72"/>')

    # Right panel: s_long vs s_perp
    rx0 = 490.0
    lines.append(f'<rect x="{rx0}" y="{ly0}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#dcd6ca"/>')
    lines.append(f'<text x="{rx0 + pw/2}" y="{ly0 - 8}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12.5" font-weight="600" fill="#222">Spatial projection: s_long vs s_perp</text>')
    s_x = lambda sl: rx0 + (sl + 3.5) / 7.0 * pw
    s_y = lambda sp_: ly0 + ph - (sp_ + 0.3) / 3.5 * ph
    lines.append(f'<line x1="{rx0}" y1="{s_y(0):.1f}" x2="{rx0+pw}" y2="{s_y(0):.1f}" stroke="#2a9d8f" stroke-width="1.2" stroke-dasharray="4,3"/>')
    lines.append(f'<line x1="{s_x(0):.1f}" y1="{ly0}" x2="{s_x(0):.1f}" y2="{ly0+ph}" stroke="#ccc"/>')
    for r in records:
        col = kind_colors.get(r["tick_kind"], "#333")
        sx = s_x(r["s_long"])
        sy = s_y(r["s_perp"])
        lines.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="3.6" fill="{col}" fill-opacity="0.75"/>')

    # Footer legend
    items = [("gluon", "#6a4c93"), ("W", "#f4a261"), ("L/Lbar", "#1d3557"), ("e^c/ebar", "#2a9d8f"), ("Q/u^c/d^c", "#e63946"), ("X", "#5c4742")]
    lx_f = 95.0
    for nm, col in items:
        lines.append(f'<circle cx="{lx_f}" cy="428" r="4.5" fill="{col}"/>')
        lines.append(f'<text x="{lx_f+9}" y="432" font-family="system-ui, sans-serif" font-size="11" fill="#333">{nm}</text>')
        lx_f += 125.0
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    chi_set = set(screen.five_chi())
    chi_list = screen.five_chi()
    axis_n = np.array([1.0, 1.0, -1.0], dtype=np.float64) / math.sqrt(3.0)

    records: list[dict] = []
    for idx, r in enumerate(e8.ROOTS):
        ol = labels.old_label(r)
        tl = labels.tick_frame_label(r)
        m_pi5 = screen.pi5(r)
        m_rnd = screen.round_map(r)
        nrm = int(screen.minkowski_norm(m_rnd))
        ck = screen.causal_kind(m_rnd)
        T = int(screen.own_time(m_rnd))
        st = [float(x) for x in screen.space_tau(m_rnd)]
        st_arr = np.array(st, dtype=np.float64)
        s_mag = float(np.linalg.norm(st_arr))
        s_long = float(np.dot(st_arr, axis_n))
        s_perp = float(np.linalg.norm(st_arr - s_long * axis_n))

        x51, y51 = screen.project_screen(r)
        (x52, y52), w_v4 = screen.project_window(r)
        r51 = math.hypot(x51, y51)
        r52 = math.hypot(x52, y52)
        rv4 = math.sqrt(sum(x * x for x in w_v4))
        ang51 = (math.degrees(math.atan2(y51, x51)) % 360.0) if r51 > 1e-10 else 0.0
        ang52 = (math.degrees(math.atan2(y52, x52)) % 360.0) if r52 > 1e-10 else 0.0

        records.append({
            "idx": idx,
            "root": list(r),
            "is_five_chi": r in chi_set,
            "five_chi_pos": chi_list.index(r) if r in chi_set else None,
            "pi5": list(m_pi5),
            "round": list(m_rnd),
            "coset": list(screen.round_coset(r)),
            "minkowski_norm": nrm,
            "causal": ck,
            "T": T,
            "space_tau": [str(x) for x in screen.space_tau(m_rnd)],
            "s_mag": round6(s_mag),
            "s_long": round6(s_long),
            "s_perp": round6(s_perp),
            "x51": round6(x51),
            "y51": round6(y51),
            "r51": round6(r51),
            "ang51": round(ang51, 3),
            "x52": round6(x52),
            "y52": round6(y52),
            "r52": round6(r52),
            "ang52": round(ang52, 3),
            "rv4": round6(rv4),
            "tick_kind": tl.kind,
            "tick_gen_fam": gen_family(tl.generation),
            "tick_gen_raw": str(tl.generation),
            "tick_colour": str(tl.colour),
            "tick_T3": str(tl.T3),
            "tick_Y": str(tl.Y),
            "tick_charge": str(tl.charge),
            "old_kind": ol.kind,
            "old_gen": ol.generation,
            "old_colour": str(ol.colour),
            "old_T3": str(ol.T3),
            "old_Y": str(ol.Y),
            "old_charge": str(ol.charge),
        })

    # ---- Summaries & tables ----
    causal_all = collections.Counter(r["causal"] for r in records)
    norm_all = collections.Counter(r["minkowski_norm"] for r in records)
    T_all = collections.Counter(r["T"] for r in records)
    coset_all = collections.Counter(tuple(r["coset"]) for r in records)

    # Unique (r51, r52, rv4) triples across all 240 roots
    radii_triples = collections.Counter((r["r51"], r["r52"], r["rv4"]) for r in records)

    def tabulate(group_key: str, subset: list[dict] | None = None) -> dict:
        rows = records if subset is None else subset
        grouped = collections.defaultdict(list)
        for rec in rows:
            grouped[str(rec[group_key])].append(rec)
        out = {}
        for k in sorted(grouped.keys()):
            grp = grouped[k]
            out[k] = {
                "count": len(grp),
                "causal": dict(sorted(collections.Counter(x["causal"] for x in grp).items())),
                "norms": dict(sorted(collections.Counter(x["minkowski_norm"] for x in grp).items())),
                "T": dict(sorted(collections.Counter(x["T"] for x in grp).items())),
                "s_perp_zero": sum(1 for x in grp if x["s_perp"] < 1e-9),
                "s_perp_nonzero": sum(1 for x in grp if x["s_perp"] >= 1e-9),
                "s_perp_vals": sorted({x["s_perp"] for x in grp}),
                "r51_vals": sorted({x["r51"] for x in grp}),
                "r52_vals": sorted({x["r52"] for x in grp}),
                "cosets": dict(sorted((str(c), n) for c, n in collections.Counter(tuple(x["coset"]) for x in grp).items())),
            }
        return out

    by_tick_kind = tabulate("tick_kind")
    by_tick_charge = tabulate("tick_charge")
    by_tick_gen = tabulate("tick_gen_fam")
    by_old_kind = tabulate("old_kind")
    by_old_charge = tabulate("old_charge")
    by_old_gen = tabulate("old_gen")

    # Separate leptons vs quarks in tick frame
    tick_lepton_kinds = {"L", "e^c", "Lbar", "ebar", "nu^c/singlet"}
    tick_quark_kinds = {"Q", "u^c", "d^c", "Qbar", "ubar(u)", "dbar"}
    tick_gauge_kinds = {"gluon", "W"}
    old_lepton_kinds = {"e", "e^c", "nu", "nu^c", "-e", "-e^c", "-nu", "-nu^c"}
    old_quark_kinds = {"u", "d", "u^c", "d^c", "-u", "-d", "-u^c", "-d^c"}

    def sector_summary(kinds_set: set[str], field: str) -> dict:
        sub = [r for r in records if r[field] in kinds_set]
        return {
            "count": len(sub),
            "causal": dict(sorted(collections.Counter(x["causal"] for x in sub).items())),
            "norms": dict(sorted(collections.Counter(x["minkowski_norm"] for x in sub).items())),
            "T": dict(sorted(collections.Counter(x["T"] for x in sub).items())),
            "s_perp_zero": sum(1 for x in sub if x["s_perp"] < 1e-9),
            "s_perp_nonzero": sum(1 for x in sub if x["s_perp"] >= 1e-9),
            "s_perp_vals": sorted({x["s_perp"] for x in sub}),
            "r51_vals": sorted({x["r51"] for x in sub}),
            "r52_vals": sorted({x["r52"] for x in sub}),
        }

    # Detailed check on five chi
    chi_records = sorted([r for r in records if r["is_five_chi"]], key=lambda x: x["five_chi_pos"])

    # Check if any roots are strictly null (minkowski_norm == 0 and round != 0)
    null_roots = [r for r in records if r["causal"] == "null"]
    zero_roots = [r for r in records if r["causal"] == "zero"]

    # Check golden-ladder ratio r51 / r52 across unique radii
    golden_table = []
    for (r51, r52, rv4), cnt in sorted(radii_triples.items()):
        ratio = round6(r51 / r52) if r52 > 1e-9 else None
        golden_table.append({
            "r51": r51,
            "r52": r52,
            "rv4": rv4,
            "r51_sq_plus_r52_sq": round6(r51 * r51 + r52 * r52),
            "total_sq": round6(r51 * r51 + r52 * r52 + rv4 * rv4),
            "ratio_r51_over_r52": ratio,
            "count": cnt,
        })

    # Check within tick_gen_fam == tag_1, tag_2, tag_r: raw generation vs (r51, r52, ang51)
    tick_gen_detail = collections.defaultdict(list)
    for r in records:
        if r["tick_gen_fam"].startswith("tag_"):
            tick_gen_detail[r["tick_gen_raw"]].append((r["r51"], r["r52"], r["tick_kind"]))

    summary = {
        "overall_causal": dict(sorted(causal_all.items())),
        "overall_norms": dict(sorted(norm_all.items())),
        "overall_T": dict(sorted(T_all.items())),
        "overall_cosets": {str(k): v for k, v in sorted(coset_all.items())},
        "golden_radii_triples": golden_table,
        "tick_sectors": {
            "gauge_gluon_W": sector_summary(tick_gauge_kinds, "tick_kind"),
            "leptons": sector_summary(tick_lepton_kinds, "tick_kind"),
            "quarks": sector_summary(tick_quark_kinds, "tick_kind"),
            "X_12": sector_summary({"X"}, "tick_kind"),
        },
        "old_sectors": {
            "gauge_gluon_W": sector_summary({"gluon", "W_boson"}, "old_kind"),
            "leptons": sector_summary(old_lepton_kinds, "old_kind"),
            "quarks": sector_summary(old_quark_kinds, "old_kind"),
            "room_carrier": sector_summary({"room_carrier"}, "old_kind"),
            "Higgs_10_6": sector_summary({"Higgs_10_6"}, "old_kind"),
            "leptoquark_3_2": sector_summary({"leptoquark_3_2"}, "old_kind"),
        },
        "by_tick_kind": by_tick_kind,
        "by_tick_charge": by_tick_charge,
        "by_tick_gen": by_tick_gen,
        "by_old_kind": by_old_kind,
        "by_old_charge": by_old_charge,
        "by_old_gen": by_old_gen,
        "null_roots_summary": {
            "count": len(null_roots),
            "by_tick_kind": dict(collections.Counter(r["tick_kind"] for r in null_roots)),
            "by_old_kind": dict(collections.Counter(r["old_kind"] for r in null_roots)),
            "round_images": sorted({tuple(r["round"]) for r in null_roots}),
        },
        "zero_roots_summary": {
            "count": len(zero_roots),
            "by_tick_kind": dict(collections.Counter(r["tick_kind"] for r in zero_roots)),
            "by_old_kind": dict(collections.Counter(r["old_kind"] for r in zero_roots)),
        },
        "five_chi": [
            {
                "pos": r["five_chi_pos"],
                "root": r["root"],
                "pi5": r["pi5"],
                "round": r["round"],
                "coset": r["coset"],
                "minkowski_norm": r["minkowski_norm"],
                "causal": r["causal"],
                "T": r["T"],
                "space_tau": r["space_tau"],
                "r51": r["r51"],
                "ang51": r["ang51"],
                "r52": r["r52"],
                "ang52": r["ang52"],
                "rv4": r["rv4"],
                "tick_kind": r["tick_kind"],
                "tick_charge": r["tick_charge"],
                "tick_gen_raw": r["tick_gen_raw"],
                "old_kind": r["old_kind"],
                "old_gen": r["old_gen"],
            }
            for r in chi_records
        ],
    }

    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    write_svg_screen_roots(os.path.join(HERE, "screen_240_roots.svg"), records)
    write_svg_round_causal(os.path.join(HERE, "round_causal_by_kind.svg"), records)

    # Deterministic human-readable text output
    lines = []
    lines.append("run2255: 240 E8 roots under round = Pi5 o Lambda and on the 5-fold screen")
    lines.append("")
    lines.append("1. Overall census under round (240 roots):")
    lines.append(f"  causal: {summary['overall_causal']}")
    lines.append(f"  norms:  {summary['overall_norms']}")
    lines.append(f"  T:      {summary['overall_T']}")
    lines.append(f"  cosets: {summary['overall_cosets']}")
    lines.append("")
    lines.append("2. Radii triples (r51 on V_(5,1), r52 on V_(5,2), rv4 on V_4):")
    for row in golden_table:
        lines.append(
            f"  count={row['count']:3d}  r51={row['r51']:.6f}  r52={row['r52']:.6f}  "
            f"rv4={row['rv4']:.6f}  r51/r52={row['ratio_r51_over_r52']}  |V5|^2={row['r51_sq_plus_r52_sq']:.6f}"
        )
    lines.append("")
    lines.append("3. Gauge, lepton, quark sectors under round and on the screen:")
    lines.append("  Tick-frame sectors:")
    for nm, sec in summary["tick_sectors"].items():
        lines.append(
            f"    {nm:15s}: n={sec['count']:3d}  causal={sec['causal']}  T={sec['T']}  "
            f"s_perp==0:{sec['s_perp_zero']} s_perp>0:{sec['s_perp_nonzero']}  r51={sec['r51_vals']}"
        )
    lines.append("  Old-label sectors:")
    for nm, sec in summary["old_sectors"].items():
        lines.append(
            f"    {nm:15s}: n={sec['count']:3d}  causal={sec['causal']}  T={sec['T']}  "
            f"s_perp==0:{sec['s_perp_zero']} s_perp>0:{sec['s_perp_nonzero']}  r51={sec['r51_vals']}"
        )
    lines.append("")
    lines.append("4. Tick-frame breakdown by kind:")
    for k, d in by_tick_kind.items():
        lines.append(f"  {k:14s}: n={d['count']:2d}  causal={d['causal']}  norms={d['norms']}  T={d['T']}  s_perp={d['s_perp_vals']}  r51={d['r51_vals']}")
    lines.append("")
    lines.append("5. Tick-frame breakdown by charge:")
    for k, d in by_tick_charge.items():
        lines.append(f"  Q={k:5s}: n={d['count']:2d}  causal={d['causal']}  T={d['T']}  s_perp={d['s_perp_vals']}  r51={d['r51_vals']}")
    lines.append("")
    lines.append("6. Tick-frame breakdown by generation family:")
    for k, d in by_tick_gen.items():
        lines.append(f"  {k:8s}: n={d['count']:3d}  causal={d['causal']}  T={d['T']}  s_perp={d['s_perp_vals']}  r51={d['r51_vals']}  r52={d['r52_vals']}")
    lines.append("")
    lines.append("7. Old-label breakdown by generation:")
    for k, d in by_old_gen.items():
        lines.append(f"  gen={k:3s}: n={d['count']:3d}  causal={d['causal']}  T={d['T']}  s_perp={d['s_perp_vals']}  r51={d['r51_vals']}")
    lines.append("")
    lines.append("8. Null and zero roots under round:")
    lines.append(f"  null (n={summary['null_roots_summary']['count']}): tick={summary['null_roots_summary']['by_tick_kind']}, old={summary['null_roots_summary']['by_old_kind']}")
    lines.append(f"  zero (n={summary['zero_roots_summary']['count']}): tick={summary['zero_roots_summary']['by_tick_kind']}, old={summary['zero_roots_summary']['by_old_kind']}")
    lines.append("")
    lines.append("9. The five chi roots:")
    for c in summary["five_chi"]:
        lines.append(
            f"  chi_{c['pos']+1}: round={c['round']} norm={c['minkowski_norm']} ({c['causal']}) T={c['T']} "
            f"space={c['space_tau']} coset={c['coset']} | r51={c['r51']:.6f}@{c['ang51']:.1f}deg "
            f"r52={c['r52']:.6f}@{c['ang52']:.1f}deg rv4={c['rv4']:.6f} | tick=({c['tick_kind']}, Q={c['tick_charge']}, gen={c['tick_gen_raw']}) "
            f"| old=({c['old_kind']}, gen={c['old_gen']})"
        )

    out_text = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_text)
    print(out_text, end="")


if __name__ == "__main__":
    main()
