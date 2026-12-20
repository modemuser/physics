#!/usr/bin/env python3
"""Robert C. Martin coupling metrics (Ca, Ce, I = Ce/(Ca+Ce)) per module and per side (run 2795).

Computes afferent coupling Ca, efferent coupling Ce, and instability I from:
  1. The package AST import graph (`physics.sides.reads`), both all-imports and physics-only (excluding config/bus/cache).
  2. The traced read graph (`sims/run2795/read_graph.json` `module_to_settings`), treating each config setting
     as an external dependency target alongside imported modules.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/coupling_metrics.py
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "coupling.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "coupling.md"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"

SIDE_ORDER: tuple[str, ...] = (
    "bus",
    "settings",
    "math",
    "machine",
    "modem",
    "space-time",
    "dictionary",
    "observer",
    "universe",
    "application",
)
LADDER: tuple[str, ...] = ("math", "machine", "modem", "space-time", "observer", "universe")


def compute_side_metrics(
    sides_map: dict[str, str],
    edges: set[tuple[str, str]],
    setting_reads: dict[str, set[str]] | None = None,
    ignore_sides: set[str] | None = None,
) -> dict[str, dict[str, dict[str, Any]]]:
    """Compute Martin Ca, Ce, I per side from directed edges (u -> v) and optional setting reads."""
    ignore = ignore_sides or set()
    by_side: dict[str, set[str]] = defaultdict(set)
    for mod, sname in sides_map.items():
        by_side[sname].add(mod)

    out_imp: dict[str, dict[str, Any]] = {}
    out_comb: dict[str, dict[str, Any]] = {}
    for sname in sorted(by_side):
        S = by_side[sname]
        ca_mods = {u for u, v in edges if u not in S and v in S and sides_map.get(u) not in ignore}
        ce_mods = {v for u, v in edges if u in S and v not in S and sides_map.get(v) not in ignore}
        ca, ce = len(ca_mods), len(ce_mods)
        inst = ce / (ca + ce) if (ca + ce) else 0.0
        out_imp[sname] = {
            "n_modules": len(S),
            "Ca": ca,
            "Ce": ce,
            "I": round(inst, 6),
        }
        if setting_reads is not None:
            s_read = {st for m in S for st in setting_reads.get(m, ())}
            ce_comb = ce + len(s_read)
            inst_comb = ce_comb / (ca + ce_comb) if (ca + ce_comb) else 0.0
            out_comb[sname] = {
                "n_modules": len(S),
                "Ca": ca,
                "Ce_modules": ce,
                "Ce_settings": len(s_read),
                "Ce": ce_comb,
                "I": round(inst_comb, 6),
            }
    res: dict[str, dict[str, dict[str, Any]]] = {"imports": out_imp}
    if setting_reads is not None:
        res["combined_with_settings"] = out_comb
    return res


def _load_traced_reads() -> dict[str, set[str]]:
    if not READ_GRAPH_JSON.is_file():
        return {}
    data = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    return {m: set(ss) for m, ss in data.get("module_to_settings", {}).items()}


def compute_live(include_reads: bool = True) -> dict[str, Any]:
    t0 = time.perf_counter()
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import sides

    mods = sides.modules()
    all_mods = set(mods)
    sides_map = {m: sides.side(m) for m in mods}
    edges: set[tuple[str, str]] = set()
    for m, path in mods.items():
        for r in sides.reads(path):
            if r in all_mods and r != m:
                edges.add((m, r))

    traced_reads = _load_traced_reads() if include_reads else {}
    all_imp = compute_side_metrics(sides_map, edges, setting_reads=None)
    phys_imp = compute_side_metrics(
        sides_map, edges, setting_reads=traced_reads if include_reads else None, ignore_sides={"bus", "settings"}
    )

    # Per-module metrics
    in_deg: dict[str, int] = defaultdict(int)
    out_deg: dict[str, int] = defaultdict(int)
    in_phys: dict[str, int] = defaultdict(int)
    out_phys: dict[str, int] = defaultdict(int)
    for u, v in edges:
        out_deg[u] += 1
        in_deg[v] += 1
        if sides_map[u] not in ("bus", "settings") and sides_map[v] not in ("bus", "settings"):
            out_phys[u] += 1
            in_phys[v] += 1

    mod_rows: list[dict[str, Any]] = []
    for m in sorted(mods):
        ca, ce = in_deg[m], out_deg[m]
        inst = ce / (ca + ce) if (ca + ce) else 0.0
        n_set = len(traced_reads.get(m, ()))
        ce_c = ce + n_set
        inst_c = ce_c / (ca + ce_c) if (ca + ce_c) else 0.0
        mod_rows.append({
            "module": m,
            "side": sides_map[m],
            "Ca": ca,
            "Ce": ce,
            "I": round(inst, 6),
            "Ca_phys": in_phys[m],
            "Ce_phys": out_phys[m],
            "Ce_settings": n_set,
            "I_combined": round(inst_c, 6),
        })

    # Check crossings on architectural ladder
    p_imp = phys_imp["imports"]
    crossings: list[dict[str, Any]] = []
    for s1, s2 in zip(LADDER, LADDER[1:]):
        if p_imp[s1]["I"] >= p_imp[s2]["I"]:
            crossings.append({"left": s1, "I_left": p_imp[s1]["I"], "right": s2, "I_right": p_imp[s2]["I"]})

    sides_block: dict[str, Any] = {
        "all_imports": all_imp["imports"],
        "physics_imports": phys_imp["imports"],
    }
    if include_reads:
        sides_block["combined_with_reads"] = phys_imp["combined_with_settings"]

    return {
        "version": 1,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "n_modules": len(mods),
        "n_edges": len(edges),
        "reads_included": bool(traced_reads),
        "sides": sides_block,
        "ladder_crossings": crossings,
        "modules": mod_rows,
        "top_afferent": sorted(mod_rows, key=lambda r: (-r["Ca"], r["module"]))[:15],
        "top_efferent": sorted(mod_rows, key=lambda r: (-r["Ce"], r["module"]))[:15],
    }


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")

    p_imp = data["sides"]["physics_imports"]
    comb = data["sides"].get("combined_with_reads", {})
    lines = [
        "# Coupling Metrics per Side (`sims/run2795/coupling.json`)",
        "",
        f"- **Modules analyzed**: {data['n_modules']}, **import edges**: {data['n_edges']}, **traced setting reads loaded**: {data['reads_included']}",
        f"- **Architectural ladder crossings (`math < machine < modem < space-time < observer < universe`)**: {len(data['ladder_crossings'])}",
        "",
        "## Per-Side Metrics (Physics Imports vs Combined with Traced Settings)",
        "",
        "| Side | Modules | Ca (imp) | Ce (imp) | I (imp) | Ce (settings) | I (combined) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for s in SIDE_ORDER:
        if s not in p_imp:
            continue
        r = p_imp[s]
        c = comb.get(s, {})
        lines.append(
            f"| `{s}` | {r['n_modules']} | {r['Ca']} | {r['Ce']} | {r['I']:.4f} | "
            f"{c.get('Ce_settings', 0)} | {c.get('I', r['I']):.4f} |"
        )

    lines.extend([
        "",
        "## Top 10 Most Afferently Coupled Modules (Highest Ca)",
        "",
        "| Module | Side | Ca | Ce | I | Settings read |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for r in data["top_afferent"][:10]:
        lines.append(f"| `{r['module']}` | `{r['side']}` | {r['Ca']} | {r['Ce']} | {r['I']:.3f} | {r['Ce_settings']} |")

    lines.extend([
        "",
        "## Top 10 Most Efferently Coupled Modules (Highest Ce)",
        "",
        "| Module | Side | Ca | Ce | I | Settings read |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for r in data["top_efferent"][:10]:
        lines.append(f"| `{r['module']}` | `{r['side']}` | {r['Ca']} | {r['Ce']} | {r['I']:.3f} | {r['Ce_settings']} |")

    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compute Robert C. Martin coupling metrics per side and module.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    args = ap.parse_args(argv)
    data = compute_live(include_reads=True)
    write_outputs(data, args.out, args.out.with_suffix(".md"))
    print(f"Coupling metrics done in {data['elapsed_seconds']}s ({data['n_modules']} modules, {data['n_edges']} edges)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
