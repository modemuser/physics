#!/usr/bin/env python3
"""Design Structure Matrix (DSM) and import-cycle guard for src/python/physics/ (run 2795).

Builds the square module -> module import matrix (and setting -> module read matrix when `read_graph.json` is
available), partitions it via Tarjan strongly connected components and ASAP longest-path banding, and lists every
import cycle. Any new unlisted cycle fails `test_se_dsm.py`.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/dsm.py
"""
from __future__ import annotations

import argparse
import ast
from collections import defaultdict
import importlib.util
import json
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
TOOLS_DIR = ROOT / "tools"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "dsm.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "dsm.md"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"

# Every non-trivial SCC currently in src/python/physics/ with its reason (struck off when broken).
KNOWN_CYCLES: dict[tuple[str, ...], str] = {
    (
        "physics.observer.particles.a_third_of_colour",
        "physics.observer.particles.all_mirrors",
        "physics.observer.particles.body_matrix",
        "physics.observer.particles.borrowed_phase",
        "physics.observer.particles.by_the_clocks",
        "physics.observer.particles.charge_turn",
        "physics.observer.particles.colour_shield",
        "physics.observer.particles.day_of_sixty",
        "physics.observer.particles.each_way_half",
        "physics.observer.particles.fewer_put_ins",
        "physics.observer.particles.fewest_turns",
        "physics.observer.particles.flipping_step",
        "physics.observer.particles.four_clocks",
        "physics.observer.particles.four_polygons",
        "physics.observer.particles.half_mirror",
        "physics.observer.particles.higgs_mirror",
        "physics.observer.particles.hub_ticks",
        "physics.observer.particles.keeps_hand",
        "physics.observer.particles.least_moved",
        "physics.observer.particles.mass_in_ticks",
        "physics.observer.particles.massless",
        "physics.observer.particles.mirror_both_ways",
        "physics.observer.particles.mirror_order",
        "physics.observer.particles.neutral_mass",
        "physics.observer.particles.neutral_triangle",
        "physics.observer.particles.neutrino_mirror",
        "physics.observer.particles.one_dictionary",
        "physics.observer.particles.one_exchange",
        "physics.observer.particles.one_formula",
        "physics.observer.particles.one_plane",
        "physics.observer.particles.one_spin",
        "physics.observer.particles.one_vacuum",
        "physics.observer.particles.only_turns",
        "physics.observer.particles.own_halves",
        "physics.observer.particles.pairs_of_ticks",
        "physics.observer.particles.quark_and_its_gluon",
        "physics.observer.particles.row_of_brackets",
        "physics.observer.particles.shift_order",
        "physics.observer.particles.split_and_join",
        "physics.observer.particles.still_turns",
        "physics.observer.particles.swap_count",
        "physics.observer.particles.tetrahedron",
        "physics.observer.particles.there_and_back",
        "physics.observer.particles.three_on_the_middle",
        "physics.observer.particles.three_places",
        "physics.observer.particles.tick_brackets",
        "physics.observer.particles.ticks_and_charges",
        "physics.observer.particles.ticks_on_the_coil",
        "physics.observer.particles.two_in_one_go",
        "physics.observer.particles.two_loops",
        "physics.observer.particles.whole_body",
    ):
        "the modules of the mass formula (runs 2884 to 2970): one_formula lazily imports the parts it is made of, and the "
        "parts lazily import one_formula, massless and all_mirrors to be held against it",
    (
        "physics.observer.particles.boost_of_the_wheel",
        "physics.observer.particles.charge_part",
        "physics.observer.particles.nearer_way",
        "physics.observer.particles.one_rule_two_loops",
        "physics.observer.particles.part_of_a_whole",
        "physics.observer.particles.steady_and_turning",
    ):
        "the wheel's boost and its two loops (runs 2964 to 2967): boost_of_the_wheel and nearer_way lazily import the "
        "rule that is built on them",
    ("physics.math.e8", "physics.math.kind"):
        "math.kind imports math.e8 at top level; math.e8 lazily imports math.kind inside helper functions",
    ("physics.modem.projection.reading_point", "physics.modem.translation.unification"):
        "unification imports reading_point at top level; reading_point lazily imports unification.unification_hinge",
    (
        "physics.observer.dictionary",
        "physics.observer.dictionary.numbers",
        "physics.observer.nuclei.force.day_product",
        "physics.observer.nuclei.seesaws",
        "physics.observer.nuclei.slots",
        "physics.observer.nuclei.spin_isospin",
    ):
        "the dictionary's numbers lazily import seesaws and spin_isospin (a body's roots, a nucleus's machine output) "
        "while seesaws, slots and day_product import the dictionary for names and hour_pair; the dictionary's names "
        "are in no cycle: they import only the mathematics",
    (
        "physics.observer.atoms.on_the_net",
        "physics.observer.atoms.recoil",
        "physics.observer.atoms.walkers.feynman_kac",
        "physics.observer.quantum.thread",
    ):
        "feynman_kac <-> thread <-> on_the_net top-level cycle via thread/potential helpers; recoil lazily imported by on_the_net",
    ("physics.observer.atoms.many_electron", "physics.observer.atoms.spin_orbit"):
        "both modules lazily import each other inside solver/audit functions",
    ("physics.observer.atoms.lamb", "physics.observer.atoms.lamb_orders"):
        "both modules lazily import each other inside order-comparison helpers",
    ("physics.observer.matter.thermo.ions", "physics.observer.matter.thermo.superconductivity"):
        "ions imports superconductivity at top level; superconductivity lazily imports ions inside helper",
    ("physics.observer.spacetime.echoes", "physics.observer.spacetime.spinning"):
        "spinning imports echoes at top level; echoes lazily imports spinning inside helper",
}


def _load_fuzz_ledger() -> Any:
    spec = importlib.util.spec_from_file_location("tools_fuzz_ledger_dsm", TOOLS_DIR / "fuzz_ledger.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _tarjan_sccs(nodes: list[str], adj: dict[str, list[str]]) -> list[list[str]]:
    """Return SCCs in reverse topological order (dependencies first)."""
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index_counter
        indices[v] = lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            scc: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.append(w)
                if w == v:
                    break
            sccs.append(sorted(scc))

    for v in sorted(nodes):
        if v not in indices:
            strongconnect(v)
    return sccs


def partition_dsm(
    adj: dict[str, list[str]],
    side_rank: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Partition directed dependency graph into Tarjan SCCs and ASAP topological bands."""
    nodes = sorted(set(adj.keys()) | {w for ws in adj.values() for w in ws})
    sccs = _tarjan_sccs(nodes, adj)
    scc_of: dict[str, int] = {}
    for sid, comp in enumerate(sccs):
        for n in comp:
            scc_of[n] = sid

    dag_deps: dict[int, set[int]] = {i: set() for i in range(len(sccs))}
    for u in nodes:
        su = scc_of[u]
        for v in adj.get(u, ()):
            sv = scc_of[v]
            if su != sv:
                dag_deps[su].add(sv)

    # ASAP band = 0 if no external SCC deps, else 1 + max(band(dep))
    band_of_scc: dict[int, int] = {}

    def get_band(sid: int) -> int:
        if sid in band_of_scc:
            return band_of_scc[sid]
        deps = dag_deps[sid]
        b = 0 if not deps else 1 + max(get_band(d) for d in deps)
        band_of_scc[sid] = b
        return b

    for sid in range(len(sccs)):
        get_band(sid)

    ranks = side_rank or {}
    ordered_sccs = sorted(
        range(len(sccs)),
        key=lambda sid: (
            band_of_scc[sid],
            min(ranks.get(n, 99) for n in sccs[sid]),
            sccs[sid][0],
        ),
    )

    order: list[str] = []
    node_band: dict[str, int] = {}
    blocks: list[dict[str, Any]] = []
    for sid in ordered_sccs:
        b = band_of_scc[sid]
        comp = sccs[sid]
        order.extend(comp)
        for n in comp:
            node_band[n] = b
        blocks.append({"band": b, "size": len(comp), "modules": comp})

    pos = {m: i for i, m in enumerate(order)}
    lower_edges: list[tuple[str, str]] = []
    upper_edges: list[tuple[str, str]] = []
    for u in order:
        for v in sorted(set(adj.get(u, ()))):
            if u == v:
                continue
            if pos[v] < pos[u]:
                lower_edges.append((u, v))
            else:
                upper_edges.append((u, v))

    cycles = [comp for comp in (sccs[sid] for sid in ordered_sccs) if len(comp) > 1]
    return {
        "order": order,
        "node_band": node_band,
        "blocks": blocks,
        "cycles": cycles,
        "n_lower_triangular": len(lower_edges),
        "n_upper_triangular": len(upper_edges),
        "upper_triangular_edges": [{"from": u, "to": v} for u, v in upper_edges],
    }


def compute_live() -> dict[str, Any]:
    t0 = time.perf_counter()
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import sides

    fl = _load_fuzz_ledger()
    mods = sides.modules()
    all_mods = set(mods)

    full_adj: dict[str, list[str]] = {}
    top_adj: dict[str, list[str]] = {}
    for m, p in sorted(mods.items()):
        full_adj[m] = sorted(r for r in sides.reads(p) if r in all_mods and r != m)
        tree = ast.parse(Path(p).read_text(encoding="utf-8"))
        tdeps: set[str] = set()
        for node in fl._iter_module_import_nodes(tree, include_nested=False):
            if isinstance(node, ast.Import):
                for a in node.names:
                    if a.name in all_mods and a.name != m:
                        tdeps.add(a.name)
            elif isinstance(node, ast.ImportFrom) and node.module and node.module.startswith("physics"):
                for a in node.names:
                    cand = f"{node.module}.{a.name}"
                    if cand in all_mods and cand != m:
                        tdeps.add(cand)
                    elif node.module in all_mods and node.module != m:
                        tdeps.add(node.module)
        top_adj[m] = sorted(tdeps)

    side_order = {
        "bus": 0,
        "settings": 1,
        "math": 2,
        "machine": 3,
        "modem": 4,
        "space-time": 5,
        "dictionary": 6,
        "observer": 7,
        "universe": 8,
        "application": 9,
    }
    side_rank = {m: side_order.get(sides.side(m), 99) for m in mods}
    dsm_res = partition_dsm(full_adj, side_rank=side_rank)
    top_dsm = partition_dsm(top_adj, side_rank=side_rank)

    # Annotate cycle edges as top_level vs lazy
    cycle_rows: list[dict[str, Any]] = []
    for comp in dsm_res["cycles"]:
        cset = set(comp)
        edges_detail: list[dict[str, str]] = []
        for u in comp:
            for v in full_adj[u]:
                if v in cset:
                    edges_detail.append({
                        "from": u,
                        "to": v,
                        "kind": "top_level" if v in top_adj[u] else "lazy",
                    })
        cycle_rows.append({
            "modules": comp,
            "size": len(comp),
            "reason": KNOWN_CYCLES.get(tuple(comp), ""),
            "edges": edges_detail,
        })

    # Setting -> module matrix from read_graph.json (if available)
    setting_matrix: dict[str, list[str]] = {}
    if READ_GRAPH_JSON.is_file():
        rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
        setting_matrix = {
            s: sorted(ms) for s, ms in rg.get("setting_to_modules", {}).items() if ms
        }

    bands_summary: dict[int, int] = defaultdict(int)
    for b in dsm_res["node_band"].values():
        bands_summary[b] += 1

    return {
        "version": 1,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "n_modules": len(mods),
        "n_sccs": len(dsm_res["blocks"]),
        "n_cycles": len(cycle_rows),
        "n_top_level_cycles": len(top_dsm["cycles"]),
        "top_level_cycles": top_dsm["cycles"],
        "n_lower_triangular": dsm_res["n_lower_triangular"],
        "n_upper_triangular": dsm_res["n_upper_triangular"],
        "bands_histogram": {str(k): bands_summary[k] for k in sorted(bands_summary)},
        "order": dsm_res["order"],
        "node_band": dsm_res["node_band"],
        "node_side": {m: sides.side(m) for m in dsm_res["order"]},
        "blocks": dsm_res["blocks"],
        "cycles": cycle_rows,
        "upper_triangular_edges": dsm_res["upper_triangular_edges"],
        "setting_to_modules": setting_matrix,
        "n_setting_module_edges": sum(len(v) for v in setting_matrix.values()),
    }


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")

    lines = [
        "# Design Structure Matrix (`sims/run2795/dsm.json`)",
        "",
        f"- **Modules**: {data['n_modules']} in {data['n_sccs']} SCCs across {len(data['bands_histogram'])} topological bands",
        f"- **Edges**: {data['n_lower_triangular']} lower-triangular (DAG), {data['n_upper_triangular']} upper-triangular (all inside cycles)",
        f"- **Import cycles (full AST)**: {data['n_cycles']} ({data['n_top_level_cycles']} remaining under top-level-only imports)",
        f"- **Setting -> module edges**: {data['n_setting_module_edges']} across {len(data['setting_to_modules'])} settings",
        f"- **Band histogram**: {data['bands_histogram']}",
        "",
        "## Import Cycles (Strongly Connected Components of Size > 1)",
        "",
    ]
    for idx, c in enumerate(data["cycles"], 1):
        lines.append(f"### Cycle {idx} (size {c['size']})")
        lines.append(f"- **Modules**: {', '.join(f'`{m}`' for m in c['modules'])}")
        lines.append(f"- **Reason**: {c['reason'] or '(UNLISTED)'}")
        for e in c["edges"]:
            lines.append(f"  - `[{e['kind']}]` `{e['from']}` -> `{e['to']}`")
        lines.append("")

    out_md.write_text("\n".join(lines), encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compute banded Design Structure Matrix for physics package.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    args = ap.parse_args(argv)
    data = compute_live()
    write_outputs(data, args.out, args.out.with_suffix(".md"))
    print(
        f"DSM done in {data['elapsed_seconds']}s: {data['n_modules']} modules, "
        f"{data['n_cycles']} cycles ({data['n_top_level_cycles']} top-level), "
        f"{data['n_upper_triangular']} upper-triangular marks.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
