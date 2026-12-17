#!/usr/bin/env python3
"""Stratified pairwise covering array over load-bearing settings pruned by the read graph (run 2795).

Replaces run 2785's hand-picked 80 overlapping pairs with a read-graph-pruned pairwise covering array over all
load-bearing settings' alternatives (skipping pairs that share no traced physics test module), executed in two
stages within a wall-clock budget:
  Stage 1: Execute covering-array rows (Tier 1 non-hub rows first, then Tier 2 hub rows), measuring row-level
           epistasis residuals and mark interactions; 2-setting cells resolve immediately, while >2-setting cells
           with nonzero residual or mark interactions queue their pairs for Stage 2.
  Stage 2: Exact 2-way pairwise localization on flagged modules, prioritizing pairs NOT in run 2785's 80.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/covering_array.py --design-only
    PYTHONPATH=src/python .venv/bin/python tools/covering_array.py --workers 8 --max-seconds 10800
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
TOOLS_DIR = ROOT / "tools"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"
RUN2785_JSON = ROOT / "sims" / "run2785" / "ledger_fuzz.json"
INC_FUZZ_JSON = ROOT / "sims" / "run2795" / "ledger_fuzz_incremental.json"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "covering_array.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "covering_array.md"

DELTA_MIN = 0.01
EPS_MIN = 0.01
HUB_SETTINGS: set[str] = {"tick_element", "reflection_order"}


def _load_fuzz_ledger() -> Any:
    spec = importlib.util.spec_from_file_location("tools_fuzz_ledger_ca", TOOLS_DIR / "fuzz_ledger.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _greedy_tier_rows(
    tier_name: str,
    req_pairs: list[tuple[str, str, str, str]],
    alts_by_setting: dict[str, list[str]],
    setting_mods: dict[str, set[str]],
    max_per_module: int = 6,
) -> list[dict[str, Any]]:
    """Build greedy pairwise covering rows for one tier while capping active settings per module."""
    uncovered: set[tuple[str, str, str, str]] = set(req_pairs)
    pair_shared_cnt: dict[tuple[str, str], int] = {}
    adj_vals: dict[tuple[str, str], set[tuple[str, str]]] = defaultdict(set)
    for s1, a1, s2, a2 in req_pairs:
        adj_vals[(s1, a1)].add((s2, a2))
        adj_vals[(s2, a2)].add((s1, a1))
        if (s1, s2) not in pair_shared_cnt:
            pair_shared_cnt[(s1, s2)] = len(setting_mods[s1] & setting_mods[s2])

    val_deg: Counter[tuple[str, str]] = Counter()
    for s1, a1, s2, a2 in uncovered:
        val_deg[(s1, a1)] += 1
        val_deg[(s2, a2)] += 1

    tier_settings = sorted({s for p in req_pairs for s in (p[0], p[2])})
    rows: list[dict[str, Any]] = []
    while uncovered:
        seed = max(
            uncovered,
            key=lambda p: (
                val_deg[(p[0], p[1])] + val_deg[(p[2], p[3])],
                pair_shared_cnt[(p[0], p[2])],
                p,
            ),
        )
        s1, a1, s2, a2 = seed
        assigns: dict[str, str] = {s1: a1, s2: a2}
        mod_load: Counter[str] = Counter()
        for m in setting_mods[s1]:
            mod_load[m] += 1
        for m in setting_mods[s2]:
            mod_load[m] += 1

        # Greedily add other settings in this tier that cover uncovered pairs without exceeding max_per_module
        while True:
            best_choice: tuple[int, int, str, str] | None = None
            for s in tier_settings:
                if s in assigns:
                    continue
                s_mods = setting_mods[s]
                # Enforce cap on modules already touched by another setting in this row
                if any(mod_load[m] >= max_per_module for m in s_mods if mod_load[m] > 0):
                    continue
                for a in alts_by_setting[s]:
                    gain = 0
                    for ks, ka in assigns.items():
                        p = (s, a, ks, ka) if s < ks else (ks, ka, s, a)
                        if p in uncovered:
                            gain += 1
                    if gain > 0:
                        cand = (gain, -len(s_mods), s, a)
                        if best_choice is None or cand > best_choice:
                            best_choice = cand
            if best_choice is None:
                break
            _, _, bs, ba = best_choice
            assigns[bs] = ba
            for m in setting_mods[bs]:
                mod_load[m] += 1

        newly_covered: list[tuple[str, str, str, str]] = []
        keys = sorted(assigns)
        row_mods: set[str] = set()
        for i, k1 in enumerate(keys):
            for k2 in keys[i + 1:]:
                p = (k1, assigns[k1], k2, assigns[k2])
                if p in uncovered:
                    uncovered.remove(p)
                    val_deg[(k1, assigns[k1])] -= 1
                    val_deg[(k2, assigns[k2])] -= 1
                    newly_covered.append(p)
                    row_mods.update(setting_mods[k1] & setting_mods[k2])

        rows.append({
            "tier": tier_name,
            "assignments": dict(sorted(assigns.items())),
            "covered_pairs": [list(p) for p in newly_covered],
            "modules": sorted(row_mods),
        })
    return rows


def build_covering_array(
    alts_by_setting: dict[str, list[str]],
    setting_mods: dict[str, set[str]],
    *,
    hub_settings: set[str] | None = None,
    max_per_module: int = 6,
) -> dict[str, Any]:
    """Construct a stratified greedy pairwise covering array over connected (setting, alt) pairs."""
    hubs = HUB_SETTINGS if hub_settings is None else hub_settings
    settings = sorted(alts_by_setting)
    total_possible_setting_pairs = len(settings) * (len(settings) - 1) // 2

    connected_setting_pairs = 0
    tier1_pairs: list[tuple[str, str, str, str]] = []
    tier2_pairs: list[tuple[str, str, str, str]] = []
    for i, s1 in enumerate(settings):
        for s2 in settings[i + 1:]:
            shared = setting_mods.get(s1, set()) & setting_mods.get(s2, set())
            if not shared:
                continue
            connected_setting_pairs += 1
            target = tier2_pairs if (s1 in hubs or s2 in hubs) else tier1_pairs
            for a1 in alts_by_setting[s1]:
                for a2 in alts_by_setting[s2]:
                    target.append((s1, a1, s2, a2))

    all_req = tier1_pairs + tier2_pairs
    rows_t1 = _greedy_tier_rows("tier1_non_hub", tier1_pairs, alts_by_setting, setting_mods, max_per_module=max_per_module)
    rows_t2 = _greedy_tier_rows("tier2_hub", tier2_pairs, alts_by_setting, setting_mods, max_per_module=max_per_module)
    rows = rows_t1 + rows_t2
    for idx, r in enumerate(rows, 1):
        r["row_id"] = idx

    covered_check: set[tuple[str, str, str, str]] = set()
    for r in rows:
        for p in r["covered_pairs"]:
            covered_check.add((p[0], p[1], p[2], p[3]))
    cov = len(covered_check) / max(1, len(all_req))

    return {
        "n_settings": len(settings),
        "total_possible_setting_pairs": total_possible_setting_pairs,
        "connected_setting_pairs": connected_setting_pairs,
        "pruned_disconnected_share": round(1.0 - connected_setting_pairs / max(1, total_possible_setting_pairs), 4),
        "required_value_pairs": [list(p) for p in all_req],
        "n_required_value_pairs": len(all_req),
        "n_tier1_value_pairs": len(tier1_pairs),
        "n_tier2_value_pairs": len(tier2_pairs),
        "n_rows": len(rows),
        "n_tier1_rows": len(rows_t1),
        "n_tier2_rows": len(rows_t2),
        "design_coverage": round(cov, 6),
        "total_row_module_jobs": sum(len(r["modules"]) for r in rows),
        "rows": rows,
    }


def compute_pair_interaction(
    mod_name: str,
    base_mod: dict[str, Any],
    s1_mod: dict[str, Any],
    s2_mod: dict[str, Any],
    both_mod: dict[str, Any],
) -> dict[str, Any]:
    """Compute exact 2-way epistasis eps = Delta(s1,s2) - Delta(s1) - Delta(s2) and mark interactions."""
    fl = _load_fuzz_ledger()
    c1 = fl._compare_module(base_mod, s1_mod, mod_name)
    c2 = fl._compare_module(base_mod, s2_mod, mod_name)
    cb = fl._compare_module(base_mod, both_mod, mod_name)
    return compute_interaction_from_cmp(mod_name, [c1, c2], cb)


def compute_interaction_from_cmp(
    mod_name: str,
    single_cmps: list[dict[str, Any]],
    multi_cmp: dict[str, Any],
) -> dict[str, Any]:
    """Compute epistasis residual & mark interactions from precomputed _compare_module dicts."""
    d_multi = multi_cmp.get("deltas", {})
    all_keys = set(d_multi)
    for sc in single_cmps:
        all_keys.update(sc.get("deltas", {}))
    eps_map: dict[str, float] = {}
    for k in all_keys:
        sum_s = sum(float(sc.get("deltas", {}).get(k, 0.0)) for sc in single_cmps)
        e_val = float(d_multi.get(k, 0.0)) - sum_s
        if abs(e_val) >= EPS_MIN:
            eps_map[k] = round(e_val, 6)

    s_red: set[str] = set()
    s_rch: set[str] = set()
    for sc in single_cmps:
        s_red.update(x.split(" (")[0] for x in sc.get("red", ()))
        s_rch.update(sc.get("reached", ()))
    m_red = {x.split(" (")[0] for x in multi_cmp.get("red", ())}
    m_rch = set(multi_cmp.get("reached", ()))

    mark_inter: list[str] = []
    for t in sorted(s_red - m_red):
        mark_inter.append(f"rescued: {t}")
    for t in sorted(m_red - s_red):
        mark_inter.append(f"synergy_red: {t}")
    for t in sorted(m_rch - s_rch):
        mark_inter.append(f"synergy_reached: {t}")

    max_eps = max((abs(v) for v in eps_map.values()), default=0.0)
    return {
        "max_abs_epistasis": round(max_eps, 6),
        "n_nonzero_eps": len(eps_map),
        "top_epistasis": dict(sorted(eps_map.items(), key=lambda kv: -abs(kv[1]))[:15]),
        "mark_interactions": mark_inter,
    }


def _atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp_ca_", suffix=".json")
    tmp_path = Path(tmp)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1, sort_keys=False)
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def _load_inputs() -> tuple[dict[str, list[str]], dict[str, set[str]], dict[str, Any], dict[tuple[str, str, str], dict[str, Any]], set[tuple[str, str]]]:
    """Load load-bearing settings, traced physics modules, baseline, single-cell deltas/marks, and run 2785 pairs."""
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    f2785 = json.loads(RUN2785_JSON.read_text(encoding="utf-8"))
    ref_data = json.loads(INC_FUZZ_JSON.read_text(encoding="utf-8")) if INC_FUZZ_JSON.is_file() else f2785

    # Load-bearing settings (including crash-corrected kills if present in ref_data)
    lb_settings = sorted({r["setting"] for r in f2785["singles"] if r.get("red")} | {r["setting"] for r in ref_data["singles"] if r.get("red")})
    alts_by_setting = {
        s: [config.format_setting_value(a) for a in config.DEFAULTS[s].alternatives]
        for s in lb_settings
        if s in config.DEFAULTS and config.DEFAULTS[s].alternatives
    }
    ptests_map = rg.get("setting_to_physics_test_modules", {})
    setting_mods: dict[str, set[str]] = {s: set(ptests_map.get(s, ())) for s in alts_by_setting}
    baseline = ref_data.get("baseline", {})

    # Single-setting per-module comparison lookup (red/reached/deltas)
    single_cmp: dict[tuple[str, str, str], dict[str, Any]] = {}
    if ref_data.get("cells"):
        for ckey, cell in ref_data["cells"].items():
            sn, astr, mod = ckey.split("|", 2)
            single_cmp[(sn, astr, mod)] = {
                "red": cell.get("red", []),
                "reached": cell.get("reached", []),
                "deltas": {k: v for k, v in cell.get("deltas", {}).items() if abs(float(v)) >= DELTA_MIN},
            }
    else:
        for row in ref_data.get("singles", []):
            sn, astr = row["setting"], row["alt_str"]
            by_m_red: dict[str, list[str]] = defaultdict(list)
            by_m_rch: dict[str, list[str]] = defaultdict(list)
            by_m_del: dict[str, dict[str, float]] = defaultdict(dict)
            for r in row.get("red", []):
                by_m_red[r.split("::")[0]].append(r)
            for r in row.get("reached", []):
                by_m_rch[r.split("::")[0]].append(r)
            for k, v in row.get("deltas", {}).items():
                if abs(float(v)) >= DELTA_MIN:
                    by_m_del[k.split("::")[0]][k] = v
            for mod in row.get("per_module", {}):
                single_cmp[(sn, astr, mod)] = {
                    "red": by_m_red.get(mod, []),
                    "reached": by_m_rch.get(mod, []),
                    "deltas": by_m_del.get(mod, {}),
                }

    r2785_pairs: set[tuple[str, str]] = set()
    for p in f2785.get("pairs", []):
        s1, s2 = sorted((p["s1"], p["s2"]))
        r2785_pairs.add((s1, s2))

    return alts_by_setting, setting_mods, baseline, single_cmp, r2785_pairs


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    _atomic_write_json(out_json, data)
    des = data["design"]
    ex = data["execution"]
    eps = data["epistatic_pairs"]
    new_eps = data["new_epistatic_missed_by_run2785"]
    lines = [
        "# Pairwise Covering Array (`sims/run2795/covering_array.json`)",
        "",
        "## 1. Covering Array Design (Pruned by Read Graph)",
        "",
        f"- **Load-bearing settings**: {des['n_settings']} ({des['total_possible_setting_pairs']} total setting pairs)",
        f"- **Connected setting pairs (sharing >=1 physics test module)**: {des['connected_setting_pairs']} ({100 * des['pruned_disconnected_share']:.1f}% pruned as disconnected)",
        f"- **Value pairs required**: {des['n_required_value_pairs']} (Tier 1 non-hub: {des['n_tier1_value_pairs']}, Tier 2 hub: {des['n_tier2_value_pairs']})",
        f"- **Covering-array rows**: {des['n_rows']} (Tier 1: {des['n_tier1_rows']}, Tier 2: {des['n_tier2_rows']}; 100% coverage = {100 * des['design_coverage']:.1f}%)",
        f"- **Total (row, module) jobs in full design**: {des['total_row_module_jobs']}",
        "",
        "## 2. Execution Within Budget",
        "",
        f"- **Rows executed**: {ex['rows_executed']}/{des['n_rows']} ({ex['row_jobs_executed']} row-module jobs)",
        f"- **Stage 2 exact 2-way localizations run**: {ex['stage2_pairs_localized']} ({ex['stage2_jobs_run']} jobs)",
        f"- **Wall clock / CPU**: {ex['wall_seconds']:.1f}s wall / {ex['cpu_seconds']:.1f}s CPU",
        f"- **Epistatic pairs confirmed**: {len(eps)} total, **{len(new_eps)} missed by run 2785's top-80 Jaccard budget**",
        "",
        "## 3. Newly Discovered Epistatic Pairs (Not in Run 2785's 80)",
        "",
        "| Setting 1 | Setting 2 | Module | max|eps| | Mark interactions |",
        "|---|---|---|---:|---|",
    ]
    for p in new_eps[:40]:
        mi = ", ".join(p["mark_interactions"][:3]) or "-"
        lines.append(
            f"| `{p['s1']}={p['a1']}` | `{p['s2']}={p['a2']}` | `{p['module'].removeprefix('physics.tests.')}` | "
            f"{p['max_abs_epistasis']:.4g} | {mi} |"
        )
    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build and run read-graph-pruned pairwise covering array.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel subprocess workers.")
    ap.add_argument("--timeout", type=int, default=180, help="Per-module timeout seconds.")
    ap.add_argument("--max-seconds", type=int, default=7200, help="Total wall-clock budget in seconds.")
    ap.add_argument("--design-only", action="store_true", help="Build design and print stats only.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    fl = _load_fuzz_ledger()
    alts_by_setting, setting_mods, baseline, single_cmp, r2785_pairs = _load_inputs()
    design = build_covering_array(alts_by_setting, setting_mods, max_per_module=6)

    if args.design_only:
        print(
            f"Covering array design: {design['n_settings']} settings, "
            f"{design['connected_setting_pairs']}/{design['total_possible_setting_pairs']} connected pairs "
            f"({100 * design['pruned_disconnected_share']:.1f}% pruned), "
            f"{design['n_required_value_pairs']} value pairs -> {design['n_rows']} rows "
            f"({design['total_row_module_jobs']} jobs, coverage={design['design_coverage']})",
            flush=True,
        )
        return 0

    # Resumable state
    if args.out.is_file():
        state = json.loads(args.out.read_text(encoding="utf-8"))
        row_results: dict[str, Any] = state.get("row_results", {})
        stage2_results: dict[str, Any] = state.get("stage2_results", {})
    else:
        row_results = {}
        stage2_results = {}

    deadline = t0 + args.max_seconds
    stage1_budget = t0 + 0.55 * args.max_seconds  # reserve ~45% of budget for Stage 2 2-way localization
    cpu_total = 0.0
    row_jobs_done = 0

    # Stage 1: Execute covering-array rows (Tier 1 first, then Tier 2)
    print(f"Stage 1: {design['n_rows']} covering-array rows ({design['total_row_module_jobs']} jobs), budget {args.max_seconds}s...", flush=True)
    for row in design["rows"]:
        rid = str(row["row_id"])
        if rid in row_results:
            continue
        if time.perf_counter() >= stage1_budget:
            print(f"Stage 1 reached time split at row {rid}/{design['n_rows']}; moving to Stage 2.", flush=True)
            break
        assigns: dict[str, str] = row["assignments"]
        # Group modules that need running with only their active settings
        jobs: list[tuple[str, str, dict[str, str]]] = []
        for m in row["modules"]:
            if m not in baseline:
                continue
            active = {s: a for s, a in assigns.items() if m in setting_mods.get(s, ())}
            if len(active) < 2:
                continue
            pset = ";".join(f"{s}={a}" for s, a in sorted(active.items()))
            jobs.append((m, pset, active))

        mod_outcomes: dict[str, Any] = {}
        if jobs:
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futs = {pool.submit(fl.run_module_subprocess, m, pset, args.timeout): (m, active) for m, pset, active in jobs}
                for fut in as_completed(futs):
                    m, active = futs[fut]
                    res = fut.result()
                    cpu_total += float(res.get("elapsed", 0.0))
                    row_jobs_done += 1
                    cmp_res = fl._compare_module(baseline[m], res, m)
                    s_cmps = [single_cmp.get((s, a, m), {"red": [], "reached": [], "deltas": {}}) for s, a in active.items()]
                    inter = compute_interaction_from_cmp(m, s_cmps, cmp_res)
                    mod_outcomes[m] = {
                        "active": active,
                        "elapsed": res.get("elapsed", 0.0),
                        "rc": res.get("rc", 0),
                        **inter,
                    }
        row_results[rid] = {"tier": row["tier"], "modules": mod_outcomes}
        if int(rid) % 10 == 0 or int(rid) == design["n_rows"]:
            _atomic_write_json(args.out, {"version": 1, "row_results": row_results, "stage2_results": stage2_results})
            print(
                f"  [CA row {rid}/{design['n_rows']}] {row['tier']} ({len(jobs)} mods, elapsed {time.perf_counter() - t0:.1f}s)",
                flush=True,
            )

    # Collect direct 2-setting interactions and Stage 2 candidates from Stage 1
    direct_epistatic: dict[str, dict[str, Any]] = {}
    stage2_cands: dict[str, tuple[float, int, str, str, str, str, str]] = {}
    for row in design["rows"]:
        rid = str(row["row_id"])
        if rid not in row_results:
            continue
        mod_outcomes = row_results[rid]["modules"]
        for m, mo in mod_outcomes.items():
            active: dict[str, str] = mo["active"]
            is_sig = mo["max_abs_epistasis"] >= EPS_MIN or bool(mo["mark_interactions"]) or mo.get("rc", 0) != 0
            if len(active) == 2:
                (s1, a1), (s2, a2) = sorted(active.items())
                pkey = f"{s1}={a1}|{s2}={a2}|{m}"
                if is_sig:
                    direct_epistatic[pkey] = {
                        "s1": s1, "a1": a1, "s2": s2, "a2": a2, "module": m,
                        "source": "covering_row_exact_2way",
                        "max_abs_epistasis": mo["max_abs_epistasis"],
                        "n_nonzero_eps": mo["n_nonzero_eps"],
                        "mark_interactions": mo["mark_interactions"],
                        "in_run2785_80": tuple(sorted((s1, s2))) in r2785_pairs,
                    }
            elif is_sig:
                keys = sorted(active)
                for i, s1 in enumerate(keys):
                    for s2 in keys[i + 1:]:
                        a1, a2 = active[s1], active[s2]
                        pkey = f"{s1}={a1}|{s2}={a2}|{m}"
                        in_old = 1 if tuple(sorted((s1, s2))) in r2785_pairs else 0
                        score = (1 - in_old, 1 if mo["mark_interactions"] else 0, float(mo["max_abs_epistasis"]), -float(mo.get("elapsed", 1.0)))
                        prev_c = stage2_cands.get(pkey)
                        if prev_c is None or (score[2], score[1]) > (prev_c[0], prev_c[1]):
                            stage2_cands[pkey] = (float(mo["max_abs_epistasis"]), 1 if mo["mark_interactions"] else 0, s1, a1, s2, a2, m)

    # Sort Stage 2 candidates: NOT in run 2785 first, then highest signal, then fastest module
    sorted_s2 = sorted(
        stage2_cands.items(),
        key=lambda kv: (
            1 if tuple(sorted((kv[1][2], kv[1][4]))) in r2785_pairs else 0,
            -kv[1][1],
            -kv[1][0],
            float(baseline.get(kv[1][6], {}).get("elapsed", 10.0)),
            kv[0],
        ),
    )

    print(f"Stage 2: {len(sorted_s2)} candidate (pair, module) localizations queued ({len(direct_epistatic)} direct 2-way already exact)...", flush=True)
    todo_s2 = [(pkey, tup) for pkey, tup in sorted_s2 if pkey not in stage2_results]
    batch_size = 16
    s2_jobs_done = 0
    for idx in range(0, len(todo_s2), batch_size):
        if time.perf_counter() >= deadline:
            print(f"Stage 2 hit budget ({args.max_seconds}s) after {s2_jobs_done} localizations.", flush=True)
            break
        chunk = todo_s2[idx:idx + batch_size]
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = {
                pool.submit(fl.run_module_subprocess, tup[6], f"{tup[2]}={tup[3]};{tup[4]}={tup[5]}", args.timeout): (pkey, tup)
                for pkey, tup in chunk
            }
            for fut in as_completed(futs):
                pkey, (_me, _mi, s1, a1, s2, a2, m) = futs[fut]
                res = fut.result()
                cpu_total += float(res.get("elapsed", 0.0))
                s2_jobs_done += 1
                cmp_res = fl._compare_module(baseline[m], res, m)
                c1 = single_cmp.get((s1, a1, m), {"red": [], "reached": [], "deltas": {}})
                c2 = single_cmp.get((s2, a2, m), {"red": [], "reached": [], "deltas": {}})
                inter = compute_interaction_from_cmp(m, [c1, c2], cmp_res)
                stage2_results[pkey] = {
                    "s1": s1, "a1": a1, "s2": s2, "a2": a2, "module": m,
                    "source": "stage2_localized",
                    "in_run2785_80": tuple(sorted((s1, s2))) in r2785_pairs,
                    **inter,
                }
        if (idx // batch_size) % 4 == 0:
            print(f"  [Stage 2 {min(idx + batch_size, len(todo_s2))}/{len(todo_s2)}] elapsed {time.perf_counter() - t0:.1f}s", flush=True)

    # Combine exact epistatic pairs
    epistatic: list[dict[str, Any]] = []
    seen_ep: set[str] = set()
    for pkey, row_e in {**direct_epistatic, **stage2_results}.items():
        if row_e["max_abs_epistasis"] >= EPS_MIN or row_e["mark_interactions"]:
            if pkey not in seen_ep:
                seen_ep.add(pkey)
                epistatic.append(row_e)
    epistatic.sort(key=lambda r: (-r["max_abs_epistasis"], -len(r["mark_interactions"]), r["s1"], r["s2"], r["module"]))
    new_epistatic = [e for e in epistatic if not e["in_run2785_80"]]

    out = {
        "version": 1,
        "design": {k: v for k, v in design.items() if k != "required_value_pairs"},
        "execution": {
            "rows_executed": len(row_results),
            "row_jobs_executed": row_jobs_done,
            "stage2_candidates_queued": len(sorted_s2),
            "stage2_pairs_localized": len(stage2_results),
            "stage2_jobs_run": s2_jobs_done,
            "wall_seconds": round(time.perf_counter() - t0, 2),
            "cpu_seconds": round(cpu_total, 2),
        },
        "row_results": row_results,
        "stage2_results": stage2_results,
        "epistatic_pairs": epistatic,
        "new_epistatic_missed_by_run2785": new_epistatic,
    }
    write_outputs(out, args.out, args.out.with_suffix(".md"))
    print(
        f"Covering array complete in {out['execution']['wall_seconds']:.1f}s: "
        f"{len(row_results)}/{design['n_rows']} rows, {len(stage2_results)} Stage-2 localized, "
        f"{len(epistatic)} epistatic ({len(new_epistatic)} missed by run 2785).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
