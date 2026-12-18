#!/usr/bin/env python3
"""Stratified pairwise covering array over load-bearing settings pruned by the read graph (runs 2795 / 2796).

Replaces run 2785's hand-picked 80 overlapping pairs with a read-graph-pruned pairwise covering array over all
load-bearing settings' alternatives (skipping pairs that share no traced physics test module), executed in two
stages within a wall-clock budget:
  Stage 1: Execute covering-array rows (Tier 1 non-hub rows first, then Tier 2 hub rows), measuring row-level
           epistasis residuals and mark interactions; 2-setting cells resolve immediately, while >2-setting cells
           with nonzero residual or mark interactions queue their pairs for Stage 2.
  Stage 2: Exact 2-way pairwise localization on flagged modules, prioritized by:
           (a) cells with a `rescued:` interaction,
           (b) cross-side pairs (`physics.sides` / `mutation_score._setting_primary_side`),
           (c) remaining pairs.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/covering_array.py --design-only
    PYTHONPATH=src/python .venv/bin/python tools/covering_array.py --seed-from sims/run2795/covering_array.json --out sims/run2796/covering_array.json --workers 8 --max-seconds 34200
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, as_completed, wait
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Any, Callable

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


def _load_mutation_score() -> Any:
    spec = importlib.util.spec_from_file_location("tools_mutation_score_ca", TOOLS_DIR / "mutation_score.py")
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
    for s1, _a1, s2, _a2 in req_pairs:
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

        while True:
            best_choice: tuple[int, int, str, str] | None = None
            for s in tier_settings:
                if s in assigns:
                    continue
                s_mods = setting_mods[s]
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
    """Compute epistasis residual & mark interactions from precomputed _compare_module dicts.

    Module-level import/timeout aborts (`<mod>::<module>`) omit individual test results, so a combined
    `<module>` abort masks single-setting test failures rather than rescuing them, and a single `<module>`
    abort whose combined run finishes is never reported as `rescued: <mod>::<module>`.
    """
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

    mod_abort_tag = f"{mod_name}::<module>"
    multi_mod_abort = mod_abort_tag in m_red
    s_red_tests = {t for t in s_red if t != mod_abort_tag}
    m_red_tests = {t for t in m_red if t != mod_abort_tag}

    mark_inter: list[str] = []
    if multi_mod_abort:
        for t in sorted(s_red_tests):
            mark_inter.append(f"masked_by_module_abort: {t}")
        if mod_abort_tag not in s_red:
            mark_inter.append(f"synergy_red: {mod_abort_tag}")
    else:
        for t in sorted(s_red_tests - m_red_tests):
            mark_inter.append(f"rescued: {t}")
        for t in sorted(m_red_tests - s_red_tests):
            mark_inter.append(f"synergy_red: {t}")
        if mod_abort_tag in s_red and not m_red_tests:
            mark_inter.append(f"unmasked_module_abort: {mod_abort_tag}")
    for t in sorted(m_rch - s_rch):
        mark_inter.append(f"synergy_reached: {t}")

    max_eps = max((abs(v) for v in eps_map.values()), default=0.0)
    return {
        "max_abs_epistasis": round(max_eps, 6),
        "n_nonzero_eps": len(eps_map),
        "top_epistasis": dict(sorted(eps_map.items(), key=lambda kv: -abs(kv[1]))[:15]),
        "mark_interactions": mark_inter,
        "multi_red": sorted(m_red),
    }


def classify_pair(
    s1: str,
    s2: str,
    settings_meta: dict[str, dict[str, Any]],
    setting_side: dict[str, str],
) -> dict[str, Any]:
    """Classify a setting pair as both_numerics, one_family (prefix or primary module), and across_sides vs same_side."""
    k1 = settings_meta.get(s1, {}).get("kind", "")
    k2 = settings_meta.get(s2, {}).get("kind", "")
    both_numerics = (k1 == "numerics" and k2 == "numerics")

    p1 = s1.split("_", 1)[0] if "_" in s1 else ""
    p2 = s2.split("_", 1)[0] if "_" in s2 else ""
    same_prefix = bool(p1 and p1 == p2)

    u1 = settings_meta.get(s1, {}).get("used_by", ())
    u2 = settings_meta.get(s2, {}).get("used_by", ())
    mod1 = u1[0].rsplit(".", 1)[0] if u1 and "." in u1[0] else ""
    mod2 = u2[0].rsplit(".", 1)[0] if u2 and "." in u2[0] else ""
    same_primary_module = bool(mod1 and mod1 == mod2)
    one_family = same_prefix or same_primary_module

    side1 = setting_side.get(s1, "application")
    side2 = setting_side.get(s2, "application")
    across_sides = (side1 != side2)

    tags: list[str] = []
    if both_numerics:
        tags.append("both_numerics")
    if one_family:
        tags.append("one_family")
    tags.append("across_sides" if across_sides else "same_side")

    return {
        "kind1": k1,
        "kind2": k2,
        "side1": side1,
        "side2": side2,
        "both_numerics": both_numerics,
        "one_family": one_family,
        "family_reason": ("prefix:" + p1 if same_prefix else ("module:" + mod1 if same_primary_module else "")),
        "across_sides": across_sides,
        "tags": tags,
    }


def rank_stage2_candidates(
    stage2_cands: dict[str, dict[str, Any]],
    setting_side: dict[str, str],
    r2785_pairs: set[tuple[str, str]],
    baseline: dict[str, Any],
) -> list[tuple[str, dict[str, Any]]]:
    """Order Stage-2 candidates: (a) rescued interactions, (b) cross-side pairs, (c) remaining pairs."""
    def sort_key(kv: tuple[str, dict[str, Any]]) -> tuple[Any, ...]:
        pkey, info = kv
        s1, s2, mod = info["s1"], info["s2"], info["module"]
        has_rescue = bool(info.get("has_rescue"))
        across = setting_side.get(s1, "") != setting_side.get(s2, "")
        bucket = 0 if has_rescue else (1 if across else 2)
        pair_key = (s1, s2) if s1 <= s2 else (s2, s1)
        return (
            bucket,
            -int(bool(info.get("rescue_single_match"))),
            1 if pair_key in r2785_pairs else 0,
            -int(bool(info.get("has_mark"))),
            -float(info.get("max_abs_epistasis", 0.0)),
            float(baseline.get(mod, {}).get("elapsed", 10.0)),
            pkey,
        )

    return sorted(stage2_cands.items(), key=sort_key)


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


def _load_inputs() -> tuple[
    dict[str, list[str]],
    dict[str, set[str]],
    dict[str, Any],
    dict[tuple[str, str, str], dict[str, Any]],
    set[tuple[str, str]],
    dict[str, dict[str, Any]],
    dict[str, str],
]:
    """Load load-bearing settings, traced physics modules, baseline, single-cell deltas/marks, run 2785 pairs, meta, and sides."""
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    f2785 = json.loads(RUN2785_JSON.read_text(encoding="utf-8"))
    ref_data = json.loads(INC_FUZZ_JSON.read_text(encoding="utf-8")) if INC_FUZZ_JSON.is_file() else f2785

    lb_settings = sorted(
        {r["setting"] for r in f2785["singles"] if r.get("red")}
        | {r["setting"] for r in ref_data["singles"] if r.get("red")}
    )
    alts_by_setting = {
        s: [config.format_setting_value(a) for a in config.DEFAULTS[s].alternatives]
        for s in lb_settings
        if s in config.DEFAULTS and config.DEFAULTS[s].alternatives
    }
    ptests_map = rg.get("setting_to_physics_test_modules", {})
    setting_mods: dict[str, set[str]] = {s: set(ptests_map.get(s, ())) for s in alts_by_setting}
    baseline = ref_data.get("baseline", {})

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

    settings_meta: dict[str, dict[str, Any]] = {}
    for m in ref_data.get("settings", []):
        settings_meta[m["setting"]] = {"kind": m.get("kind", ""), "used_by": m.get("used_by", [])}
    for s in alts_by_setting:
        if s not in settings_meta and s in config.DEFAULTS:
            settings_meta[s] = {"kind": config.DEFAULTS[s].kind, "used_by": list(config.DEFAULTS[s].used_by)}

    ms = _load_mutation_score()
    s_to_mods = rg.get("setting_to_modules", {})
    setting_side: dict[str, str] = {
        s: ms._setting_primary_side(s, settings_meta.get(s, {}).get("used_by", []), s_to_mods.get(s, []))
        for s in alts_by_setting
    }

    return alts_by_setting, setting_mods, baseline, single_cmp, r2785_pairs, settings_meta, setting_side


def _collect_stage2_and_direct(
    design: dict[str, Any],
    row_results: dict[str, Any],
    single_cmp: dict[tuple[str, str, str], dict[str, Any]],
) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    direct_epistatic: dict[str, dict[str, Any]] = {}
    stage2_cands: dict[str, dict[str, Any]] = {}
    for row in design["rows"]:
        rid = str(row["row_id"])
        if rid not in row_results:
            continue
        mod_outcomes = row_results[rid].get("modules", {})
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
                        **({"multi_red": mo["multi_red"]} if "multi_red" in mo else {}),
                    }
            elif is_sig:
                rescued_tests = {
                    mi.split(": ", 1)[1]
                    for mi in mo["mark_interactions"]
                    if mi.startswith("rescued: ")
                }
                has_rescue = 1 if rescued_tests else 0
                has_mark = 1 if mo["mark_interactions"] else 0
                keys = sorted(active)
                for i, s1 in enumerate(keys):
                    for s2 in keys[i + 1:]:
                        a1, a2 = active[s1], active[s2]
                        pkey = f"{s1}={a1}|{s2}={a2}|{m}"
                        single_match = 0
                        if rescued_tests:
                            r1 = {x.split(" (")[0] for x in single_cmp.get((s1, a1, m), {}).get("red", ())}
                            r2 = {x.split(" (")[0] for x in single_cmp.get((s2, a2, m), {}).get("red", ())}
                            if (r1 | r2) & rescued_tests:
                                single_match = 1
                        prev_c = stage2_cands.get(pkey)
                        cur_rank = (has_rescue, single_match, float(mo["max_abs_epistasis"]), has_mark)
                        if prev_c is None:
                            stage2_cands[pkey] = {
                                "s1": s1, "a1": a1, "s2": s2, "a2": a2, "module": m,
                                "max_abs_epistasis": float(mo["max_abs_epistasis"]),
                                "has_mark": has_mark,
                                "has_rescue": has_rescue,
                                "rescue_single_match": single_match,
                            }
                        else:
                            prev_rank = (
                                prev_c["has_rescue"],
                                prev_c["rescue_single_match"],
                                prev_c["max_abs_epistasis"],
                                prev_c["has_mark"],
                            )
                            if cur_rank > prev_rank:
                                prev_c["has_rescue"] = max(prev_c["has_rescue"], has_rescue)
                                prev_c["rescue_single_match"] = max(prev_c["rescue_single_match"], single_match)
                                prev_c["has_mark"] = max(prev_c["has_mark"], has_mark)
                                prev_c["max_abs_epistasis"] = max(prev_c["max_abs_epistasis"], float(mo["max_abs_epistasis"]))
    return direct_epistatic, stage2_cands


def _count_rescues_so_far(
    direct_epistatic: dict[str, dict[str, Any]],
    stage2_results: dict[str, Any],
) -> tuple[int, int]:
    ep = 0
    resc = 0
    seen: set[str] = set()
    for pkey, row_e in {**direct_epistatic, **stage2_results}.items():
        if pkey in seen:
            continue
        seen.add(pkey)
        mi = row_e.get("mark_interactions", ())
        if row_e.get("max_abs_epistasis", 0.0) >= EPS_MIN or mi:
            ep += 1
        if any(x.startswith("rescued: ") for x in mi):
            resc += 1
    return ep, resc


def _summarize_results(
    design: dict[str, Any],
    row_results: dict[str, Any],
    stage2_results: dict[str, Any],
    direct_epistatic: dict[str, dict[str, Any]],
    sorted_s2: list[tuple[str, dict[str, Any]]],
    single_cmp: dict[tuple[str, str, str], dict[str, Any]],
    r2785_pairs: set[tuple[str, str]],
    settings_meta: dict[str, dict[str, Any]],
    setting_side: dict[str, str],
    row_jobs_done: int,
    s2_jobs_done: int,
    wall_seconds: float,
    cpu_seconds: float,
    audit: dict[str, Any] | None = None,
) -> dict[str, Any]:
    fl = _load_fuzz_ledger()
    del fl  # ensure importable if needed
    epistatic: list[dict[str, Any]] = []
    seen_ep: set[str] = set()
    for pkey, row_e in {**direct_epistatic, **stage2_results}.items():
        if row_e["max_abs_epistasis"] >= EPS_MIN or row_e["mark_interactions"]:
            if pkey not in seen_ep:
                seen_ep.add(pkey)
                s1, s2 = row_e["s1"], row_e["s2"]
                pair_sorted = tuple(sorted((s1, s2)))
                cls = classify_pair(s1, s2, settings_meta, setting_side)
                entry = {
                    **row_e,
                    "in_run2785_80": pair_sorted in r2785_pairs,
                    "classification": cls,
                }
                epistatic.append(entry)
    epistatic.sort(key=lambda r: (-r["max_abs_epistasis"], -len(r["mark_interactions"]), r["s1"], r["s2"], r["module"]))
    new_epistatic = [e for e in epistatic if not e["in_run2785_80"]]

    rescues_list: list[dict[str, Any]] = []
    by_pair: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    by_tag_tests: Counter[str] = Counter()
    by_tag_pairs: dict[str, set[tuple[str, str]]] = defaultdict(set)
    for e in epistatic:
        rtests = [m.split(": ", 1)[1] for m in e["mark_interactions"] if m.startswith("rescued: ")]
        if not rtests:
            continue
        s1, a1, s2, a2, mod = e["s1"], e["a1"], e["s2"], e["a2"], e["module"]
        r1 = {x.split(" (")[0] for x in single_cmp.get((s1, a1, mod), {}).get("red", ())}
        r2 = {x.split(" (")[0] for x in single_cmp.get((s2, a2, mod), {}).get("red", ())}
        one_only = sum(1 for t in rtests if (t in r1) + (t in r2) == 1)
        both_red = sum(1 for t in rtests if (t in r1) + (t in r2) == 2)
        rec = {
            "s1": s1, "a1": a1, "s2": s2, "a2": a2, "module": mod,
            "max_abs_epistasis": e["max_abs_epistasis"],
            "rescued_tests": rtests,
            "n_rescued_tests": len(rtests),
            "one_red_alone": one_only,
            "both_red_alone": both_red,
            "classification": e["classification"],
        }
        rescues_list.append(rec)
        pk = tuple(sorted((s1, s2)))
        by_pair[pk].append(rec)
        for tag in e["classification"]["tags"]:
            by_tag_tests[tag] += len(rtests)
            by_tag_pairs[tag].add(pk)

    q_buckets = Counter()
    done_buckets = Counter()
    for pkey, info in sorted_s2:
        s1, s2 = info["s1"], info["s2"]
        b = "a_rescued" if info.get("has_rescue") else ("b_cross_side" if setting_side.get(s1, "") != setting_side.get(s2, "") else "c_rest")
        q_buckets[b] += 1
        if pkey in stage2_results:
            done_buckets[b] += 1

    return {
        "version": 2,
        "design": {k: v for k, v in design.items() if k != "required_value_pairs"},
        "execution": {
            "rows_executed": len(row_results),
            "row_jobs_executed": row_jobs_done,
            "stage2_candidates_queued": len(sorted_s2),
            "stage2_pairs_localized": len(stage2_results),
            "stage2_jobs_run": s2_jobs_done,
            "stage2_priority_counts": {"queued": dict(q_buckets), "localized": dict(done_buckets)},
            "wall_seconds": round(wall_seconds, 2),
            "cpu_seconds": round(cpu_seconds, 2),
        },
        "run2795_rescue_audit": audit or {},
        "rescues_summary": {
            "total_rescue_cells": len(rescues_list),
            "total_rescued_tests": sum(r["n_rescued_tests"] for r in rescues_list),
            "distinct_setting_pairs": len(by_pair),
            "by_tag_rescued_tests": dict(by_tag_tests),
            "by_tag_distinct_pairs": {k: len(v) for k, v in by_tag_pairs.items()},
        },
        "rescues": rescues_list,
        "row_results": row_results,
        "stage2_results": stage2_results,
        "epistatic_pairs": epistatic,
        "new_epistatic_missed_by_run2785": new_epistatic,
    }


def execute_covering_array(
    *,
    design: dict[str, Any],
    setting_mods: dict[str, set[str]],
    baseline: dict[str, Any],
    single_cmp: dict[tuple[str, str, str], dict[str, Any]],
    r2785_pairs: set[tuple[str, str]],
    settings_meta: dict[str, dict[str, Any]],
    setting_side: dict[str, str],
    out_path: Path,
    runner: Callable[[str, str, int], dict[str, Any]] | None = None,
    workers: int = 8,
    timeout: int = 180,
    max_seconds: int = 34200,
    seed_path: Path | None = None,
    stage1_all: bool = True,
    reverify_module_aborts: bool = True,
) -> dict[str, Any]:
    """Execute or resume covering array Stage 1 and prioritized Stage 2 with atomic checkpoints."""
    t0 = time.perf_counter()
    fl = _load_fuzz_ledger()
    run_fn = fl.run_module_subprocess if runner is None else runner

    loaded_from_seed = False
    if out_path.is_file():
        state = json.loads(out_path.read_text(encoding="utf-8"))
    elif seed_path is not None and seed_path.is_file():
        state = json.loads(seed_path.read_text(encoding="utf-8"))
        loaded_from_seed = True
    else:
        state = {}

    row_results: dict[str, Any] = dict(state.get("row_results", {}))
    stage2_results: dict[str, Any] = dict(state.get("stage2_results", {}))

    deadline = t0 + max_seconds
    stage1_budget = deadline if stage1_all else (t0 + 0.55 * max_seconds)
    cpu_total = 0.0
    row_jobs_done = 0
    s2_jobs_done = 0

    # Re-verify carried-over run-2795 rescue entries that lacked multi_red and touched a <module> abort
    audit: dict[str, Any] = dict(state.get("run2795_rescue_audit", {}))
    if reverify_module_aborts and (loaded_from_seed or not audit):
        reverify_items: list[tuple[str, str, str, str, str, str, str | None]] = []
        for pkey, s2 in stage2_results.items():
            mi = s2.get("mark_interactions", ())
            if "multi_red" in s2 or not any(x.startswith("rescued: ") for x in mi):
                continue
            s1, a1, s2n, a2, m = s2["s1"], s2["a1"], s2["s2"], s2["a2"], s2["module"]
            r1 = {x.split(" (")[0] for x in single_cmp.get((s1, a1, m), {}).get("red", ())}
            r2 = {x.split(" (")[0] for x in single_cmp.get((s2n, a2, m), {}).get("red", ())}
            mod_tag = f"{m}::<module>"
            if mod_tag in r1 or mod_tag in r2 or any(x == f"rescued: {mod_tag}" for x in mi):
                reverify_items.append(("s2", pkey, s1, a1, s2n, a2, m))
        for rid, rv in row_results.items():
            for m, mo in rv.get("modules", {}).items():
                mi = mo.get("mark_interactions", ())
                active = mo.get("active", {})
                if len(active) != 2 or "multi_red" in mo or not any(x.startswith("rescued: ") for x in mi):
                    continue
                (s1, a1), (s2n, a2) = sorted(active.items())
                r1 = {x.split(" (")[0] for x in single_cmp.get((s1, a1, m), {}).get("red", ())}
                r2 = {x.split(" (")[0] for x in single_cmp.get((s2n, a2, m), {}).get("red", ())}
                mod_tag = f"{m}::<module>"
                if mod_tag in r1 or mod_tag in r2 or any(x == f"rescued: {mod_tag}" for x in mi):
                    reverify_items.append(("row", rid, s1, a1, s2n, a2, m))

        if reverify_items:
            confirmed = 0
            reclassified = 0
            details: list[dict[str, Any]] = []
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futs = {
                    pool.submit(run_fn, m, f"{s1}={a1};{s2n}={a2}", timeout): (kind, key, s1, a1, s2n, a2, m)
                    for kind, key, s1, a1, s2n, a2, m in reverify_items
                    if m is not None
                }
                for fut in as_completed(futs):
                    kind, key, s1, a1, s2n, a2, m = futs[fut]
                    res = fut.result()
                    cpu_total += float(res.get("elapsed", 0.0))
                    cmp_res = fl._compare_module(baseline[m], res, m)
                    c1 = single_cmp.get((s1, a1, m), {"red": [], "reached": [], "deltas": {}})
                    c2 = single_cmp.get((s2n, a2, m), {"red": [], "reached": [], "deltas": {}})
                    inter = compute_interaction_from_cmp(m, [c1, c2], cmp_res)
                    pair_sorted = tuple(sorted((s1, s2n)))
                    if any(x.startswith("rescued: ") for x in inter["mark_interactions"]):
                        confirmed += 1
                        verdict = "confirmed"
                    else:
                        reclassified += 1
                        verdict = "reclassified_module_abort"
                    details.append({"key": key, "s1": s1, "a1": a1, "s2": s2n, "a2": a2, "module": m, "verdict": verdict, "marks": inter["mark_interactions"]})
                    if kind == "s2":
                        stage2_results[key] = {
                            "s1": s1, "a1": a1, "s2": s2n, "a2": a2, "module": m,
                            "source": "stage2_localized",
                            "in_run2785_80": pair_sorted in r2785_pairs,
                            **inter,
                        }
                    else:
                        row_results[key]["modules"][m] = {
                            "active": {s1: a1, s2n: a2},
                            "elapsed": res.get("elapsed", 0.0),
                            "rc": res.get("rc", 0),
                            **inter,
                        }
            audit = {
                "reverified_count": len(details),
                "confirmed_genuine": confirmed,
                "reclassified_as_module_abort": reclassified,
                "details": details,
            }
            print(f"Re-verified {len(details)} carried-over <module>-abort rescues: {confirmed} confirmed, {reclassified} reclassified.", flush=True)

    # Stage 1: Determine exact missing (row, module) jobs across all rows
    row_pending: dict[str, int] = {}
    missing_jobs: list[tuple[str, str, str, str, dict[str, str]]] = []
    for row in design["rows"]:
        rid = str(row["row_id"])
        existing_mods = row_results.get(rid, {}).get("modules", {})
        assigns: dict[str, str] = row["assignments"]
        row_jobs: list[tuple[str, str, dict[str, str]]] = []
        for m in row["modules"]:
            if m not in baseline:
                continue
            active = {s: a for s, a in assigns.items() if m in setting_mods.get(s, ())}
            if len(active) < 2:
                continue
            prev_mo = existing_mods.get(m)
            if prev_mo is not None and prev_mo.get("active") == active:
                continue
            pset = ";".join(f"{s}={a}" for s, a in sorted(active.items()))
            row_jobs.append((m, pset, active))
        if rid not in row_results:
            row_results[rid] = {"tier": row["tier"], "modules": dict(existing_mods)}
        row_pending[rid] = len(row_jobs)
        # Longest baseline modules first within each row to avoid tail stalls
        row_jobs.sort(key=lambda j: (-float(baseline.get(j[0], {}).get("elapsed", 10.0)), j[0]))
        for m, pset, active in row_jobs:
            missing_jobs.append((rid, row["tier"], m, pset, active))

    rows_already_done = sum(1 for c in row_pending.values() if c == 0)
    total_missing = len(missing_jobs)
    print(
        f"Stage 1: {rows_already_done}/{design['n_rows']} rows already complete; "
        f"{total_missing} (row, module) jobs remaining (budget {max_seconds}s)...",
        flush=True,
    )

    if missing_jobs and time.perf_counter() < stage1_budget:
        max_inflight = max(workers * 4, 16)
        job_idx = 0
        inflight: dict[Any, tuple[str, str, dict[str, str]]] = {}
        rows_completed_since_ckpt = 0
        s1_t0 = time.perf_counter()
        total_est_cpu = sum(float(baseline.get(j[2], {}).get("elapsed", 10.0)) for j in missing_jobs)
        done_est_cpu = 0.0

        with ThreadPoolExecutor(max_workers=workers) as pool:
            while (job_idx < total_missing and time.perf_counter() < stage1_budget) or inflight:
                while job_idx < total_missing and len(inflight) < max_inflight and time.perf_counter() < stage1_budget:
                    rid, _tier, m, pset, active = missing_jobs[job_idx]
                    job_idx += 1
                    fut = pool.submit(run_fn, m, pset, timeout)
                    inflight[fut] = (rid, m, active)
                if not inflight:
                    break
                done_futs, _ = wait(inflight.keys(), return_when=FIRST_COMPLETED)
                for fut in done_futs:
                    rid, m, active = inflight.pop(fut)
                    res = fut.result()
                    cpu_total += float(res.get("elapsed", 0.0))
                    done_est_cpu += float(baseline.get(m, {}).get("elapsed", 10.0))
                    row_jobs_done += 1
                    cmp_res = fl._compare_module(baseline[m], res, m)
                    s_cmps = [single_cmp.get((s, a, m), {"red": [], "reached": [], "deltas": {}}) for s, a in active.items()]
                    inter = compute_interaction_from_cmp(m, s_cmps, cmp_res)
                    row_results[rid]["modules"][m] = {
                        "active": active,
                        "elapsed": res.get("elapsed", 0.0),
                        "rc": res.get("rc", 0),
                        **inter,
                    }
                    row_pending[rid] -= 1
                    if row_pending[rid] == 0:
                        rows_completed_since_ckpt += 1
                        done_rows = sum(1 for c in row_pending.values() if c == 0)
                        if rows_completed_since_ckpt >= 5 or done_rows == design["n_rows"]:
                            rows_completed_since_ckpt = 0
                            _atomic_write_json(
                                out_path,
                                {"version": 2, "row_results": row_results, "stage2_results": stage2_results, "run2795_rescue_audit": audit},
                            )
                            de, _ = _collect_stage2_and_direct(design, row_results, single_cmp)
                            ep_n, resc_n = _count_rescues_so_far(de, stage2_results)
                            elapsed_s1 = max(0.01, time.perf_counter() - s1_t0)
                            eta_s = (elapsed_s1 * (total_est_cpu - done_est_cpu) / max(1e-6, done_est_cpu)) if done_est_cpu > 0 else 0.0
                            print(
                                f"  [Stage 1 rows {done_rows}/{design['n_rows']}] jobs={row_jobs_done}/{total_missing} "
                                f"direct_ep={ep_n} rescues={resc_n} elapsed={time.perf_counter() - t0:.1f}s est_s1_left={eta_s:.0f}s",
                                flush=True,
                            )
        _atomic_write_json(
            out_path,
            {"version": 2, "row_results": row_results, "stage2_results": stage2_results, "run2795_rescue_audit": audit},
        )

    # Remove incomplete rows? Keep only completed rows or all executed modules; count completed rows in execution stats.
    completed_row_results = {
        rid: rv for rid, rv in row_results.items()
        if row_pending.get(rid, 0) == 0
    }

    direct_epistatic, stage2_cands = _collect_stage2_and_direct(design, completed_row_results, single_cmp)
    sorted_s2 = rank_stage2_candidates(stage2_cands, setting_side, r2785_pairs, baseline)
    todo_s2 = [
        (pkey, info) for pkey, info in sorted_s2
        if pkey not in stage2_results and pkey not in direct_epistatic
    ]

    q_counts = Counter(
        "a_rescued" if info.get("has_rescue") else ("b_cross_side" if setting_side.get(info["s1"], "") != setting_side.get(info["s2"], "") else "c_rest")
        for _, info in sorted_s2
    )
    print(
        f"Stage 2: {len(sorted_s2)} queued (a_rescued={q_counts['a_rescued']}, b_cross_side={q_counts['b_cross_side']}, "
        f"c_rest={q_counts['c_rest']}); {len(todo_s2)} remaining to localize...",
        flush=True,
    )

    batch_size = 16
    if todo_s2 and time.perf_counter() < deadline:
        s2_t0 = time.perf_counter()
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for idx in range(0, len(todo_s2), batch_size):
                if time.perf_counter() >= deadline:
                    print(f"Stage 2 hit budget ({max_seconds}s) after {s2_jobs_done} localizations.", flush=True)
                    break
                chunk = todo_s2[idx:idx + batch_size]
                futs = {
                    pool.submit(run_fn, info["module"], f"{info['s1']}={info['a1']};{info['s2']}={info['a2']}", timeout): (pkey, info)
                    for pkey, info in chunk
                }
                for fut in as_completed(futs):
                    pkey, info = futs[fut]
                    res = fut.result()
                    cpu_total += float(res.get("elapsed", 0.0))
                    s2_jobs_done += 1
                    s1, a1, s2n, a2, m = info["s1"], info["a1"], info["s2"], info["a2"], info["module"]
                    cmp_res = fl._compare_module(baseline[m], res, m)
                    c1 = single_cmp.get((s1, a1, m), {"red": [], "reached": [], "deltas": {}})
                    c2 = single_cmp.get((s2n, a2, m), {"red": [], "reached": [], "deltas": {}})
                    inter = compute_interaction_from_cmp(m, [c1, c2], cmp_res)
                    pair_sorted = tuple(sorted((s1, s2n)))
                    stage2_results[pkey] = {
                        "s1": s1, "a1": a1, "s2": s2n, "a2": a2, "module": m,
                        "source": "stage2_localized",
                        "in_run2785_80": pair_sorted in r2785_pairs,
                        **inter,
                    }
                _atomic_write_json(
                    out_path,
                    {"version": 2, "row_results": row_results, "stage2_results": stage2_results, "run2795_rescue_audit": audit},
                )
                if (idx // batch_size) % 4 == 0 or (idx + batch_size) >= len(todo_s2):
                    ep_n, resc_n = _count_rescues_so_far(direct_epistatic, stage2_results)
                    el_s2 = max(0.01, time.perf_counter() - s2_t0)
                    rem_s2 = len(todo_s2) - s2_jobs_done
                    eta_s2 = el_s2 * rem_s2 / max(1, s2_jobs_done)
                    print(
                        f"  [Stage 2 {min(idx + batch_size, len(todo_s2))}/{len(todo_s2)}] "
                        f"epistatic={ep_n} rescues={resc_n} elapsed={time.perf_counter() - t0:.1f}s "
                        f"budget_left={max(0.0, deadline - time.perf_counter()):.0f}s est_s2_left={eta_s2:.0f}s",
                        flush=True,
                    )

    out = _summarize_results(
        design=design,
        row_results=completed_row_results,
        stage2_results=stage2_results,
        direct_epistatic=direct_epistatic,
        sorted_s2=sorted_s2,
        single_cmp=single_cmp,
        r2785_pairs=r2785_pairs,
        settings_meta=settings_meta,
        setting_side=setting_side,
        row_jobs_done=row_jobs_done,
        s2_jobs_done=s2_jobs_done,
        wall_seconds=time.perf_counter() - t0,
        cpu_seconds=cpu_total,
        audit=audit,
    )
    write_outputs(out, out_path, out_path.with_suffix(".md"))
    return out


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    _atomic_write_json(out_json, data)
    des = data["design"]
    ex = data["execution"]
    eps = data["epistatic_pairs"]
    new_eps = data["new_epistatic_missed_by_run2785"]
    rs = data.get("rescues_summary", {})
    rescues = data.get("rescues", [])
    rel_json = out_json.relative_to(ROOT) if out_json.is_relative_to(ROOT) else out_json

    lines = [
        f"# Pairwise Covering Array (`{rel_json}`)",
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
        f"- **Rows executed**: {ex['rows_executed']}/{des['n_rows']} ({ex['row_jobs_executed']} new row-module jobs this run)",
        f"- **Stage 2 exact 2-way localizations run**: {ex['stage2_pairs_localized']} / {ex.get('stage2_candidates_queued', 0)} queued ({ex['stage2_jobs_run']} new jobs this run)",
        f"- **Stage 2 priority breakdown**: queued={ex.get('stage2_priority_counts', {}).get('queued', {})}, localized={ex.get('stage2_priority_counts', {}).get('localized', {})}",
        f"- **Wall clock / CPU**: {ex['wall_seconds']:.1f}s wall / {ex['cpu_seconds']:.1f}s CPU",
        f"- **Epistatic pairs confirmed**: {len(eps)} total, **{len(new_eps)} missed by run 2785's top-80 Jaccard budget**",
        f"- **Rescues confirmed**: {rs.get('total_rescued_tests', 0)} test rescues across {rs.get('total_rescue_cells', 0)} (pair, alt, module) cells and {rs.get('distinct_setting_pairs', 0)} distinct setting pairs",
        f"- **Rescues by kind (distinct pairs / rescued tests)**: {rs.get('by_tag_distinct_pairs', {})} / {rs.get('by_tag_rescued_tests', {})}",
        "",
        "## 3. Rescuing Pairs",
        "",
        "| Setting 1 | Setting 2 | Module | Kind | max|eps| | Rescued test(s) |",
        "|---|---|---|---|---:|---|",
    ]
    for r in rescues:
        tags = ", ".join(r["classification"]["tags"])
        tests_str = ", ".join(t.removeprefix("physics.tests.") for t in r["rescued_tests"][:6])
        if len(r["rescued_tests"]) > 6:
            tests_str += f" (+{len(r['rescued_tests']) - 6} more)"
        lines.append(
            f"| `{r['s1']}={r['a1']}` | `{r['s2']}={r['a2']}` | `{r['module'].removeprefix('physics.tests.')}` | "
            f"{tags} | {r['max_abs_epistasis']:.4g} | {tests_str} |"
        )

    lines.extend([
        "",
        "## 4. Top Epistatic Pairs (Missed by Run 2785's 80)",
        "",
        "| Setting 1 | Setting 2 | Module | Kind | max|eps| | Mark interactions |",
        "|---|---|---|---|---:|---|",
    ])
    for p in new_eps[:80]:
        mi = ", ".join(p["mark_interactions"][:3]) or "-"
        tags = ", ".join(p.get("classification", {}).get("tags", ()))
        lines.append(
            f"| `{p['s1']}={p['a1']}` | `{p['s2']}={p['a2']}` | `{p['module'].removeprefix('physics.tests.')}` | "
            f"{tags} | {p['max_abs_epistasis']:.4g} | {mi} |"
        )
    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build and run read-graph-pruned pairwise covering array.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel subprocess workers.")
    ap.add_argument("--timeout", type=int, default=180, help="Per-module timeout seconds.")
    ap.add_argument("--max-seconds", type=int, default=7200, help="Total wall-clock budget in seconds.")
    ap.add_argument("--design-only", action="store_true", help="Build design and print stats only.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    ap.add_argument("--seed-from", type=Path, default=None, help="Existing covering_array.json to carry over completed jobs from when --out does not exist yet.")
    ap.add_argument("--stage1-all", dest="stage1_all", action="store_true", default=True, help="Run all Stage-1 rows before Stage 2 (within --max-seconds).")
    ap.add_argument("--no-stage1-all", dest="stage1_all", action="store_false", help="Cap Stage 1 at 55%% of --max-seconds.")
    args = ap.parse_args(argv)

    alts_by_setting, setting_mods, baseline, single_cmp, r2785_pairs, settings_meta, setting_side = _load_inputs()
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

    out = execute_covering_array(
        design=design,
        setting_mods=setting_mods,
        baseline=baseline,
        single_cmp=single_cmp,
        r2785_pairs=r2785_pairs,
        settings_meta=settings_meta,
        setting_side=setting_side,
        out_path=args.out,
        workers=args.workers,
        timeout=args.timeout,
        max_seconds=args.max_seconds,
        seed_path=args.seed_from,
        stage1_all=args.stage1_all,
    )
    ex = out["execution"]
    rs = out["rescues_summary"]
    print(
        f"Covering array complete in {ex['wall_seconds']:.1f}s: "
        f"{ex['rows_executed']}/{design['n_rows']} rows, {ex['stage2_pairs_localized']} Stage-2 localized, "
        f"{len(out['epistatic_pairs'])} epistatic ({len(out['new_epistatic_missed_by_run2785'])} missed by run 2785), "
        f"{rs['total_rescued_tests']} rescued tests across {rs['distinct_setting_pairs']} pairs.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
