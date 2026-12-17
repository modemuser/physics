#!/usr/bin/env python3
"""Test impact analysis for tools/fuzz_ledger.py across clean/math-pure and recent commits (run 2795).

1. Benchmarks incremental cell invalidation across the last 20 non-merge commits touching `src/python/physics/`.
2. Runs incremental `tools/fuzz_ledger.py --incremental --read-graph sims/run2795/read_graph.json
   --prev-json sims/run2785/ledger_fuzz.json --prev-rev d8138867` into `sims/run2795/ledger_fuzz_incremental.json`.
3. Compares the incremental fuzz table against `sims/run2785/ledger_fuzz.json` across `clean/math-pure`
   test renames/splits (`tests/math/* -> tests/{math,machine,modem,observer}/*`), checking for zero
   unexpected behavioural regressions.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/impact_analysis.py --workers 8
    PYTHONPATH=src/python .venv/bin/python tools/impact_analysis.py --analyze-only
"""
from __future__ import annotations

import argparse
import ast
from collections import defaultdict
import importlib.util
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
PKG_DIR = SRC_PYTHON / "physics"
TOOLS_DIR = ROOT / "tools"
RUN2785_JSON = ROOT / "sims" / "run2785" / "ledger_fuzz.json"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"
INC_FUZZ_JSON = ROOT / "sims" / "run2795" / "ledger_fuzz_incremental.json"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "impact_math_pure.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "impact_math_pure.md"

RUN2785_BASE = "62388bc2"
CLEAN_MATH_PARENT = "d8138867"
CLEAN_MATH_COMMIT = "fc6630a1"


def _load(path: Path, name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _test_fns_at_rev(rev: str) -> dict[str, set[str]]:
    """Return {test_module: set_of_test_fn_names} at git revision `rev`."""
    listed = subprocess.check_output(
        ["git", "-C", str(ROOT), "ls-tree", "-r", "--name-only", rev, "src/python/physics/tests"],
        text=True,
        encoding="utf-8",
    ).splitlines()
    py_paths = [p for p in listed if p.endswith(".py") and Path(p).name.startswith("test_")]
    if not py_paths:
        return {}
    spec_in = "".join(f"{rev}:{p}\n" for p in py_paths).encode("utf-8")
    raw = subprocess.run(
        ["git", "-C", str(ROOT), "cat-file", "--batch"],
        input=spec_in,
        capture_output=True,
        check=True,
    ).stdout
    tt = _load(TOOLS_DIR / "touched_tests.py", "tools_tt_ia")
    out: dict[str, set[str]] = {}
    pos = 0
    for p in py_paths:
        nl = raw.find(b"\n", pos)
        parts = raw[pos:nl].decode("utf-8", errors="replace").split()
        pos = nl + 1
        size = int(parts[2])
        blob = raw[pos:pos + size]
        pos += size + 1
        mod = tt._path_to_module(Path(p[len("src/python/physics/"):]))
        try:
            tree = ast.parse(blob.decode("utf-8", errors="ignore"))
        except SyntaxError:
            continue
        out[mod] = {
            n.name for n in tree.body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test_")
        }
    return out


def benchmark_recent_commits(n_commits: int = 20) -> dict[str, Any]:
    """Compute incremental cell invalidation across the last N non-merge commits touching physics/."""
    fl = _load(TOOLS_DIR / "fuzz_ledger.py", "tools_fl_bench")
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import config

    reach, _all_mods, _excl = fl.compute_static_reach()
    rg_mod_settings = {m: set(ss) for m, ss in rg.get("test_module_to_settings", {}).items()}
    bulk_mods = set(rg.get("bulk_scan_modules", ())) | {"physics.tests.test_cache"}

    # Build current pruned cell spec list: (setting, alt_str, mod)
    pruned_specs: list[tuple[str, str, str]] = []
    static_total = 0
    for s in config.DEFAULTS.values():
        if s.kind not in fl.FUZZABLE_KINDS:
            continue
        umods = reach[s.name]["union"]
        pmods = fl.modules_for_setting_with_read_graph(s.name, umods, rg)
        for alt in s.alternatives:
            astr = config.format_setting_value(alt)
            static_total += len(umods)
            for m in pmods:
                pruned_specs.append((s.name, astr, m))

    commits_raw = subprocess.check_output(
        ["git", "-C", str(ROOT), "log", "--no-merges", f"-n{n_commits}", "--format=%H %s", "--", "src/python/physics/"],
        text=True,
        encoding="utf-8",
    ).splitlines()

    rows: list[dict[str, Any]] = []
    for line in commits_raw:
        sha, _, subj = line.partition(" ")
        parents = subprocess.check_output(
            ["git", "-C", str(ROOT), "rev-list", "--parents", "-n", "1", sha],
            text=True,
        ).split()
        if len(parents) < 2:
            continue
        par = parents[1]
        fwd_a, bytes_a, cfg_a = fl._git_snapshot(par)
        fwd_b, bytes_b, cfg_b = fl._git_snapshot(sha)

        def _reads(m: str) -> set[str]:
            return {"*"} if (m in bulk_mods or m not in rg_mod_settings) else rg_mod_settings[m]

        # Compare module hashes first; only recompute cell_hash when module/setting could differ
        changed_cells = 0
        # Pre-check setting block changes
        _, blocks_a = cfg_a
        _, blocks_b = cfg_b
        changed_settings = {k for k in set(blocks_a) | set(blocks_b) if blocks_a.get(k) != blocks_b.get(k)}
        scaffold_changed = cfg_a[0] != cfg_b[0]

        mod_same: dict[str, bool] = {}
        for m in {m for _, _, m in pruned_specs}:
            if scaffold_changed or (_reads(m) & changed_settings) or ("*" in _reads(m) and changed_settings):
                mod_same[m] = False
            else:
                ha = fl.module_hash(m, fwd_a, _reads(m), bytes_a, cfg_a)
                hb = fl.module_hash(m, fwd_b, _reads(m), bytes_b, cfg_b)
                mod_same[m] = (ha == hb)

        for sn, _astr, m in pruned_specs:
            if not mod_same[m] or sn in changed_settings:
                changed_cells += 1

        pct_pruned = 100.0 * changed_cells / max(1, len(pruned_specs))
        pct_static = 100.0 * changed_cells / max(1, static_total)
        rows.append({
            "commit": sha[:8],
            "subject": subj[:80],
            "pruned_total": len(pruned_specs),
            "invalidated_cells": changed_cells,
            "pct_of_pruned": round(pct_pruned, 2),
            "pct_of_static": round(pct_static, 2),
        })

    non_root_pcts = [r["pct_of_pruned"] for r in rows if r["commit"] != CLEAN_MATH_COMMIT[:8]]
    return {
        "n_commits": len(rows),
        "static_union_cells": static_total,
        "pruned_cells": len(pruned_specs),
        "median_pct_pruned_non_cleanup": round(statistics.median(non_root_pcts), 2) if non_root_pcts else 0.0,
        "mean_pct_pruned_non_cleanup": round(statistics.mean(non_root_pcts), 2) if non_root_pcts else 0.0,
        "commits": rows,
    }


def compare_tables(old_path: Path, new_path: Path) -> dict[str, Any]:
    """Compare run 2785 singles table against incremental post-cleanup table across renamed/split math tests."""
    old_data = json.loads(old_path.read_text(encoding="utf-8"))
    new_data = json.loads(new_path.read_text(encoding="utf-8"))
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))

    r2785_fns = _test_fns_at_rev(RUN2785_BASE)
    old_fns = _test_fns_at_rev(CLEAN_MATH_PARENT)
    cur_fns = _test_fns_at_rev("HEAD")
    fn_to_cur_ids: dict[str, list[str]] = defaultdict(list)
    for mod, fns in cur_fns.items():
        for fn in fns:
            fn_to_cur_ids[fn].append(f"{mod}::{fn}")

    old_all_fn_names = {fn for fns in old_fns.values() for fn in fns}
    new_only_tests: set[str] = set()
    for mod, fns in cur_fns.items():
        for fn in fns:
            if fn not in old_all_fn_names:
                new_only_tests.add(f"{mod}::{fn}")

    split_mod_map = {
        "physics.tests.math.e8.test_icosian": {
            "physics.tests.machine.test_icosian_machine",
            "physics.tests.modem.test_icosian_modem",
        },
        "physics.tests.math.kind.test_particles": {
            "physics.tests.modem.test_particles_modem",
            "physics.tests.observer.particles.test_particles_observer",
        },
    }

    old_rows = {(r["setting"], r["alt_str"]): r for r in old_data.get("singles", [])}
    new_rows = {(r["setting"], r["alt_str"]): r for r in new_data.get("singles", [])}

    exact_matches = 0
    renamed_matches = 0
    pruned_old_only = 0
    crash_fixes = 0
    post_cleanup_new = 0
    post_run2785_pre_cleanup_new = 0
    missed_by_r2785_static = 0
    dynamic_pkg_scan_pre_cleanup = 0
    unexpected_regressions: list[dict[str, str]] = []
    missing_from_new: list[dict[str, str]] = []

    for key, nrow in sorted(new_rows.items()):
        sname, astr = key
        orow = old_rows.get(key)
        if orow is None:
            continue

        old_pm = orow.get("per_module", {})
        o_red = {x.split(" (")[0] for x in orow.get("red", [])}
        o_red_clean = {f"{x.partition('::')[0]}::{x.partition('::')[2].rstrip(':')}" for x in o_red}
        o_other_crash = {
            f"{x.split(' (')[0].partition('::')[0]}::{x.split(' (')[0].partition('::')[2].rstrip(':')}"
            for x in orow.get("other_marks", [])
            if "-> None)" in x
        }
        o_rch = set(orow.get("reached", []))

        n_red = {x.split(" (")[0] for x in nrow.get("red", [])}
        n_red_clean = {f"{x.partition('::')[0]}::{x.partition('::')[2].rstrip(':')}" for x in n_red}
        n_rch = set(nrow.get("reached", []))

        # Map old red tests to current test IDs
        o_red_expanded = set(o_red_clean)
        for tid in o_red_clean:
            mod, _, fn = tid.partition("::")
            for cand in fn_to_cur_ids.get(fn, ()):
                o_red_expanded.add(cand)
            if fn == "<module>" and mod in split_mod_map:
                for sm in split_mod_map[mod]:
                    o_red_expanded.add(f"{sm}::<module>")

        o_rch_expanded = set(o_rch)
        for tid in o_rch:
            _, _, fn = tid.partition("::")
            for cand in fn_to_cur_ids.get(fn, ()):
                o_rch_expanded.add(cand)

        # Check new red entries against old
        for tid in sorted(n_red_clean):
            mod, _, fn = tid.partition("::")
            if tid in o_red_clean:
                exact_matches += 1
            elif tid in o_red_expanded or (mod in {sm for v in split_mod_map.values() for sm in v} and any(
                orig_m in {x.partition("::")[0] for x in o_red_clean}
                for orig_m, sms in split_mod_map.items() if mod in sms
            )):
                renamed_matches += 1
            elif tid in o_other_crash:
                crash_fixes += 1
            elif tid in new_only_tests or mod not in old_fns or fn not in old_fns.get(mod, set()):
                post_cleanup_new += 1
            elif mod not in r2785_fns or fn not in r2785_fns.get(mod, set()):
                # Added between run 2785 base (62388bc2) and clean/math-pure parent (d8138867)
                post_run2785_pre_cleanup_new += 1
            elif (
                mod == "physics.tests.observer.spacetime.test_freeze"
                and sname == "tick_element"
                and fn in {"test_no_way_round_the_stop", "test_nothing_is_evaluated_beyond_the_stop"}
            ):
                # test_freeze uses pkgutil.iter_modules over spacetime.*; run 2791 added reheating.py
                # before d8138867, which fails import in modem.screen.raster under tick_element="eight reflections".
                dynamic_pkg_scan_pre_cleanup += 1
            elif mod not in old_pm:
                # Existing 62388bc2 test missed by run 2785 static union, caught via traced read graph
                missed_by_r2785_static += 1
            else:
                unexpected_regressions.append({"setting": sname, "alt": astr, "kind": "red", "test": tid})

        for tid in sorted(n_rch):
            mod, _, fn = tid.partition("::")
            if tid in o_rch:
                exact_matches += 1
            elif tid in o_rch_expanded:
                renamed_matches += 1
            elif fn not in old_fns.get(mod, set()):
                post_cleanup_new += 1
            elif fn not in r2785_fns.get(mod, set()):
                post_run2785_pre_cleanup_new += 1
            elif mod not in old_pm:
                missed_by_r2785_static += 1
            else:
                unexpected_regressions.append({"setting": sname, "alt": astr, "kind": "reached", "test": tid})

        # Check old red entries no longer in new (expect only read-graph-pruned non-reading modules or run-2785 timeouts)
        n_mods_run = set(nrow.get("per_module", {}).keys())
        for tid in sorted(o_red_clean):
            mod, _, fn = tid.partition("::")
            if tid in n_red_clean:
                continue
            cands = fn_to_cur_ids.get(fn, [])
            if any(c in n_red_clean for c in cands):
                continue
            if fn == "<module>" and mod in split_mod_map and any(
                any(nt.startswith(sm + "::") for nt in n_red_clean) for sm in split_mod_map[mod]
            ):
                continue
            if mod not in n_mods_run and mod not in split_mod_map:
                pruned_old_only += 1
            elif "(TIMEOUT)" in " ".join(x for x in orow.get("red", []) if x.startswith(tid)):
                pruned_old_only += 1
            elif mod == "physics.tests.test_cache":
                pruned_old_only += 1
            else:
                missing_from_new.append({"setting": sname, "alt": astr, "test": tid})

    # Per-setting classification comparison
    old_lb = {r["setting"] for r in old_data.get("singles", []) if r.get("red")}
    new_lb = {r["setting"] for r in new_data.get("singles", []) if r.get("red")}
    new_only_lb = sorted(new_lb - old_lb)
    old_only_lb = sorted(old_lb - new_lb)

    return {
        "exact_matches": exact_matches,
        "renamed_matches": renamed_matches,
        "crash_fixes_from_other_marks": crash_fixes,
        "post_cleanup_new_tests": post_cleanup_new,
        "post_run2785_pre_cleanup_new": post_run2785_pre_cleanup_new,
        "missed_by_r2785_static": missed_by_r2785_static,
        "dynamic_pkg_scan_pre_cleanup": dynamic_pkg_scan_pre_cleanup,
        "pruned_old_only": pruned_old_only,
        "missing_from_new": missing_from_new,
        "unexpected_regressions": unexpected_regressions,
        "old_load_bearing_count": len(old_lb),
        "new_load_bearing_count": len(new_lb),
        "new_only_load_bearing": new_only_lb,
        "old_only_load_bearing": old_only_lb,
    }


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")

    cm = data["clean_math_pure"]
    cb = data["commit_benchmark_20"]
    tc = data["table_comparison"]
    lines = [
        "# Test Impact Analysis (`sims/run2795/impact_math_pure.json`)",
        "",
        "## 1. Incremental Rerun Across `clean/math-pure` (`d8138867 -> HEAD`)",
        "",
        f"- **Full static union (run 2785)**: {cm['full_static_cells']} cells in {cm['full_run2785_wall_minutes']:.1f} min wall ({cm['full_run2785_cpu_minutes']:.1f} CPU-min)",
        f"- **Incremental + read-graph pruned**: {cm['incremental_cells']} cells ({cm['recomputed_cells']} recomputed, {cm['reused_cells']} reused)",
        f"- **Incremental runtime**: {cm['incremental_wall_minutes']:.1f} min wall ({cm['incremental_cpu_minutes']:.1f} CPU-min) — **{cm['speedup_vs_run2785']:.2f}x** faster wall clock",
        "",
        "## 2. Fuzz Table Equivalence After `clean/math-pure` Test Renames/Splits",
        "",
        f"- **Exact matches**: {tc['exact_matches']}",
        f"- **Renamed/split math test matches**: {tc['renamed_matches']}",
        f"- **Run-2785 crash-kill bug fixes (`ok -> None` now in `red`)**: {tc['crash_fixes_from_other_marks']} (making `new_only_load_bearing = {tc['new_only_load_bearing']}`)",
        f"- **Post-cleanup newly added tests (`d8138867 -> HEAD`)**: {tc['post_cleanup_new_tests']}",
        f"- **Post-run-2785 / pre-cleanup tests & modules (`62388bc2 -> d8138867`)**: {tc['post_run2785_pre_cleanup_new']}",
        f"- **Existing `62388bc2` tests missed by run-2785 static union (caught via read graph)**: {tc['missed_by_r2785_static']}",
        f"- **Dynamic `pkgutil.iter_modules` scan hitting pre-cleanup `reheating.py` (`test_freeze` under `tick_element=eight reflections`, `modem.screen.raster._the_inverter`)**: {tc['dynamic_pkg_scan_pre_cleanup']}",
        f"- **Unexpected regressions**: {len(tc['unexpected_regressions'])}",
        f"- **Missing old red tests**: {len(tc['missing_from_new'])}",
        "",
        "## 3. Blast Radius Across the Last 20 Non-Merge Commits",
        "",
        f"- **Median invalidated cells on non-cleanup commits**: {cb['median_pct_pruned_non_cleanup']:.2f}% of pruned cells (mean {cb['mean_pct_pruned_non_cleanup']:.2f}%)",
        "",
        "| Commit | Invalidated | % pruned | % static | Subject |",
        "|---|---:|---:|---:|---|",
    ]
    for r in cb["commits"]:
        lines.append(f"| `{r['commit']}` | {r['invalidated_cells']} | {r['pct_of_pruned']:.1f}% | {r['pct_of_static']:.1f}% | {r['subject']} |")
    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run and analyze incremental test impact analysis.")
    ap.add_argument("--workers", type=int, default=8, help="Workers for fuzz_ledger incremental run.")
    ap.add_argument("--analyze-only", action="store_true", help="Skip running fuzz_ledger; analyze existing outputs.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    if not args.analyze_only:
        cmd = [
            sys.executable,
            str(TOOLS_DIR / "fuzz_ledger.py"),
            "--incremental",
            "--read-graph",
            str(READ_GRAPH_JSON),
            "--prev-json",
            str(RUN2785_JSON),
            "--prev-rev",
            CLEAN_MATH_PARENT,
            "--out",
            str(INC_FUZZ_JSON),
            "--workers",
            str(args.workers),
        ]
        subprocess.run(cmd, cwd=str(ROOT), check=True)

    inc_data = json.loads(INC_FUZZ_JSON.read_text(encoding="utf-8"))
    old_data = json.loads(RUN2785_JSON.read_text(encoding="utf-8"))
    stats = inc_data.get("incremental_stats", {})

    old_wall_s = sum(float(r.get("elapsed", 0.0)) for r in old_data.get("singles", []))
    old_cpu_s = sum(
        float(pm.get("elapsed", 0.0))
        for r in old_data.get("singles", [])
        for pm in r.get("per_module", {}).values()
    )
    inc_wall_s = float(stats.get("wall_seconds", 1.0))
    inc_cpu_s = float(stats.get("recomputed_cpu_seconds", 0.0))

    clean_math_pure = {
        "prev_rev": CLEAN_MATH_PARENT,
        "head_rev": subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"], text=True).strip(),
        "full_static_cells": int(stats.get("static_union_cells", 0)),
        "incremental_cells": int(stats.get("pruned_cells", 0)),
        "recomputed_cells": int(stats.get("recomputed_cells", 0)),
        "reused_cells": int(stats.get("reused_cells", 0)),
        "baseline_recomputed": int(stats.get("baseline_recomputed", 0)),
        "full_run2785_wall_seconds": round(old_wall_s, 2),
        "full_run2785_wall_minutes": round(old_wall_s / 60.0, 2),
        "full_run2785_cpu_minutes": round(old_cpu_s / 60.0, 2),
        "incremental_wall_seconds": round(inc_wall_s, 2),
        "incremental_wall_minutes": round(inc_wall_s / 60.0, 2),
        "incremental_cpu_minutes": round(inc_cpu_s / 60.0, 2),
        "speedup_vs_run2785": round(old_wall_s / max(1.0, inc_wall_s), 2),
    }

    bench = benchmark_recent_commits(20)
    tbl = compare_tables(RUN2785_JSON, INC_FUZZ_JSON)
    out = {
        "version": 1,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "clean_math_pure": clean_math_pure,
        "commit_benchmark_20": bench,
        "table_comparison": tbl,
    }
    write_outputs(out, args.out, args.out.with_suffix(".md"))
    print(
        f"Impact analysis complete: {clean_math_pure['incremental_cells']} cells "
        f"({clean_math_pure['incremental_wall_minutes']:.1f}m vs {clean_math_pure['full_run2785_wall_minutes']:.1f}m), "
        f"unexpected_regressions={len(tbl['unexpected_regressions'])}, "
        f"median_non_cleanup_blast={bench['median_pct_pruned_non_cleanup']:.2f}%",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
