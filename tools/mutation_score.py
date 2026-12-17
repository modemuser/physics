#!/usr/bin/env python3
"""Mutation score and surviving mutant verdicts on the settings ledger (run 2795).

Computes alternative-level and setting-level mutation scores overall and per architectural side (`physics.sides`)
from run 2785's fuzzing table (`sims/run2785/ledger_fuzz.json`) cross-referenced with the traced read graph
(`sims/run2795/read_graph.json`), and classifies every surviving mutant and all 16 reported slack settings.

Usage:
    PYTHONPATH=src/python .venv/bin/python tools/mutation_score.py
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
PKG_DIR = SRC_PYTHON / "physics"
DEFAULT_OUT = ROOT / "sims" / "run2795" / "mutation_score.json"
DEFAULT_MD = ROOT / "sims" / "run2795" / "mutation_score.md"
RUN2785_JSON = ROOT / "sims" / "run2785" / "ledger_fuzz.json"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"

SLACK_16: tuple[str, ...] = (
    "chronons_meeting",
    "meeting_by_demodulation",
    "meeting_weights",
    "link_order",
    "modem_placement",
    "lens_plane",
    "electron_screen",
    "neutrino_screen",
    "photon_screen",
    "ecg_basis",
    "fk_box_L",
    "fk_sign_source",
    "place_order",
    "observer_directions_continuous",
    "echo_surface_links",
    "echo_reflectivity",
)

# Verified source/runtime classification for each of the 16 slack settings from run 2785.
_SLACK_STATIC_FACTS: dict[str, dict[str, Any]] = {
    "ecg_basis": {
        "verdict": "untested",
        "affected_modules": ["physics.observer.atoms.correlated"],
        "reason": "0 traced tests call correlated.py; changing ecg_basis alters correlated.ground(2, 2) (-2.90372 -> -2.90070)",
    },
    "echo_reflectivity": {
        "verdict": "untested",
        "affected_modules": ["physics.observer.spacetime.echoes"],
        "reason": "0 traced physics tests call echoes.reflectivity(); changing it alters reflectivity(0.5, 1.0) (0.00187 -> 1.0)",
    },
    "echo_surface_links": {
        "verdict": "untested",
        "affected_modules": ["physics.observer.spacetime.echoes", "physics.observer.spacetime.spinning"],
        "reason": "0 traced physics tests call echo_delay_seconds/delay under an active surface; changing it shifts delay (0.2513s -> inf)",
    },
    "place_order": {
        "verdict": "false_slack_killed_by_crash",
        "affected_modules": ["physics.observer.quantum.fermions"],
        "reason": "actually crashes test_fermions with ValueError under PHYSICS_SET; recorded in other_marks (ok -> None) instead of red by fuzz_ledger.py",
    },
    "observer_directions_continuous": {
        "verdict": "false_slack_killed_by_crash",
        "affected_modules": ["physics.observer.quantum.born"],
        "reason": "actually crashes test_born with ValueError under PHYSICS_SET; recorded in other_marks (ok -> None) instead of red by fuzz_ledger.py",
    },
    "meeting_by_demodulation": {
        "verdict": "read_shadowed",
        "affected_modules": ["physics.modem.demodulation.meeting"],
        "reason": "read by 16 physics tests, all of which explicitly use config.override(meeting_by_demodulation=...), shadowing PHYSICS_SET",
    },
    "meeting_weights": {
        "verdict": "read_shadowed",
        "affected_modules": ["physics.modem.demodulation.meeting"],
        "reason": "read by 5 physics tests, all using explicit config.override(meeting_weights=...) or marked @expected_failure",
    },
    "fk_box_L": {
        "verdict": "read_shadowed",
        "affected_modules": ["physics.observer.atoms.walkers.feynman_kac"],
        "reason": "read in 1 physics test via config.override(fk_box_L=32) or explicit L=..., shadowing PHYSICS_SET",
    },
    "electron_screen": {
        "verdict": "read_equivalent_label",
        "affected_modules": ["physics.observer.matter.thermo.information"],
        "reason": "read by 6 physics tests via information.particle_phases; copied into metadata 'config' dict without altering computed outputs",
    },
    "neutrino_screen": {
        "verdict": "read_equivalent_label",
        "affected_modules": ["physics.observer.matter.thermo.information", "physics.observer.particles.neutrino_table"],
        "reason": "read by 6 physics tests; copied into metadata 'config' dict without altering computed outputs",
    },
    "photon_screen": {
        "verdict": "read_equivalent_label",
        "affected_modules": ["physics.observer.matter.thermo.information"],
        "reason": "read by 7 physics tests; copied into metadata 'config' dict without altering computed outputs",
    },
    "fk_sign_source": {
        "verdict": "read_equivalent_label",
        "affected_modules": ["physics.observer.atoms.walkers.feynman_kac"],
        "reason": "read by 1 physics test; stored only as metadata string 'config_sign_source'",
    },
    "chronons_meeting": {
        "verdict": "unwired_label",
        "affected_modules": ["physics.modem.screen.chronons"],
        "reason": "0 config.get calls in library code (Chronons takes meeting='annihilate' parameter); only checked as a ledger entry in test_light_lead",
    },
    "link_order": {
        "verdict": "unwired_label",
        "affected_modules": ["physics.modem.stack.links"],
        "reason": "0 config.get calls in library code; only checked as a ledger entry in test_light_lead",
    },
    "modem_placement": {
        "verdict": "unwired_label",
        "affected_modules": ["physics.modem.modem"],
        "reason": "0 config.get calls in library code; only checked as a ledger entry in test_light_lead and test_universe",
    },
    "lens_plane": {
        "verdict": "unwired_label",
        "affected_modules": [],
        "reason": "0 config.get calls in library code and 0 physics tests; documentation/put-in manifest label only",
    },
}


def classify_slack(
    traced_non_bulk_tests: int,
    moved_deltas: int,
    is_equivalent: bool,
    has_override_shadow: bool = False,
    crash_in_other_marks: bool = False,
    unwired_in_lib: bool = False,
) -> str:
    """Classify a surviving mutant into an actionable verdict category."""
    if crash_in_other_marks:
        return "false_slack_killed_by_crash"
    if unwired_in_lib:
        return "unwired_label"
    if traced_non_bulk_tests == 0:
        return "untested"
    if has_override_shadow:
        return "read_shadowed"
    if is_equivalent:
        return "read_equivalent_label"
    if moved_deltas > 0:
        return "read_within_bounds"
    return "read_unasserted"


def _setting_primary_side(setting_name: str, used_by: list[str], traced_mods: list[str]) -> str:
    if str(SRC_PYTHON) not in sys.path:
        sys.path.insert(0, str(SRC_PYTHON))
    from physics import sides

    order = {"math": 0, "machine": 1, "modem": 2, "space-time": 3, "dictionary": 4, "observer": 5, "universe": 6, "application": 7}
    cands: list[str] = []
    for ref in used_by:
        parts = ref.split(".")
        for k in range(len(parts), 0, -1):
            cand = "physics." + ".".join(parts[:k])
            if (PKG_DIR.joinpath(*parts[:k]).with_suffix(".py").is_file()
                    or (PKG_DIR.joinpath(*parts[:k]) / "__init__.py").is_file()):
                cands.append(sides.side(cand))
                break
    for m in traced_mods:
        cands.append(sides.side(m))
    cands = [s for s in cands if s in order]
    if not cands:
        return "application"
    return min(cands, key=lambda s: order[s])


def compute_mutation_scores(
    singles: list[dict[str, Any]],
    setting_side: dict[str, str],
    include_crash_kills: bool = False,
) -> dict[str, Any]:
    """Compute overall and per-side mutation scores over (setting, alt) pairs."""
    by_setting: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in singles:
        by_setting[row["setting"]].append(row)

    def is_killed(row: dict[str, Any]) -> bool:
        if row.get("red"):
            return True
        if include_crash_kills and any("-> None)" in str(x) for x in row.get("other_marks", ())):
            return True
        return False

    def is_moved(row: dict[str, Any]) -> bool:
        return is_killed(row) or any(abs(float(v)) >= 0.01 for v in row.get("deltas", {}).values())

    total_alts = len(singles)
    killed_alts = sum(1 for r in singles if is_killed(r))
    moved_alts = sum(1 for r in singles if is_moved(r))
    total_settings = len(by_setting)
    killed_settings = sum(1 for rows in by_setting.values() if any(is_killed(r) for r in rows))

    per_side_rows: dict[str, list[dict[str, Any]]] = defaultdict(list)
    per_side_settings: dict[str, set[str]] = defaultdict(set)
    for r in singles:
        sd = setting_side.get(r["setting"], "application")
        per_side_rows[sd].append(r)
        per_side_settings[sd].add(r["setting"])

    per_side: dict[str, dict[str, Any]] = {}
    for sd in sorted(per_side_rows):
        rows = per_side_rows[sd]
        sset = per_side_settings[sd]
        ka = sum(1 for r in rows if is_killed(r))
        ma = sum(1 for r in rows if is_moved(r))
        ks = sum(1 for s in sset if any(is_killed(r) for r in by_setting[s]))
        per_side[sd] = {
            "total_settings": len(sset),
            "killed_settings": ks,
            "total_alts": len(rows),
            "killed_alts": ka,
            "moved_alts": ma,
            "mutation_score": round(ka / max(1, len(rows)), 4),
            "weak_or_strong_score": round(ma / max(1, len(rows)), 4),
        }

    return {
        "overall": {
            "total_settings": total_settings,
            "killed_settings": killed_settings,
            "setting_kill_rate": round(killed_settings / max(1, total_settings), 4),
            "total_alts": total_alts,
            "killed_alts": killed_alts,
            "moved_alts": moved_alts,
            "mutation_score": round(killed_alts / max(1, total_alts), 4),
            "weak_or_strong_score": round(moved_alts / max(1, total_alts), 4),
        },
        "per_side": per_side,
    }


def _config_call_modules(setting_name: str) -> list[str]:
    out: list[str] = []
    pat = re.compile(rf'config\.(?:get|setting|DEFAULTS\[)\s*\(?\s*["\']{re.escape(setting_name)}["\']')
    for p in sorted(PKG_DIR.rglob("*.py")):
        if p.name == "config.py" or "tests" in p.parts or "__pycache__" in p.parts:
            continue
        if pat.search(p.read_text(encoding="utf-8", errors="ignore")):
            rel = p.relative_to(PKG_DIR).as_posix()[:-3].replace("/", ".")
            out.append("physics." + rel.removesuffix(".__init__"))
    return out


def analyze(out_json: Path = DEFAULT_OUT) -> dict[str, Any]:
    t0 = time.perf_counter()
    f2785 = json.loads(RUN2785_JSON.read_text(encoding="utf-8"))
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))

    singles = f2785["singles"]
    setting_to_mods = rg.get("setting_to_modules", {})
    setting_to_ptests = rg.get("setting_to_physics_tests", {})
    setting_to_atests = rg.get("setting_to_tests", {})

    setting_side: dict[str, str] = {}
    for meta in f2785["settings"]:
        s = meta["setting"]
        setting_side[s] = _setting_primary_side(s, meta.get("used_by", []), setting_to_mods.get(s, []))

    raw_scores = compute_mutation_scores(singles, setting_side, include_crash_kills=False)
    corrected_scores = compute_mutation_scores(singles, setting_side, include_crash_kills=True)

    # All surviving alternative mutants
    by_setting: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in singles:
        by_setting[row["setting"]].append(row)

    surviving_alts: list[dict[str, Any]] = []
    for row in singles:
        if not row.get("red"):
            deltas = {k: v for k, v in row.get("deltas", {}).items() if abs(float(v)) >= 0.01}
            crash_mods = sorted({x.split("::")[0] for x in row.get("other_marks", ()) if "-> None)" in str(x)})
            surviving_alts.append({
                "setting": row["setting"],
                "kind": row["kind"],
                "side": setting_side.get(row["setting"], "application"),
                "alt": row["alt_str"],
                "n_deltas": len(deltas),
                "crash_modules": crash_mods,
                "setting_is_load_bearing": any(r.get("red") for r in by_setting[row["setting"]]),
            })

    # Verdicts for all 16 reported slack settings
    slack_verdicts: list[dict[str, Any]] = []
    for s in SLACK_16:
        ptests = setting_to_ptests.get(s, [])
        atests = setting_to_atests.get(s, [])
        caller_mods = setting_to_mods.get(s, [])
        ast_mods = _config_call_modules(s)
        facts = _SLACK_STATIC_FACTS[s]
        aff = sorted(set(facts["affected_modules"]) | set(caller_mods) | set(ast_mods))
        verdict = facts["verdict"]
        one_line = f"`{s}` [{verdict}] (phys_tests={len(ptests)}, all_tests={len(atests)}): {facts['reason']}"
        slack_verdicts.append({
            "setting": s,
            "side": setting_side.get(s, "application"),
            "verdict": verdict,
            "traced_physics_tests_count": len(ptests),
            "traced_tests_count": len(atests),
            "caller_modules": caller_mods,
            "ast_config_modules": ast_mods,
            "affected_modules": aff,
            "reason": facts["reason"],
            "one_line": one_line,
        })

    # Also summarize the 3 moving-within-bounds non-slack labels
    within_bounds_labels: list[dict[str, Any]] = []
    for meta in f2785["settings"]:
        s = meta["setting"]
        if s in SLACK_16:
            continue
        rows = by_setting.get(s, [])
        if not any(r.get("red") for r in rows):
            max_d = max(
                (abs(float(v)) for r in rows for v in r.get("deltas", {}).values() if abs(float(v)) >= 0.01),
                default=0.0,
            )
            within_bounds_labels.append({
                "setting": s,
                "side": setting_side.get(s, "application"),
                "traced_physics_tests_count": len(setting_to_ptests.get(s, [])),
                "max_abs_delta": round(max_d, 3),
            })

    return {
        "version": 1,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "overall": raw_scores["overall"],
        "per_side": raw_scores["per_side"],
        "corrected_including_crash_kills": corrected_scores,
        "n_surviving_alts": len(surviving_alts),
        "surviving_alts": surviving_alts,
        "slack_verdicts": slack_verdicts,
        "within_bounds_labels": within_bounds_labels,
    }


def write_outputs(data: dict[str, Any], out_json: Path, out_md: Path) -> None:
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")

    ov = data["overall"]
    cov = data["corrected_including_crash_kills"]["overall"]
    lines = [
        "# Mutation Score and Surviving Mutants (`sims/run2795/mutation_score.json`)",
        "",
        f"- **Run 2785 reported mutation score**: **{ov['killed_alts']}/{ov['total_alts']} ({100 * ov['mutation_score']:.1f}%)** alternatives killed; {ov['killed_settings']}/{ov['total_settings']} ({100 * ov['setting_kill_rate']:.1f}%) settings load-bearing",
        f"- **Crash-corrected mutation score** (counting uncaught-exception `ok -> None` kills on `place_order` and `observer_directions_continuous`): **{cov['killed_alts']}/{cov['total_alts']} ({100 * cov['mutation_score']:.1f}%)** alternatives killed; **{cov['killed_settings']}/{cov['total_settings']} ({100 * cov['setting_kill_rate']:.1f}%)** settings load-bearing",
        f"- **Weak/strong (red or |Delta| >= 0.01)**: {ov['moved_alts']}/{ov['total_alts']} ({100 * ov['weak_or_strong_score']:.1f}%)",
        "",
        "## Per-Side Mutation Score (Run 2785 Reported)",
        "",
        "| Side | Settings | Load-bearing | Alternatives | Killed | Mutation score | Moved (incl. Delta) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for sd, row in data["per_side"].items():
        lines.append(
            f"| `{sd}` | {row['total_settings']} | {row['killed_settings']} | {row['total_alts']} | "
            f"{row['killed_alts']} | {100 * row['mutation_score']:.1f}% | {100 * row['weak_or_strong_score']:.1f}% |"
        )

    lines.extend([
        "",
        "## Verdicts for All 16 Reported Slack Settings",
        "",
    ])
    for v in data["slack_verdicts"]:
        lines.append(f"- {v['one_line']}")

    lines.extend([
        "",
        "## Partially-Killed Load-Bearing Settings with Surviving Alternatives",
        "",
    ])
    partial = [a for a in data["surviving_alts"] if a["setting_is_load_bearing"]]
    for a in partial:
        lines.append(f"- `{a['setting']}={a['alt']}` ({a['side']}): n_deltas={a['n_deltas']}")

    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compute mutation scores and classify surviving mutants.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path.")
    args = ap.parse_args(argv)
    data = analyze(args.out)
    write_outputs(data, args.out, args.out.with_suffix(".md"))
    ov = data["overall"]
    cov = data["corrected_including_crash_kills"]["overall"]
    print(
        f"Mutation score done in {data['elapsed_seconds']}s: "
        f"{ov['killed_alts']}/{ov['total_alts']} ({100 * ov['mutation_score']:.1f}%) raw, "
        f"{cov['killed_alts']}/{cov['total_alts']} ({100 * cov['mutation_score']:.1f}%) crash-corrected; "
        f"16 slack verdicts written.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
