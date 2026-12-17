"""Mutation score and surviving mutant verdicts on the settings ledger (run 2795).

Targets:
  - Synthetically verify alternative-level mutation score (killed / total alternatives), per-side scores, and
    surviving-mutant classification (untested vs read-but-equivalent vs read-unasserted).
  - sims/run2795/mutation_score.json covers all 87 fuzzable settings (176 alternatives) and assigns one line of
    verdict to every surviving mutant and every one of the 16 slack settings from run 2785.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import expected_failure, run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "mutation_score.py"
MUTATION_JSON = ROOT / "sims" / "run2795" / "mutation_score.json"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_mutation_score", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_mutation_score_and_per_side_breakdown() -> None:
    """Synthetic singles and side map verify killed/total mutation score overall and per side."""
    ms = _load_tool()
    singles: list[dict[str, Any]] = [
        {"setting": "s1", "alt_str": "a1", "red": ["t1"], "reached": [], "deltas": {"d1": 1.0}},
        {"setting": "s1", "alt_str": "a2", "red": [], "reached": [], "deltas": {}},
        {"setting": "s2", "alt_str": "b1", "red": ["t2"], "reached": [], "deltas": {}},
        {"setting": "s3", "alt_str": "c1", "red": [], "reached": [], "deltas": {}},
    ]
    setting_side = {"s1": "modem", "s2": "modem", "s3": "observer"}
    score = ms.compute_mutation_scores(singles, setting_side)
    assert score["overall"]["killed_alts"] == 2
    assert score["overall"]["total_alts"] == 4
    assert abs(score["overall"]["mutation_score"] - 0.5) < 1e-9
    assert score["overall"]["killed_settings"] == 2
    assert score["overall"]["total_settings"] == 3
    assert score["per_side"]["modem"]["killed_alts"] == 2
    assert score["per_side"]["modem"]["total_alts"] == 3
    assert score["per_side"]["observer"]["killed_alts"] == 0


def test_surviving_mutant_classification() -> None:
    """Surviving mutants classify cleanly into untested vs read categories."""
    ms = _load_tool()
    assert ms.classify_slack(traced_non_bulk_tests=0, moved_deltas=0, is_equivalent=False) == "untested"
    assert ms.classify_slack(traced_non_bulk_tests=3, moved_deltas=0, is_equivalent=True) == "read_equivalent_label"
    assert ms.classify_slack(traced_non_bulk_tests=3, moved_deltas=0, is_equivalent=False) == "read_unasserted"


def test_mutation_score_data_covers_all_settings_and_16_slack() -> None:
    """sims/run2795/mutation_score.json covers all 87 fuzzable settings, 176 alts, and 16 slack verdicts."""
    assert MUTATION_JSON.is_file(), f"missing {MUTATION_JSON}"
    data = json.loads(MUTATION_JSON.read_text(encoding="utf-8"))
    assert data["overall"]["total_settings"] == 87
    assert data["overall"]["total_alts"] == 176
    assert len(data["slack_verdicts"]) == 16
    for row in data["slack_verdicts"]:
        assert row["verdict"] in (
            "untested",
            "unwired_label",
            "read_equivalent_label",
            "read_shadowed",
            "read_unasserted",
            "false_slack_killed_by_crash",
        )
        assert row["one_line"].strip()
        assert isinstance(row["affected_modules"], list)


@expected_failure("ecg_basis has 0 traced tests; missing test of physics.observer.atoms.correlated.ground(2, 2)")
def test_target_ecg_basis_is_tested_on_correlated_atoms() -> None:
    """Missing test for ecg_basis: should check physics.observer.atoms.correlated.ground(2, 2) against He ground."""
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("ecg_basis", [])) >= 1


@expected_failure("echo_reflectivity has 0 traced physics tests; missing test of physics.observer.spacetime.echoes.reflectivity")
def test_target_echo_reflectivity_is_tested_on_echoes() -> None:
    """Missing test for echo_reflectivity: should check physics.observer.spacetime.echoes.reflectivity()."""
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("echo_reflectivity", [])) >= 1


@expected_failure("echo_surface_links has 0 traced physics tests; missing test of echoes.echo_delay_seconds under active surface")
def test_target_echo_surface_links_is_tested_on_echo_delay() -> None:
    """Missing test for echo_surface_links: should check echoes.echo_delay_seconds / delay with echo_surface active."""
    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("echo_surface_links", [])) >= 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
