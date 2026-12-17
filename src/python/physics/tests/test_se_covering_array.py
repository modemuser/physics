"""Pairwise covering arrays over load-bearing settings pruned by the traced read graph (run 2795).

Targets:
  - Synthetically verify that read-graph pruning skips disconnected setting pairs, builds a 100%-covering
    stratified greedy pairwise array over connected (setting, alternative) pairs, and computes epistasis
    residuals and mark interactions.
  - sims/run2795/covering_array.json records the covering-array design, 100% design coverage over connected
    pairs, executed rows/localizations within budget, and newly discovered epistatic pairs not in run 2785's 80.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "covering_array.py"
COVERING_JSON = ROOT / "sims" / "run2795" / "covering_array.json"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_covering_array", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_covering_array_covers_all_connected_pairs_and_skips_disconnected() -> None:
    """Covering array achieves 100% pairwise coverage of connected pairs and omits disconnected pairs."""
    ca = _load_tool()
    alts = {
        "s1": ["a1", "a2"],
        "s2": ["b1", "b2"],
        "s3": ["c1", "c2"],
        "s4": ["d1", "d2"],
        "s5": ["e1", "e2"],
        "s6": ["f1", "f2"],
    }
    setting_mods = {
        "s1": {"m1"},
        "s2": {"m1", "m2"},
        "s3": {"m2"},
        "s4": {"m3"},
        "s5": {"m3"},
        "s6": {"m4"},
    }
    design = ca.build_covering_array(alts, setting_mods, hub_settings=set(), max_per_module=6)
    req_pairs = design["required_value_pairs"]
    # s1-s2 (4), s2-s3 (4), s4-s5 (4) = 12 value pairs; s6 and cross-component pairs excluded
    assert len(req_pairs) == 12, len(req_pairs)
    assert design["design_coverage"] == 1.0
    covered: set[tuple[str, str, str, str]] = set()
    for row in design["rows"]:
        assigns = row["assignments"]
        keys = sorted(assigns)
        for i, k1 in enumerate(keys):
            for k2 in keys[i + 1:]:
                if setting_mods[k1] & setting_mods[k2]:
                    covered.add((k1, assigns[k1], k2, assigns[k2]))
    assert covered == {tuple(p) for p in req_pairs}
    assert len(design["rows"]) <= 8  # strictly fewer than 12 separate 2-way runs


def test_epistasis_residual_and_mark_interactions() -> None:
    """Epistasis residual and rescued/synergy mark interactions are computed accurately."""
    ca = _load_tool()
    base = {"marks": {"t1": "ok", "t2": "xfail"}, "assertions": {"t1:1:1": {"mean_left": 10.0, "tol": 1.0}}}
    s1_res = {
        "marks": {"t1": "FAIL", "t2": "xfail"},
        "assertions": {"t1:1:1": {"mean_left": 12.0, "tol": 1.0}},
    }
    s2_res = {
        "marks": {"t1": "ok", "t2": "xfail"},
        "assertions": {"t1:1:1": {"mean_left": 11.0, "tol": 1.0}},
    }
    both_res = {
        "marks": {"t1": "ok", "t2": "reached"},
        "assertions": {"t1:1:1": {"mean_left": 18.0, "tol": 1.0}},
    }
    inter = ca.compute_pair_interaction("m", base, s1_res, s2_res, both_res)
    assert abs(inter["max_abs_epistasis"] - 5.0) < 1e-6  # (8) - (2 + 1) = 5
    assert "rescued: m::t1" in inter["mark_interactions"]
    assert "synergy_reached: m::t2" in inter["mark_interactions"]


def test_covering_array_data_pinned() -> None:
    """sims/run2795/covering_array.json exists, proves 100% design coverage, and records executed findings."""
    assert COVERING_JSON.is_file(), f"missing {COVERING_JSON}"
    data = json.loads(COVERING_JSON.read_text(encoding="utf-8"))
    des = data["design"]
    assert des["design_coverage"] == 1.0
    assert des["connected_setting_pairs"] < des["total_possible_setting_pairs"]
    assert len(des["rows"]) > 0
    assert data["execution"]["rows_executed"] > 0
    assert "epistatic_pairs" in data
    assert "new_epistatic_missed_by_run2785" in data


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
