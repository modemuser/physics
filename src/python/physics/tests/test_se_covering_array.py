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
import tempfile
from typing import Any

from physics.tests.targets import expected_failure, run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "covering_array.py"
COVERING_JSON = ROOT / "sims" / "run2795" / "covering_array.json"
COVERING_2796_JSON = ROOT / "sims" / "run2796" / "covering_array.json"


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


def _verify_design_invariants(des: dict[str, Any]) -> None:
    assert des["design_coverage"] == 1.0
    assert des["connected_setting_pairs"] < des["total_possible_setting_pairs"]
    assert len(des["rows"]) == des["n_rows"] == des["n_tier1_rows"] + des["n_tier2_rows"] > 0
    tiers = [r["tier"] for r in des["rows"]]
    assert tiers == ["tier1_non_hub"] * des["n_tier1_rows"] + ["tier2_hub"] * des["n_tier2_rows"]
    covered = {tuple(p) for r in des["rows"] for p in r["covered_pairs"]}
    if "required_value_pairs" in des:
        assert covered == {tuple(p) for p in des["required_value_pairs"]}
    else:
        assert len(covered) == des["n_required_value_pairs"]


# load-bearing settings younger than the two stored runs (18 and 19 Dec): swapped one at a time (run 2785, 24 Dec), not
# yet in pairs; the whole run takes nine and a half hours (run 2796: 34200 s)
NOT_YET_IN_PAIRS = ("down_quark_in_its_proton", "joins_keep", "least_moved", "nothing_told_apart",
                    "quark_stretch_by_charge", "stay_and_step_alike", "three_steps_plus", "ticks_gathered")


def _of_the_runs(alts: dict[str, list[str]]) -> dict[str, list[str]]:
    """the settings the stored runs had: today's load-bearing ones without NOT_YET_IN_PAIRS, each of which must be one"""
    assert set(NOT_YET_IN_PAIRS) <= set(alts), sorted(set(NOT_YET_IN_PAIRS) - set(alts))
    return {s: a for s, a in alts.items() if s not in NOT_YET_IN_PAIRS}


@expected_failure(lambda: f"{len(NOT_YET_IN_PAIRS)} settings of the mass formula are swapped one at a time only: "
                          + ", ".join(NOT_YET_IN_PAIRS))
def test_target_every_load_bearing_setting_is_swapped_in_pairs() -> None:
    ca = _load_tool()
    alts = ca._load_inputs()[0]
    n = json.loads(COVERING_2796_JSON.read_text(encoding="utf-8"))["design"]["n_settings"]
    assert n == len(alts), (n, len(alts))


def test_covering_array_data_pinned() -> None:
    """Live `build_covering_array` and pinned `sims/run2795/covering_array.json` cover 100% of connected pairs."""
    ca = _load_tool()
    alts, smods, _base, _scmp, _r2785, _smeta, _sside = ca._load_inputs()
    live_des = ca.build_covering_array(_of_the_runs(alts), smods, max_per_module=6)
    _verify_design_invariants(live_des)

    assert COVERING_JSON.is_file(), f"missing {COVERING_JSON}"
    data = json.loads(COVERING_JSON.read_text(encoding="utf-8"))
    des = data["design"]
    _verify_design_invariants(des)
    assert des["n_settings"] == live_des["n_settings"]
    assert des["total_possible_setting_pairs"] == live_des["total_possible_setting_pairs"]
    ex = data["execution"]
    assert ex["rows_executed"] == len(data["row_results"]) > 0
    assert ex["stage2_pairs_localized"] == len(data["stage2_results"]) > 0
    assert len(data["new_epistatic_missed_by_run2785"]) <= len(data["epistatic_pairs"])


def test_covering_array_resumes_skips_done_jobs_and_localizations() -> None:
    """A second call with the same design skips every (row, module) job and localization already in the output."""
    ca = _load_tool()
    alts = {"s1": ["a1", "a2"], "s2": ["b1", "b2"], "s3": ["c1", "c2"]}
    setting_mods = {"s1": {"m1"}, "s2": {"m1"}, "s3": {"m1"}}
    design = ca.build_covering_array(alts, setting_mods, hub_settings=set(), max_per_module=6)
    baseline = {
        "m1": {
            "elapsed": 0.1,
            "marks": {"t1": "ok", "t2": "ok"},
            "assertions": {"t1:1:1": {"mean_left": 10.0, "tol": 1.0}},
        }
    }
    single_cmp = {
        ("s1", "a1", "m1"): {"red": ["m1::t1 (ok -> FAIL)"], "reached": [], "deltas": {"m1::t1:1:1": 2.0}},
        ("s2", "b1", "m1"): {"red": [], "reached": [], "deltas": {"m1::t1:1:1": 1.0}},
    }
    settings_meta = {s: {"kind": "ansatz", "used_by": [f"mod.{s}"]} for s in alts}
    setting_side = {"s1": "modem", "s2": "space-time", "s3": "modem"}

    def make_runner(calls: list[tuple[str, str]]):
        def runner(mod: str, pset: str, _timeout: int) -> dict[str, Any]:
            calls.append((mod, pset))
            if "s1=a1" in pset and "s2=b1" in pset:
                return {
                    "elapsed": 0.05,
                    "rc": 0,
                    "marks": {"t1": "ok", "t2": "ok"},
                    "assertions": {"t1:1:1": {"mean_left": 18.0, "tol": 1.0}},
                }
            return {
                "elapsed": 0.05,
                "rc": 0,
                "marks": {"t1": "ok", "t2": "ok"},
                "assertions": {"t1:1:1": {"mean_left": 10.0, "tol": 1.0}},
            }
        return runner

    with tempfile.TemporaryDirectory() as tmp:
        out_path = Path(tmp) / "ca.json"
        calls1: list[tuple[str, str]] = []
        res1 = ca.execute_covering_array(
            design=design,
            setting_mods=setting_mods,
            baseline=baseline,
            single_cmp=single_cmp,
            r2785_pairs=set(),
            settings_meta=settings_meta,
            setting_side=setting_side,
            out_path=out_path,
            runner=make_runner(calls1),
            workers=2,
            timeout=30,
            max_seconds=60,
            reverify_module_aborts=False,
        )
        assert len(calls1) > 0
        assert res1["execution"]["rows_executed"] == len(design["rows"])
        n_s2_first = res1["execution"]["stage2_pairs_localized"]
        assert n_s2_first > 0

        # Second call: exact same design + out_path -> zero jobs and zero localizations run
        calls2: list[tuple[str, str]] = []
        res2 = ca.execute_covering_array(
            design=design,
            setting_mods=setting_mods,
            baseline=baseline,
            single_cmp=single_cmp,
            r2785_pairs=set(),
            settings_meta=settings_meta,
            setting_side=setting_side,
            out_path=out_path,
            runner=make_runner(calls2),
            workers=2,
            timeout=30,
            max_seconds=60,
            reverify_module_aborts=False,
        )
        assert calls2 == [], f"expected 0 calls on resume, got {calls2}"
        assert res2["execution"]["row_jobs_executed"] == 0
        assert res2["execution"]["stage2_jobs_run"] == 0
        assert res2["execution"]["stage2_pairs_localized"] == n_s2_first

        # Remove one (row, module) job and one stage2 localization -> third call runs only those 2
        saved = json.loads(out_path.read_text(encoding="utf-8"))
        saved["row_results"]["1"]["modules"].pop("m1")
        dropped_s2 = next(iter(saved["stage2_results"]))
        saved["stage2_results"].pop(dropped_s2)
        out_path.write_text(json.dumps(saved), encoding="utf-8")

        calls3: list[tuple[str, str]] = []
        res3 = ca.execute_covering_array(
            design=design,
            setting_mods=setting_mods,
            baseline=baseline,
            single_cmp=single_cmp,
            r2785_pairs=set(),
            settings_meta=settings_meta,
            setting_side=setting_side,
            out_path=out_path,
            runner=make_runner(calls3),
            workers=2,
            timeout=30,
            max_seconds=60,
            reverify_module_aborts=False,
        )
        assert len(calls3) == 2, f"expected exactly 2 missing jobs, got {calls3}"
        assert res3["execution"]["row_jobs_executed"] == 1
        assert res3["execution"]["stage2_jobs_run"] == 1


def test_stage2_priority_order_rescued_then_cross_side_then_rest() -> None:
    """Stage-2 candidates rank: (a) rescued interactions, (b) cross-side pairs, (c) remaining pairs."""
    ca = _load_tool()
    setting_side = {"a": "modem", "b": "space-time", "c": "modem", "d": "dictionary"}
    baseline = {"m1": {"elapsed": 1.0}}
    cands = {
        "c=1|d=1|m1": {"max_abs_epistasis": 100.0, "has_mark": 1, "has_rescue": 0, "rescue_single_match": 0,
                       "s1": "c", "a1": "1", "s2": "d", "a2": "1", "module": "m1"},
        "a=1|c=1|m1": {"max_abs_epistasis": 999.0, "has_mark": 1, "has_rescue": 0, "rescue_single_match": 0,
                       "s1": "a", "a1": "1", "s2": "c", "a2": "1", "module": "m1"},
        "a=1|b=1|m1": {"max_abs_epistasis": 1.0, "has_mark": 1, "has_rescue": 1, "rescue_single_match": 1,
                       "s1": "a", "a1": "1", "s2": "b", "a2": "1", "module": "m1"},
    }
    ranked = [k for k, _ in ca.rank_stage2_candidates(cands, setting_side, set(), baseline)]
    assert ranked == ["a=1|b=1|m1", "c=1|d=1|m1", "a=1|c=1|m1"], ranked


def test_module_abort_does_not_fabricate_rescues() -> None:
    """A module-level crash or timeout (<module>) never fabricates rescued: test interactions."""
    ca = _load_tool()
    c1 = {"red": ["m::t1 (ok -> FAIL)"], "reached": [], "deltas": {}}
    c2_abort = {"red": ["m::<module> (FAIL)"], "reached": [], "deltas": {}}
    multi_abort = {"red": ["m::<module> (FAIL)"], "reached": [], "deltas": {}}
    inter1 = ca.compute_interaction_from_cmp("m", [c1, c2_abort], multi_abort)
    assert not any(x.startswith("rescued:") for x in inter1["mark_interactions"]), inter1["mark_interactions"]
    assert "masked_by_module_abort: m::t1" in inter1["mark_interactions"], inter1["mark_interactions"]

    c1_timeout = {"red": ["m::<module> (TIMEOUT)"], "reached": [], "deltas": {}}
    c2_ok = {"red": [], "reached": [], "deltas": {}}
    multi_fail = {"red": ["m::t2 (ok -> FAIL)"], "reached": [], "deltas": {}}
    inter2 = ca.compute_interaction_from_cmp("m", [c1_timeout, c2_ok], multi_fail)
    assert not any(x.startswith("rescued:") for x in inter2["mark_interactions"]), inter2["mark_interactions"]

    multi_ok = {"red": [], "reached": [], "deltas": {}}
    inter3 = ca.compute_interaction_from_cmp("m", [c1, c2_ok], multi_ok)
    assert "rescued: m::t1" in inter3["mark_interactions"], inter3["mark_interactions"]


def test_classify_pair_kind_and_rescue_counts() -> None:
    """classify_pair tags both_numerics, one_family, and across_sides vs same_side."""
    ca = _load_tool()
    meta = {
        "fk_alpha": {"kind": "numerics", "used_by": ["observer.atoms.walkers.feynman_kac.coulomb_potential"]},
        "fk_dtau": {"kind": "numerics", "used_by": ["observer.atoms.walkers.feynman_kac.run_feynman_kac_1s"]},
        "chart_layer": {"kind": "put in", "used_by": ["observer.nuclei.chart.cost"]},
        "chart_odd": {"kind": "put in", "used_by": ["observer.nuclei.chart.cost"]},
        "entropic_constraint": {"kind": "interpretation", "used_by": ["observer.matter.thermo.information.entropic"]},
        "net_box_L": {"kind": "numerics", "used_by": ["observer.atoms.on_the_net.net_atom"]},
    }
    sides_map = {
        "fk_alpha": "dictionary",
        "fk_dtau": "dictionary",
        "chart_layer": "dictionary",
        "chart_odd": "dictionary",
        "entropic_constraint": "application",
        "net_box_L": "dictionary",
    }
    c_num = ca.classify_pair("fk_alpha", "fk_dtau", meta, sides_map)
    assert "both_numerics" in c_num["tags"] and "one_family" in c_num["tags"] and "same_side" in c_num["tags"]
    c_fam = ca.classify_pair("chart_layer", "chart_odd", meta, sides_map)
    assert "one_family" in c_fam["tags"] and "same_side" in c_fam["tags"]
    c_acr = ca.classify_pair("entropic_constraint", "net_box_L", meta, sides_map)
    assert "across_sides" in c_acr["tags"] and "both_numerics" not in c_acr["tags"]


def test_covering_array_run2796_pinned() -> None:
    """sims/run2796/covering_array.json executes all design rows, prioritizes Stage 2 (`a_rescued > b_cross_side > c_rest`),
    and has no `<module>` rescue artifacts."""
    ca = _load_tool()
    alts, smods, _base, _scmp, _r2785, _smeta, _sside = ca._load_inputs()
    live_des = ca.build_covering_array(_of_the_runs(alts), smods, max_per_module=6)

    assert COVERING_2796_JSON.is_file(), f"missing {COVERING_2796_JSON}"
    data = json.loads(COVERING_2796_JSON.read_text(encoding="utf-8"))
    des = data["design"]
    ex = data["execution"]
    _verify_design_invariants(des)
    assert des["n_settings"] == live_des["n_settings"]
    assert ex["rows_executed"] == des["n_rows"] == len(data["row_results"]) > 0, ex
    assert ex["stage2_pairs_localized"] == len(data["stage2_results"]) > 0

    prio = ex["stage2_priority_counts"]
    q, loc = prio["queued"], prio["localized"]
    assert sum(loc.values()) == ex["stage2_pairs_localized"]
    assert (
        loc["a_rescued"] / q["a_rescued"]
        > loc["b_cross_side"] / q["b_cross_side"]
        > loc["c_rest"] / q["c_rest"]
    ), prio

    assert "rescues_summary" in data and data["rescues_summary"]["distinct_setting_pairs"] > 0
    for ep in data["epistatic_pairs"]:
        for mi in ep.get("mark_interactions", ()):
            if mi.startswith("rescued: "):
                assert not mi.endswith("::<module>"), mi


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
