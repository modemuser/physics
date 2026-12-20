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

from physics.tests.targets import run_module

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
    """Live `mutation_score.analyze()` and `sims/run2795/mutation_score.json` cover every fuzzable setting of
    `physics.config`, every alternative, and every slack setting in `SLACK_16`."""
    from physics import config

    ms = _load_tool()
    fuzzable = [
        s for s in config.DEFAULTS.values()
        if s.kind in ("put in", "interpretation", "ansatz", "numerics")
    ]
    n_settings = len(fuzzable)
    n_alts = sum(len(s.alternatives) for s in fuzzable)

    live = ms.analyze()
    assert MUTATION_JSON.is_file(), f"missing {MUTATION_JSON}"
    data = json.loads(MUTATION_JSON.read_text(encoding="utf-8"))

    assert live["overall"] == data["overall"]
    assert live["overall"]["total_settings"] == n_settings
    assert live["overall"]["total_alts"] == n_alts
    assert [r["setting"] for r in live["slack_verdicts"]] == list(ms.SLACK_16)
    assert [r["setting"] for r in data["slack_verdicts"]] == list(ms.SLACK_16)
    valid_verdicts = (
        "untested",
        "unwired_label",
        "read_equivalent_label",
        "read_shadowed",
        "read_unasserted",
        "false_slack_killed_by_crash",
    )
    for row in live["slack_verdicts"]:
        assert row["verdict"] in valid_verdicts
        assert row["one_line"].strip()
        assert isinstance(row["affected_modules"], list)


def test_target_ecg_basis_is_tested_on_correlated_atoms() -> None:
    """ecg_basis is read by a physics test: helium against Aznabaev, Bekbaev, Korobov 2018 and NIST
    (observer.atoms.test_correlated); its smaller basis turns them red."""
    from physics import config
    from physics.tests.observer.atoms import test_correlated

    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("ecg_basis", [])) >= 1
    smaller_basis = config.DEFAULTS["ecg_basis"].alternatives[0]
    with config.override(ecg_basis=smaller_basis):
        try:
            test_correlated.test_heliums_ground_state_is_the_published_eigenvalue()
        except AssertionError:
            pass
        else:
            raise AssertionError("smaller ecg_basis did not turn correlated helium ground state red")


def test_target_echo_reflectivity_is_tested_on_echoes() -> None:
    """echo_reflectivity is read by a physics test: Oshita, Wang, Afshordi's Boltzmann reflectivity and LVK's no
    significant echoes with a surface put in (observer.spacetime.test_echoes); 'full' turns both red."""
    from physics import config
    from physics.tests.observer.spacetime import test_echoes

    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("echo_reflectivity", [])) >= 1
    with config.override(echo_reflectivity="full"):
        for fn in (
            test_echoes.test_the_surface_reflects_with_boltzmanns_weight,
            test_echoes.test_no_significant_echoes_with_a_surface_put_in,
        ):
            try:
                fn()
            except AssertionError:
                pass
            else:
                raise AssertionError(f"echo_reflectivity='full' did not turn {fn.__name__} red")


def test_target_echo_surface_links_is_tested_on_echo_delay() -> None:
    """echo_surface_links is read by a physics test: Abedi et al.'s 0.2925 +- 0.0092 s with a surface put in
    (observer.spacetime.test_spinning); 0 links turns it red, 2 and 3 stay inside one sigma."""
    from physics import config
    from physics.tests.observer.spacetime import test_spinning

    rg = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    assert len(rg["setting_to_physics_tests"].get("echo_surface_links", [])) >= 1
    with config.override(echo_surface_links=0):
        try:
            test_spinning.test_abedi_delay_with_spin_from_a_surface_one_planck_length_out()
        except AssertionError:
            pass
        else:
            raise AssertionError("echo_surface_links=0 did not turn test_spinning red")
    for links in (2, 3):
        with config.override(echo_surface_links=links):
            test_spinning.test_abedi_delay_with_spin_from_a_surface_one_planck_length_out()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
