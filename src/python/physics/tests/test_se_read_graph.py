"""Traced read graph of physics.config settings across reachable level-1 test modules (run 2795).

Targets:
  - Instrumenting config.get, config.setting, config.SETTINGS, disk_cache, and lru_cache captures direct reads,
    OfTurn -> turn reads, cache-hit reads, and calling physics.* modules.
  - sims/run2795/read_graph.json covers every reachable non-LEVEL=2 test module and records test -> settings,
    setting -> tests, module -> settings, and comparison against run 2785's static reach and red sets.
  - Every red test from run 2785 lies inside its setting's traced read set (after accounting for clean/math-pure
    module moves and bulk-scan meta-tests).
"""
from __future__ import annotations

import functools
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

from physics import cache, config
from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "read_graph.py"
READ_GRAPH_JSON = ROOT / "sims" / "run2795" / "read_graph.json"
RETIRED_FROM_SUITE: dict[str, str] = {
    "physics.tests.machine.test_knock_sweeps_pins": "moved out of the test suite to tools/knock_sweeps.py (run 2799)",
}


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_read_graph", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_tracer_records_config_get_and_of_turn() -> None:
    """Tracing config.get on an OfTurn setting records both the setting and 'turn'."""
    rg = _load_tool()
    tracer = rg.install_tracer()
    try:
        with tracer.capture("test_of_turn") as rec:
            _ = config.get("mass_angle")
        assert "mass_angle" in rec.reads
        assert "turn" in rec.reads
    finally:
        tracer.uninstall()


def test_tracer_propagates_reads_through_disk_cache_and_lru_cache() -> None:
    """A cache hit (disk_cache with PHYSICS_CACHE_DIR enabled, and lru_cache) still attributes the setting reads."""
    import tempfile

    rg = _load_tool()
    prev_no_disk = os.environ.pop("PHYSICS_NO_DISK_CACHE", None)
    prev_cache_dir = os.environ.get("PHYSICS_CACHE_DIR")
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["PHYSICS_CACHE_DIR"] = tmp
        tracer = rg.install_tracer()
        try:
            @cache.disk_cache
            def _dc_fn(x: int) -> float:
                return float(config.get("a_B")) + x

            @functools.lru_cache(maxsize=8)
            def _lru_fn(x: int) -> float:
                return float(config.get("g")) + x

            with tracer.capture("cold_call") as r1:
                _ = _dc_fn(17)
                _ = _lru_fn(17)
            assert {"a_B", "g", "turn"} <= r1.reads
            assert list(Path(tmp).rglob("*.pkl")), "disk_cache did not write a .pkl entry to PHYSICS_CACHE_DIR"

            with tracer.capture("hit_call") as r2:
                _ = _dc_fn(17)
                _ = _lru_fn(17)
            assert {"a_B", "g", "turn"} <= r2.reads
            assert _dc_fn.cache_info().hits == 1
            assert _lru_fn.cache_info().hits == 1
        finally:
            tracer.uninstall()
            if prev_no_disk is None:
                os.environ.pop("PHYSICS_NO_DISK_CACHE", None)
            else:
                os.environ["PHYSICS_NO_DISK_CACHE"] = prev_no_disk
            if prev_cache_dir is None:
                os.environ.pop("PHYSICS_CACHE_DIR", None)
            else:
                os.environ["PHYSICS_CACHE_DIR"] = prev_cache_dir


def test_tracer_records_calling_physics_module() -> None:
    """The tracer records which physics.* module called config.get."""
    rg = _load_tool()
    tracer = rg.install_tracer()
    try:
        from physics.modem.projection import reading_point
        with tracer.capture("caller_test"):
            _ = reading_point.reading_point()
        assert "reading_share" in tracer.caller_reads.get("physics.modem.projection.reading_point", set())
    finally:
        tracer.uninstall()


def test_tracer_runs_on_fast_module_subprocess() -> None:
    """Running tools/read_graph.py --worker on test_koide_table captures family_phase_unit."""
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    proc = subprocess.run(
        [sys.executable, str(TOOL_PATH), "--worker", "physics.tests.observer.particles.test_koide_table"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, proc.stderr
    payload: dict[str, Any] | None = None
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith("__READ_GRAPH_JSON__ "):
            payload = json.loads(line[len("__READ_GRAPH_JSON__ "):])
            break
    assert payload is not None, proc.stdout[-400:]
    assert payload.get("rc", 1) == 0, payload.get("error")
    all_reads = set(payload.get("import_reads", []))
    for rs in payload.get("test_reads", {}).values():
        all_reads.update(rs)
    assert "family_phase_unit" in all_reads, all_reads


def test_read_graph_data_covers_reachable_modules() -> None:
    """sims/run2795/read_graph.json exists, covers all reachable level-1 test modules, and holds all maps."""
    assert READ_GRAPH_JSON.is_file(), f"missing {READ_GRAPH_JSON}"
    data = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    for key in (
        "reachable_modules",
        "test_to_settings",
        "test_module_to_settings",
        "setting_to_tests",
        "setting_to_test_modules",
        "module_to_settings",
        "setting_to_modules",
        "unread_fuzzable_settings",
        "comparison_run2785",
    ):
        assert key in data, f"missing key {key}"
    rg = _load_tool()
    expected_mods = set(rg.reachable_test_modules())
    got_mods = set(data["reachable_modules"])
    assert expected_mods <= got_mods, sorted(expected_mods - got_mods)[:5]
    assert got_mods - expected_mods == set(RETIRED_FROM_SUITE), sorted(got_mods - expected_mods)


def test_every_run2785_red_test_lies_in_read_set_or_explained() -> None:
    """Every red test in run 2785 is traced to the setting's read set (or a bulk-scan meta-test)."""
    assert READ_GRAPH_JSON.is_file(), f"missing {READ_GRAPH_JSON}"
    data = json.loads(READ_GRAPH_JSON.read_text(encoding="utf-8"))
    cmp_data = data["comparison_run2785"]
    assert "red_unexplained" in cmp_data
    unexplained = cmp_data["red_unexplained"]
    assert unexplained == [], f"Red tests outside traced read sets: {unexplained[:10]}"
    fuzzable = {s.name for s in config.DEFAULTS.values() if s.kind in ("put in", "interpretation", "ansatz", "numerics")}
    per_setting = cmp_data["per_setting"]
    assert set(per_setting) == fuzzable
    for sname, srow in per_setting.items():
        assert "red_unexplained" in srow and srow["red_unexplained"] == [], (sname, srow)
    accounted = (
        cmp_data["red_in_traced"]
        + cmp_data["red_in_module_cache"]
        + cmp_data["red_in_bulk_scan"]
        + cmp_data["red_moved_and_in_traced"]
        + cmp_data["red_timeout"]
        + len(unexplained)
    )
    assert accounted == sum(srow["red_total"] for srow in per_setting.values())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
