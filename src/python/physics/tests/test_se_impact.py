"""Incremental test impact analysis for tools/fuzz_ledger.py (run 2795).

Targets:
  - Per-cell content hash changes when an imported module or read setting changes, and stays unchanged when an
    unrelated module or unrelated Setting in config.py is edited.
  - Incremental mode reuses unchanged cells with zero subprocess runs and prunes non-reading modules via
    --read-graph.
  - _compare_module treats uncaught-exception crashes (ok -> None with rc != 0) as red.
  - sims/run2795/impact_math_pure.json documents the clean/math-pure incremental rerun, 20-commit blast radius,
    and confirms 0 unexpected behavioural regressions relative to run 2785 after test renaming.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
FUZZ_TOOL = ROOT / "tools" / "fuzz_ledger.py"
IMPACT_TOOL = ROOT / "tools" / "impact_analysis.py"
IMPACT_JSON = ROOT / "sims" / "run2795" / "impact_math_pure.json"


def _load(path: Path, name: str) -> Any:
    assert path.is_file(), f"missing {path}"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_cell_hash_granularity_and_setting_isolation() -> None:
    """cell_hash changes on imported-module or read-setting edits, not on unrelated modules or unrelated settings."""
    fl = _load(FUZZ_TOOL, "tools_fuzz_ledger_imp1")
    cfg_v1 = (
        "def helper():\n    return 1\n"
        "def _make_defaults():\n"
        "    entries = [\n"
        "        Setting(\n            name='s1',\n            value=1,\n        ),\n"
        "        Setting(\n            name='s2',\n            value=2,\n        ),\n"
        "    ]\n"
    )
    cfg_edit_s2 = cfg_v1.replace("value=2", "value=3")
    cfg_edit_s1 = cfg_v1.replace("value=1", "value=9")

    files_v1 = {
        "physics.tests.test_a": b"import physics.m1\nassert 1\n",
        "physics.m1": b"x = 1\n",
        "physics.m2": b"y = 2\n",
    }
    files_edit_m1 = {**files_v1, "physics.m1": b"x = 2\n"}
    files_edit_m2 = {**files_v1, "physics.m2": b"y = 99\n"}
    fwd = {"physics.tests.test_a": ["physics.m1"], "physics.m1": [], "physics.m2": []}

    def _reader(table: dict[str, bytes]) -> Any:
        def _get(m: str) -> bytes:
            return table.get(m, b"")
        return _get

    h1 = fl.cell_hash(
        "s1", "10", "physics.tests.test_a", fwd, {"s1"},
        _reader(files_v1), fl.parse_setting_blocks(cfg_v1),
    )
    h_unrel_mod = fl.cell_hash(
        "s1", "10", "physics.tests.test_a", fwd, {"s1"},
        _reader(files_edit_m2), fl.parse_setting_blocks(cfg_v1),
    )
    h_unrel_set = fl.cell_hash(
        "s1", "10", "physics.tests.test_a", fwd, {"s1"},
        _reader(files_v1), fl.parse_setting_blocks(cfg_edit_s2),
    )
    h_rel_mod = fl.cell_hash(
        "s1", "10", "physics.tests.test_a", fwd, {"s1"},
        _reader(files_edit_m1), fl.parse_setting_blocks(cfg_v1),
    )
    h_rel_set = fl.cell_hash(
        "s1", "10", "physics.tests.test_a", fwd, {"s1"},
        _reader(files_v1), fl.parse_setting_blocks(cfg_edit_s1),
    )

    assert h1 == h_unrel_mod
    assert h1 == h_unrel_set
    assert h1 != h_rel_mod
    assert h1 != h_rel_set


def test_incremental_reuse_and_read_graph_pruning() -> None:
    """Read-graph pruning keeps only reading modules; matching cell hashes reuse prior cells with 0 runs."""
    fl = _load(FUZZ_TOOL, "tools_fuzz_ledger_imp2")
    rg = {
        "setting_to_test_modules": {"s1": ["physics.tests.test_a"]},
        "bulk_scan_modules": ["physics.tests.test_bulk"],
        "reachable_modules": ["physics.tests.test_a", "physics.tests.test_b", "physics.tests.test_bulk"],
    }
    pruned = fl.modules_for_setting_with_read_graph(
        "s1", ["physics.tests.test_a", "physics.tests.test_b", "physics.tests.test_bulk"], rg
    )
    assert pruned == ["physics.tests.test_a", "physics.tests.test_bulk"]

    prev_cells: dict[str, dict[str, Any]] = {
        "s1|alt1|physics.tests.test_a": {"hash": "abc123", "red": [], "reached": [], "deltas": {}}
    }
    reused, missing = fl.partition_cells_by_hash(
        [("s1", "alt1", "physics.tests.test_a", "abc123")],
        prev_cells,
    )
    assert len(reused) == 1 and missing == []


def test_compare_module_treats_crash_drop_as_red() -> None:
    """Uncaught exception crash (rc != 0 and test mark ok -> None) is recorded in red, not dropped."""
    fl = _load(FUZZ_TOOL, "tools_fuzz_ledger_imp3")
    base = {"rc": 0, "marks": {"test_a": "ok", "test_b": "ok"}, "assertions": {}}
    alt = {"rc": 1, "marks": {"test_a": "ok"}, "assertions": {}, "error": "ValueError: boom"}
    cmp_res = fl._compare_module(base, alt, "physics.tests.test_x")
    assert any("test_b" in r for r in cmp_res["red"]), cmp_res


def test_math_pure_cleanup_preserves_fuzz_table_after_renaming() -> str | None:
    """Live `tools/impact_analysis.py` `compare_tables` matches `sims/run2795/impact_math_pure.json` with 0 regressions."""
    assert IMPACT_JSON.is_file(), f"missing {IMPACT_JSON}"
    data = json.loads(IMPACT_JSON.read_text(encoding="utf-8"))
    for key in ("clean_math_pure", "commit_benchmark_20", "table_comparison"):
        assert key in data, f"missing key {key}"
    cmp_info = data["clean_math_pure"]
    assert cmp_info["incremental_cells"] < cmp_info["full_static_cells"]
    assert cmp_info["incremental_wall_seconds"] > 0
    assert data["table_comparison"]["unexpected_regressions"] == []

    from physics.tests.targets import shallow_checkout
    if shallow_checkout():
        return "skip"                             # the live table reads an earlier commit's tree
    ia = _load(IMPACT_TOOL, "tools_impact_analysis_live")
    live_tbl = ia.compare_tables(ia.RUN2785_JSON, ia.INC_FUZZ_JSON)
    assert live_tbl["unexpected_regressions"] == []
    assert live_tbl["missing_from_new"] == []
    assert live_tbl["exact_matches"] == data["table_comparison"]["exact_matches"]
    assert live_tbl["old_load_bearing_count"] == data["table_comparison"]["old_load_bearing_count"]
    assert live_tbl["new_load_bearing_count"] == data["table_comparison"]["new_load_bearing_count"]
    return None


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
