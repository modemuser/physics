"""Design Structure Matrix (DSM) and import-cycle guard for the physics package (run 2795).

Targets:
  - Synthetically verify Tarjan SCC cycle detection, banded topological ordering, and upper-triangular cycle marks.
  - Every non-trivial import cycle in src/python/physics/ is listed with its reason in tools/dsm.py (new cycles
    fail; resolved cycles must be removed).
  - Target (expected failure while 8 legacy cycles remain): zero import cycles exist across src/python/physics/.
  - sims/run2795/dsm.json matches live computation.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import expected_failure, run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "dsm.py"
DSM_JSON = ROOT / "sims" / "run2795" / "dsm.json"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_dsm", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_dsm_partitioning_and_cycle_detection_on_synthetic_graph() -> None:
    """Tarjan SCC + ASAP banding puts DAG deps below diagonal and keeps cycles in upper triangle."""
    dsm = _load_tool()
    adj = {
        "a": [],
        "b": ["a"],
        "c": ["b", "d"],
        "d": ["c"],
        "e": ["c"],
    }
    res = dsm.partition_dsm(adj)
    order = res["order"]
    pos = {m: i for i, m in enumerate(order)}
    assert pos["a"] < pos["b"] < pos["c"]
    assert pos["e"] > pos["c"] and pos["e"] > pos["d"]
    assert res["cycles"] == [["c", "d"]]
    assert len(res["upper_triangular_edges"]) == 1


def test_no_unlisted_import_cycles_and_no_stale_cycle_entries() -> None:
    """Every non-trivial SCC in src/python/physics/ is documented in KNOWN_CYCLES, with no stale entries."""
    dsm = _load_tool()
    live = dsm.compute_live()
    found = {tuple(c["modules"]) for c in live["cycles"]}
    known = set(dsm.KNOWN_CYCLES.keys())
    assert found <= known, f"New unlisted import cycles: {sorted(found - known)}"
    assert known <= found, f"Resolved cycles still listed: {sorted(known - found)}"


@expected_failure("8 legacy import cycles remain in src/python/physics/ (listed with reasons in tools/dsm.py)")
def test_target_no_import_cycles_in_package() -> None:
    """Target: the package import graph is acyclic (zero non-trivial strongly connected components)."""
    dsm = _load_tool()
    live = dsm.compute_live()
    assert live["cycles"] == [], live["cycles"]


def test_dsm_data_matches_live() -> None:
    """sims/run2795/dsm.json exists and matches live DSM partitioning."""
    assert DSM_JSON.is_file(), f"missing {DSM_JSON}"
    dsm = _load_tool()
    saved = json.loads(DSM_JSON.read_text(encoding="utf-8"))
    live = dsm.compute_live()
    assert saved["order"] == live["order"]
    assert saved["cycles"] == live["cycles"]
    assert saved["n_upper_triangular"] == live["n_upper_triangular"]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
