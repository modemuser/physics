"""Robert C. Martin coupling metrics (Ca, Ce, I) per module and per architectural side (run 2795).

Targets:
  - Synthetically verify Martin's afferent coupling Ca, efferent coupling Ce, and instability I = Ce / (Ca + Ce)
    from module imports and from setting reads.
  - On the live package: math is the most stable side (I lowest), observer and universe are among the least
    stable, and side instability increases monotonically along the core ladder
    (math < machine < modem < space-time < observer < universe) on physics-side imports.
  - sims/run2795/coupling.json matches live computation.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

from physics.tests.targets import run_module  # pyright: ignore[reportUnknownVariableType]

ROOT = Path(__file__).resolve().parents[4]
TOOL_PATH = ROOT / "tools" / "coupling_metrics.py"
COUPLING_JSON = ROOT / "sims" / "run2795" / "coupling.json"


def _load_tool() -> Any:
    assert TOOL_PATH.is_file(), f"missing {TOOL_PATH}"
    spec = importlib.util.spec_from_file_location("tools_coupling_metrics", TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_martin_metrics_on_synthetic_graph() -> None:
    """Synthetic 3-side graph verifies exact Ca, Ce, I for import-only and combined-with-settings."""
    cm = _load_tool()
    sides_map = {"m": "math", "k": "machine", "o": "observer"}
    edges = {("k", "m"), ("o", "k"), ("o", "m")}
    reads = {"k": {"s1"}, "o": {"s1", "s2"}}
    res = cm.compute_side_metrics(sides_map, edges, setting_reads=reads)
    imp = res["imports"]
    assert imp["math"]["Ca"] == 2 and imp["math"]["Ce"] == 0 and imp["math"]["I"] == 0.0
    assert imp["machine"]["Ca"] == 1 and imp["machine"]["Ce"] == 1 and abs(imp["machine"]["I"] - 0.5) < 1e-9
    assert imp["observer"]["Ca"] == 0 and imp["observer"]["Ce"] == 2 and imp["observer"]["I"] == 1.0
    comb = res["combined_with_settings"]
    assert comb["machine"]["Ce"] == 2 and abs(comb["machine"]["I"] - 2 / 3) < 1e-5


def test_math_is_the_most_stable_side() -> None:
    """Target: math has the lowest instability I across all sides (import-only and with setting reads)."""
    cm = _load_tool()
    live = cm.compute_live(include_reads=True)
    imp = live["sides"]["physics_imports"]
    math_i = imp["math"]["I"]
    assert math_i == 0.0
    for sname, row in imp.items():
        if sname not in ("bus", "settings", "math"):
            assert math_i < row["I"], (sname, row)
    comb = live["sides"]["combined_with_reads"]
    assert comb["math"]["I"] < min(
        row["I"] for s, row in comb.items() if s not in ("bus", "settings", "math")
    )


def test_observer_and_universe_are_among_the_least_stable_sides() -> None:
    """Target: observer and universe sit at the unstable end above modem."""
    cm = _load_tool()
    live = cm.compute_live(include_reads=False)
    imp = live["sides"]["physics_imports"]
    assert imp["observer"]["I"] > imp["modem"]["I"]
    assert imp["universe"]["I"] == 1.0


def test_side_instability_does_not_cross_its_neighbour() -> None:
    """Target: along math -> machine -> modem -> space-time -> observer -> universe, I never drops at a step."""
    cm = _load_tool()
    live = cm.compute_live(include_reads=False)
    imp = live["sides"]["physics_imports"]
    ladder = ("math", "machine", "modem", "space-time", "observer", "universe")
    vals = [(s, imp[s]["I"]) for s in ladder]
    for (s1, i1), (s2, i2) in zip(vals, vals[1:]):
        assert i1 < i2, f"stability crossing: {s1} ({i1:.4f}) >= {s2} ({i2:.4f})"


def test_coupling_data_matches_live() -> None:
    """sims/run2795/coupling.json exists and matches live computation."""
    assert COUPLING_JSON.is_file(), f"missing {COUPLING_JSON}"
    cm = _load_tool()
    saved = json.loads(COUPLING_JSON.read_text(encoding="utf-8"))
    live = cm.compute_live(include_reads=True)
    assert saved["sides"]["physics_imports"] == live["sides"]["physics_imports"]
    assert saved["sides"]["combined_with_reads"] == live["sides"]["combined_with_reads"]
    assert len(saved["modules"]) == len(live["modules"])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
