"""Level-1 pin for the ledger fuzzing table (run 2785, CRY-NEW-576).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Pins `test_ledger_fuzz` cheaply on every train using `tools/fuzz_ledger.py`'s harness:
runs `family_phase_unit` (`"turn"` vs default `"radian"`) across `physics.tests.observer.particles.test_koide_table`
and `physics.tests.observer.particles.test_neutrino_table`, checking that AST assertion rewriting detects moved
assertions and/or red marks cleanly.

Run: PYTHONPATH=src/python .venv/bin/python -m physics.tests.test_ledger_fuzz_pins
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import importlib.util
from pathlib import Path
from typing import Any

from physics import config
from physics.tests.targets import run_module

PINS_OF = "test_ledger_fuzz"  # full 79-setting fuzzing sweep lives at level 2 in test_ledger_fuzz.py

ROOT = Path(__file__).resolve().parents[4]
FUZZ_TOOL = ROOT / "tools" / "fuzz_ledger.py"
PIN_SETTING = "family_phase_unit"
PIN_MODULES: tuple[str, ...] = (
    "physics.tests.observer.particles.test_koide_table",
    "physics.tests.observer.particles.test_neutrino_table",
)


def _load_fuzz_tool() -> Any:
    spec = importlib.util.spec_from_file_location("tools_fuzz_ledger_pin", FUZZ_TOOL)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_pin_setting_roundtrip() -> None:
    """`family_phase_unit` carries `"turn"` in `alternatives` and round-trips through `PHYSICS_SET` parsing."""
    s = config.DEFAULTS[PIN_SETTING]
    assert s.value == "radian"
    assert "turn" in s.alternatives  # type: ignore[attr-defined]
    raw = config.format_setting_value("turn")  # type: ignore[attr-defined]
    assert config.parse_setting_value(PIN_SETTING, raw) == "turn"  # type: ignore[attr-defined]


def test_family_phase_unit_turn_moves_koide_and_neutrino_tables() -> None:
    """Switching `family_phase_unit` to `"turn"` via `fuzz_ledger` moves/breaks the two phase-table test modules."""
    fl = _load_fuzz_tool()
    pset = f"{PIN_SETTING}={config.format_setting_value('turn')}"  # type: ignore[attr-defined]
    jobs: list[tuple[str, str | None]] = []
    for mod in PIN_MODULES:
        jobs.append((mod, None))
        jobs.append((mod, pset))
    results: dict[tuple[str, str | None], dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = {pool.submit(fl.run_module_subprocess, mod, ps, 60): (mod, ps) for mod, ps in jobs}
        for fut, key in futs.items():
            results[key] = fut.result()

    total_red = 0
    total_deltas = 0
    for mod in PIN_MODULES:
        base = results[(mod, None)]
        alt = results[(mod, pset)]
        assert base.get("rc", 1) == 0, f"{mod} baseline failed: {base.get('error')}"
        assert base.get("assertions"), f"{mod} captured no AST assertions"
        cmp_res = fl._compare_module(base, alt, mod)
        total_red += len(cmp_res["red"])
        total_deltas += len(cmp_res["deltas"])
        assert cmp_res["red"] or cmp_res["deltas"], (
            f"{mod}: switching {PIN_SETTING} to 'turn' moved neither marks nor assertions"
        )
    assert total_red > 0 or total_deltas > 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
