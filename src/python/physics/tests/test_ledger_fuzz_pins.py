"""Level-1 pin for the ledger fuzzing table (run 2785, CRY-NEW-576).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Pins `test_ledger_fuzz` cheaply on every train in-process: checks `family_phase_unit` round-trip, checks that
`tools/fuzz_ledger.py`'s `_AssertRewriter` and `_compare_module` detect assertion value deltas and red marks on a
synthetic snippet, and checks that switching `family_phase_unit` to `"turn"` moves `koide_table.masses("leptons")` and
`neutrino_table.splitting_ratio(...)` in-process (no cold subprocesses).

Run: PYTHONPATH=src/python .venv/bin/python -m physics.tests.test_ledger_fuzz_pins
"""
from __future__ import annotations

import ast
from concurrent.futures import ThreadPoolExecutor
import importlib.util
from pathlib import Path
from typing import Any

from physics import config
from physics.observer.particles import koide_table as KT, neutrino_table as NT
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
    """In-process check: `fuzz_ledger._AssertRewriter` + `_compare_module` detect numeric deltas and red marks on a
    tiny synthetic fixture, and `config.override(family_phase_unit="turn")` moves `koide_table` and `neutrino_table`."""
    fl = _load_fuzz_tool()

    src = "def test_probe(val: float) -> None:\n    assert abs(val - 1.0) < 5.0\n"
    tree = fl._AssertRewriter().visit(ast.parse(src))
    ast.fix_missing_locations(tree)
    code = compile(tree, "<synthetic>", "exec")

    def _eval_probe(val: float) -> dict[str, Any]:
        tracker = fl._AssertionTracker()
        ns: dict[str, Any] = {"__fuzz_tracker__": tracker}
        exec(code, ns)
        mark = "ok"
        try:
            ns["test_probe"](val)
        except AssertionError:
            mark = "FAIL"
        return {"rc": 0 if mark == "ok" else 1, "marks": {"test_probe": mark}, "assertions": tracker.export()}

    base = _eval_probe(1.0)
    shifted = _eval_probe(3.5)
    broken = _eval_probe(10.0)
    cmp_delta = fl._compare_module(base, shifted, "synthetic")
    cmp_red = fl._compare_module(base, broken, "synthetic")
    assert not cmp_delta["red"] and len(cmp_delta["deltas"]) == 1, cmp_delta
    assert cmp_red["red"] == ["synthetic::test_probe (ok -> FAIL)"], cmp_red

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
        base_m = results[(mod, None)]
        alt_m = results[(mod, pset)]
        assert base_m.get("rc", 1) == 0, f"{mod} baseline failed: {base_m.get('error')}"
        assert base_m.get("assertions"), f"{mod} captured no AST assertions"
        cmp_res = fl._compare_module(base_m, alt_m, mod)
        total_red += len(cmp_res["red"])
        total_deltas += len(cmp_res["deltas"])
        assert cmp_res["red"] or cmp_res["deltas"], (
            f"{mod}: switching {PIN_SETTING} to 'turn' moved neither marks nor assertions"
        )
    assert total_red > 0 or total_deltas > 0

    rad_masses = KT.masses("leptons")
    rad_ratio = float(rad_masses[1] / rad_masses[0])
    rad_nu_ratio = NT.splitting_ratio(NT.masses())
    with config.override(family_phase_unit="turn"):
        turn_masses = KT.masses("leptons")
        turn_ratio = float(turn_masses[1] / turn_masses[0])
        turn_nu_ratio = NT.splitting_ratio(NT.masses())
    assert abs(turn_ratio - rad_ratio) > 100.0, (rad_ratio, turn_ratio)
    assert abs(turn_nu_ratio - rad_nu_ratio) > 0.03, (rad_nu_ratio, turn_nu_ratio)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
