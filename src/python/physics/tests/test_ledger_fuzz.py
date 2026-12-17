"""Informed fuzzing of the settings ledger (run 2785, CRY-NEW-569).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Level 2 guard (`test_ledger_fuzz_pins.py` is the level-1 pin):
  1. Every setting of kind `put in`, `interpretation`, `ansatz`, and `numerics` carries an explicit non-empty
     `alternatives` tuple distinct from its default value, and every alternative round-trips through
     `config.format_setting_value` / `config.parse_setting_value` (so `PHYSICS_SET` applies it with its exact type).
  2. Every setting of kind `given`, `borrowed`, or `found` has `alternatives == ()` (not fuzzed this round).
  3. `sims/run2785/ledger_fuzz.json` covers the ledger's exact fuzzable set of settings.

Run: PYTHONPATH=src/python .venv/bin/python -m physics.tests.test_ledger_fuzz
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

from physics import config
from physics.tests.targets import run_module

TIME_LIMIT = 3600  # number: seconds; full ledger fuzzing table (run 2785), slow at level 2
LEVEL = 2  # full ledger fuzzing table and alternatives check (run 2785); pins are in test_ledger_fuzz_pins.py

WHY_LEVEL_TWO = (
    "the full ledger fuzzing sweep runs every fuzzable setting's alternatives across all touched test modules "
    "in fresh subprocesses with the disk cache off; test_ledger_fuzz_pins runs one cheap setting on every train"
)

FUZZABLE_KINDS: tuple[str, ...] = ("put in", "interpretation", "ansatz", "numerics")
NON_FUZZABLE_WHY: dict[str, str] = {
    "given": "external dimensional scale, measured CODATA/IAEA constant, or calibration input, not a model choice",
    "borrowed": "textbook law or published coefficient awaiting derivation (already listed with to_find)",
    "found": "structural law already derived from E8/E9/E12 and pinned by its found_by test",
}

ROOT = Path(__file__).resolve().parents[4]
LEDGER_FUZZ_JSON = ROOT / "sims" / "run2785" / "ledger_fuzz.json"


def _values_equal(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        return abs(a - float(b)) <= 1e-12 * max(1.0, abs(a), abs(float(b)))
    return a == b


def test_every_fuzzable_setting_has_alternatives_and_each_parses() -> None:
    """Every fuzzable setting (`put in`, `interpretation`, `ansatz`, `numerics`) defines a non-empty `alternatives`
    tuple distinct from its default, and every alternative round-trips through `PHYSICS_SET` formatting/parsing."""
    fuzzable = [s for s in config.DEFAULTS.values() if s.kind in FUZZABLE_KINDS]
    assert fuzzable, "no fuzzable settings found"
    for s in fuzzable:
        alts = s.alternatives  # type: ignore[attr-defined]
        assert isinstance(alts, tuple) and len(alts) >= 1, f"{s.name}: missing alternatives"
        for alt in alts:
            assert not _values_equal(alt, s.value), f"{s.name}: alternative {alt!r} equals default {s.value!r}"
            raw = config.format_setting_value(alt)  # type: ignore[attr-defined]
            parsed = config.parse_setting_value(s.name, raw)  # type: ignore[attr-defined]
            assert _values_equal(parsed, alt), f"{s.name}: round-trip {alt!r} -> {raw!r} -> {parsed!r}"


def test_non_fuzzable_kinds_are_accounted_for() -> None:
    """Every `given`, `borrowed`, and `found` setting stays unfuzzed (`alternatives == ()`) with a documented reason."""
    assert set(NON_FUZZABLE_WHY) == set(config._VALID_KINDS) - set(FUZZABLE_KINDS)
    for s in config.DEFAULTS.values():
        if s.kind in NON_FUZZABLE_WHY:
            assert s.alternatives == (), f"{s.name} ({s.kind}) should have empty alternatives"  # type: ignore[attr-defined]


def test_fuzz_table_covers_every_fuzzable_setting() -> None:
    """`sims/run2785/ledger_fuzz.json` covers every fuzzable setting of `physics.config` and its alternatives."""
    assert LEDGER_FUZZ_JSON.is_file(), f"missing {LEDGER_FUZZ_JSON}"
    data = json.loads(LEDGER_FUZZ_JSON.read_text(encoding="utf-8"))
    expected = {s.name for s in config.DEFAULTS.values() if s.kind in FUZZABLE_KINDS}
    seen_settings = {row["setting"] for row in data.get("settings", [])}
    assert seen_settings == expected, (sorted(expected - seen_settings), sorted(seen_settings - expected))
    singles_settings = {row["setting"] for row in data.get("singles", [])}
    assert singles_settings == expected, (sorted(expected - singles_settings), sorted(singles_settings - expected))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
