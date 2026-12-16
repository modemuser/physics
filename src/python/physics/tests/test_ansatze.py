"""Ansätze (16 Dec): a step in code that reaches a target but was chosen, not forced (physics' word: an assumed form
that works, to be derived). Not a put-in (a number with its price) and not a result: a string to pull. Each is a config
Setting of kind 'ansatz', in the same ledger as the put-ins:
its value is the step's choice, used_by where it is in the code, reaches the targets it turns green, to_find what would
pull it (force it from the structure)."""
from __future__ import annotations

import ast
import importlib
import pathlib

from physics import config
from physics.tests.targets import run_module

TESTS = pathlib.Path(__file__).resolve().parent


def _test_function(name: str) -> tuple[pathlib.Path, ast.FunctionDef]:
    for f in TESTS.rglob("test_*.py"):
        for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(node, ast.FunctionDef) and node.name == name:
                return f, node
    raise AssertionError(f"no test named {name}")


def ansatze() -> list:
    return [e for e in config.SETTINGS.values() if e.kind == "ansatz"]


def test_every_ansatz_says_its_step_its_target_and_its_pull() -> None:
    assert ansatze(), "no ansatz in the ledger"
    for t in ansatze():
        assert t.meaning and t.reaches and t.to_find and t.used_by, t
        assert t.name in config.PRICES, t.name


def test_every_ansatz_is_marked_where_it_is_in_the_code() -> None:
    """The function an ansatz names exists, and its docstring says 'ansatz: <name>', so a reader of the code sees it."""
    for t in ansatze():
        for where in t.used_by:
            mod, fn = ("physics." + where).rsplit(".", 1)
            f = getattr(importlib.import_module(mod), fn)
            assert f"ansatz: {t.name}" in (f.__doc__ or ""), (t.name, where)


def test_every_ansatz_reaches_its_target() -> None:
    """An ansatz is a step that reaches a target: the target test exists and carries no expected-failure mark (a step
    that reaches nothing is a lead, not an ansatz)."""
    for t in ansatze():
        for target in t.reaches:
            _, node = _test_function(target)
            assert not any("expected_failure" in ast.unparse(d) for d in node.decorator_list), (t.name, target)


def test_the_gravity_full_turn_is_an_ansatz() -> None:
    """Run 2760: gravity's coupling reaches CODATA with one more full turn of the proton's screening, chosen; run 2761:
    the same step, unchanged, carries the Hubble constant from 1920 to Planck's."""
    assert "gravity_full_turn" in {t.name for t in ansatze()}
    assert config.SETTINGS["gravity_full_turn"].reaches == (
        "test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty",
        "test_target_the_hubble_constant_from_the_package_is_plancks")


MOVED_16_DEC = ("gravity_halvings", "reading_share", "weak_per_day", "nucleon_spin_split")


def test_the_steps_the_sweep_found_are_ansatze() -> None:
    """16 Dec: four put-ins that reach a green target but were chosen are ansätze: gravity's 120 halvings (the other
    half of gravity with the full turn), the reading share (the modem reads at the unified weak angle), alpha_W = 1/30,
    and the quarter of the spin-isospin split a nucleon pair feels. strong_per_day stays a put-in: no green test
    compares alpha_s = 1/10 with a measured value (alpha_s(M_Z) = 0.118 is an expected failure)."""
    names = {t.name for t in ansatze()}
    assert set(MOVED_16_DEC) <= names, set(MOVED_16_DEC) - names
    assert config.setting("strong_per_day").kind == "put in"
    assert config.SETTINGS["gravity_halvings"].reaches[:2] == config.SETTINGS["gravity_full_turn"].reaches


def _setting_call(name: str) -> ast.Call:
    """The Setting(...) call in config.py's source that names `name`."""
    src = pathlib.Path(config.__file__).read_text(encoding="utf-8")
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Call) and getattr(node.func, "id", "") == "Setting":
            kw = {k.arg: k.value for k in node.keywords}
            if isinstance(kw.get("name"), ast.Constant) and kw["name"].value == name:
                return node
    raise AssertionError(f"no Setting named {name}")


def test_the_universe_count_is_an_ansatz_built_from_e8() -> None:
    """16 Dec (run 2762's follow-up): the universe's count N alpha_G^2 is an ansatz, a structural count chosen to reach
    Planck's H0, not a put-in. Its value is not typed: it is built from the package's E8 as |W(E5)|, the W(E5)-orbit of
    omega_5 (16, the units hypercube's corners) times |W(E4)| (beth, a year), and the group the first five reflections
    generate has that order. 1920 stays the checked number. It reaches the Hubble constant's target."""
    from physics.math import alphabet, e8
    t = config.setting("universe_combinations")
    assert t.kind == "ansatz"
    assert t.value == e8.weyl_order(5) == e8.storey_orbit_sizes()[5] * e8.weyl_order(4) == 16 * alphabet.BETH == 1920
    assert len(e8.parabolic_group((1, 2, 3, 4, 5))) == t.value
    value = {k.arg: k.value for k in _setting_call("universe_combinations").keywords}["value"]
    assert not isinstance(value, ast.Constant), "the value is typed, not built"
    assert "test_target_the_hubble_constant_from_the_package_is_plancks" in t.reaches


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
