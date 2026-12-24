"""Ansätze (16 Dec): a step in code that reaches a target but was chosen, not forced (physics' word: an assumed form
that works, to be derived). Not a put-in (a number with its price) and not a result: a string to pull. Each is a config
Setting of kind 'ansatz', in the same ledger as the put-ins:
its value is the step's choice, used_by where it is in the code, reaches the targets it turns green, to_find what would
pull it (force it from the structure)."""
from __future__ import annotations

import ast
import functools
import importlib
import pathlib

from physics import config
from physics.tests.targets import run_module

TESTS = pathlib.Path(__file__).resolve().parent


@functools.lru_cache(maxsize=1)
def _test_functions() -> dict[str, tuple[pathlib.Path, ast.FunctionDef]]:
    """Index every FunctionDef across TESTS/test_*.py in one pass."""
    out: dict[str, tuple[pathlib.Path, ast.FunctionDef]] = {}
    for f in sorted(TESTS.rglob("test_*.py")):
        tree = ast.parse(f.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name not in out:
                out[node.name] = (f, node)
    return out


def _test_function(name: str) -> tuple[pathlib.Path, ast.FunctionDef]:
    hit = _test_functions().get(name)
    if hit is None:
        raise AssertionError(f"no test named {name}")
    return hit


def test_the_test_index_covers_every_test_file_once() -> None:
    """_test_functions() parses every test_*.py file once and indexes every ansatz target."""
    idx = _test_functions()
    for t in ansatze():
        for target in t.reaches:
            assert target in idx, (t.name, target)
    assert len(idx) > 100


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


MOVED_16_DEC = ("gravity_halvings", "reading_share", "weak_per_day")


def test_the_steps_the_sweep_found_are_ansatze() -> None:
    """16 Dec: three put-ins that reach a green target but were chosen are ansätze: gravity's 120 halvings (the other
    half of gravity with the full turn), the reading share (the modem reads at the unified weak angle) and
    alpha_W = 1/30. strong_per_day stays a put-in: no green test compares alpha_s = 1/10 with a measured value
    (alpha_s(M_Z) = 0.118 is an expected failure)."""
    names = {t.name for t in ansatze()}
    assert set(MOVED_16_DEC) <= names, set(MOVED_16_DEC) - names
    assert config.setting("strong_per_day").kind == "put in"
    assert config.SETTINGS["gravity_halvings"].reaches[:2] == config.SETTINGS["gravity_full_turn"].reaches


def test_the_spin_split_is_a_put_in_again() -> None:
    """16 Dec (the sweep): the light nuclei with a quarter of the spin split became an expected failure (IAEA within 2
    per cent in settled balls: He-4/d is 13.25, 4.2 per cent high), so nucleon_spin_split reaches no green target and
    is a put-in again; what would pull it stays in its meaning."""
    s = config.setting("nucleon_spin_split")
    assert s.kind == "put in" and s.name not in {t.name for t in ansatze()}
    assert "two E8s join" in s.meaning and s.name in config.PRICES


SWEEP_ANSATZE = {
    "body_reads_own_field": ("test_eih_acceleration_in_any_direction",
                             "test_eih_coefficients_one_by_one"),
    "moving_source_reading": ("test_eih_acceleration_in_any_direction",
                              "test_eih_coefficients_one_by_one"),
    "reading_direction_is_hopf_image": ("test_the_singlets_correlation_is_minus_a_dot_b",
                                        "test_chsh_reaches_tsirelsons_bound_on_the_singlet"),
    "one_i": ("test_the_network_score_is_six_root_two", "test_the_singlets_correlation_is_minus_a_dot_b",
              "test_chsh_reaches_tsirelsons_bound_on_the_singlet"),
    "observer_directions_continuous": ("test_every_frame_reading_is_a_quadratic_form",),
    "walk_turn_in_clock": ("test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase",),
}


def test_the_sweeps_ansatze_reach_published_targets() -> None:
    """16 Dec, the sweep of the put-ins: six chosen steps reach a published target and are ansätze: a body does not
    read its own field and a moving source is read as its boosted rest field (Einstein, Infeld and Hoffmann 1938),
    the reading direction is the Hopf image at both ends and one i for all walkers (Bell 1964, Tsirelson 1980; Renou
    et al. 2021's 6 sqrt2), the observer's directions are continuous (Born's rule, Gleason's form on E8's frames),
    and the coin turns by m N in a clock (Bose et al. 2017's Newtonian phase)."""
    have = {t.name: t for t in ansatze()}
    for name, reaches in SWEEP_ANSATZE.items():
        assert name in have, name
        assert have[name].reaches == reaches, (name, have[name].reaches)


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
    Planck's H0, not a put-in. Its value is not typed in config.py (built from |W(E5)|, whose group order 1920 and
    16 * beth identity live in math/test_universe_count.py::test_the_weyl_group_of_e5_is_1920). It reaches the Hubble
    constant's target."""
    from physics.math import e8
    t = config.setting("universe_combinations")
    assert t.kind == "ansatz"
    assert t.value == e8.weyl_order(5)
    value = {k.arg: k.value for k in _setting_call("universe_combinations").keywords}["value"]
    assert not isinstance(value, ast.Constant), "the value is typed, not built"
    assert "test_target_the_hubble_constant_from_the_package_is_plancks" in t.reaches



def test_the_central_equations_choices_stand_in_the_ledger() -> None:
    """24 Dec: what is put in stands once in the ledger, the mass formula's two sentences and its three loose choices
    too: one ansatz each, its value the sentence of one_formula; the two choices for the quarks beside them."""
    from physics.observer.particles import one_formula as OF
    names = ("nothing_told_apart", "least_moved", "stay_and_step_alike", "three_steps_plus", "ticks_gathered")
    assert tuple(config.setting(n).value for n in names) == (*OF.PUT_IN, *OF.LOOSE)
    assert all(config.setting(n).kind == "ansatz" for n in (*names, "down_quark_in_its_proton", "quark_stretch_by_charge"))



def test_the_formulas_five_choices_can_be_swapped() -> None:
    """24 Dec: each of the mass formula's choices has another value the package can run, and with it a target is lost: three
    generations only, the gluons left still, Koide's two thirds, the charged leptons' ratios (twice)"""
    from fractions import Fraction
    from physics.observer.particles import beside_the_mirror as BM
    from physics.observer.particles import least_moved as LM
    from physics.observer.particles import one_formula as OF
    from physics.observer.particles import three_places as TP

    def reached() -> dict[str, bool]:
        return {"nothing_told_apart": {len(on) for on, _ in TP.consistent_and_alike()} == {3},
                "least_moved": LM.left_still(LM.picked_kind()) == 9,
                "stay_and_step_alike": abs(BM.koide(1) - 2 / 3) < 1e-12,
                "three_steps_plus": OF.miss("leptons") < 1e-4,
                "ticks_gathered": OF.phase("leptons") == Fraction(2, 9)}
    assert set(reached()) == set(OF.LEDGER) and all(reached().values())
    for name in OF.LEDGER:
        with config.override(**{name: config.setting(name).alternatives[0]}):
            assert not reached()[name], name
    assert all(reached().values())


def test_the_quarks_two_choices_can_be_swapped() -> None:
    """24 Dec: with the down quark counted by itself its angle is 650/2601 and not the electron's 2/9; without the
    stretch the down quarks have the charged leptons' two ratios. Back at the defaults the values are as before."""
    from fractions import Fraction
    from physics.observer.particles import day_and_height as DH
    from physics.observer.particles import one_formula as OF
    before = (OF.phase("down"), DH.masses("down"))
    assert before[0] == Fraction(2, 9) == OF.phase("leptons")
    with config.override(down_quark_in_its_proton="itself"):
        assert OF.phase("down") == Fraction(650, 2601)
    with config.override(quark_stretch_by_charge="none"):
        assert all(abs(a / b - 1) < 1e-9 for a, b in zip(DH.masses("down"), DH.masses("leptons")))
    assert (OF.phase("down"), DH.masses("down")) == before


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
