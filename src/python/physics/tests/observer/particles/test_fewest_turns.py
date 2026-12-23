"""A state goes to its other half by the fewest turns that do it, and every such way counts (run 2954). An EQUATION chapter,
written first; it takes the place of two rules, "two turns that commute act as one" and "the step's own is counted in C".

Targets: every charged fermion has a mass (PDG); the equation's nine masses; one form of the equation for all matter.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

CHARGED = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.fewest_turns")


def _f():
    return importlib.import_module("physics.observer.particles.one_formula")


def test_target_every_state_of_matter_reaches_its_other_half() -> None:
    """one turn does it but for one mode of the up quarks, which takes two; none needs three"""
    m = _m()
    assert {s: m.fewest(s) for s in (*CHARGED, "neutrinos")} == {
        "leptons": (1, 1, 1), "down": (1, 1, 1), "up": (1, 1, 2), "neutrinos": (1, 1, 1)}


def test_that_the_two_commute_is_a_result() -> None:
    """all ordered pairs of the eight tried on the mode that one turn leaves: two pairs, each in both orders alike"""
    m = _m()
    assert len(m.ways("up")) == 2 and m.ways_commute("up") and m.orders_agree("up")


def test_that_the_steps_own_turn_is_not_among_them_is_a_result() -> None:
    m = _m()
    assert m.steps_own_turn() not in {i for way in m.ways("up") for i in way}


def test_the_ways_lead_through_the_two_empty_places() -> None:
    """which E8's own mirror exchanges; so none is chosen, and both count"""
    from physics.observer.particles import two_in_one_go as TG
    m = _m()
    assert set(m.ways("up")) == set(TG._joining("up")) and TG.exchange_swaps_the_two_pairs()


def test_target_no_charged_mass_moves() -> None:
    m = _m()
    for s in CHARGED:
        assert m.off_the_rule_of_before(s) < 1e-12, s


def test_target_one_form_for_all_matter() -> None:
    """on the neutrinos too the two brackets may stand in either order"""
    m = _m()
    for delta in (m.Fraction(2, 9), m.Fraction(12, 49), m.Fraction(1, 2)):
        on, off = m.neutrinos_by_order(delta)
        assert max(abs(a - b) for a, b in zip(on, off)) < 1e-9
        assert max(abs(a - b) for a, b in zip(on, m.neutrinos(delta))) < 1e-9


def test_no_sense_is_told() -> None:
    """the step turned round, or the mirror, and C is the same on every state that a mirror takes across"""
    m = _m()
    assert all(m.off_with_a_sense_turned_round(s, which) < 1e-12 for s in CHARGED for which in ("step", "mirror"))


def test_four_are_put_in() -> None:
    put_in = _f().PUT_IN
    assert len(put_in) == 4
    assert not any("commute" in p for p in put_in) and "nothing is told" in put_in[0]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
