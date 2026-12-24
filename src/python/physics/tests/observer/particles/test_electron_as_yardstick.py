"""The electron is what every body is compared with (run 2970). An EQUATION chapter, written first; the owner's: the
electron can stay on its own and is the measuring yardstick, so let us compare with it.

Targets: a hydrogen atom has no charge (|q_p + q_e| below 1e-21 e, PDG), so a proton's charge is an electron's turned over.
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.observer.particles.electron_as_yardstick")


def test_target_a_protons_body_is_an_electrons_turned_over() -> None:
    """the whole vector and not the charge only, of the down quark's generation, in all 81; the neutron's never"""
    m = _m()
    assert m.turned_over_electrons("proton") == (81, 81) and m.turned_over_electrons("neutron") == (0, 81)


def test_target_a_hydrogen_atom_adds_up_to_nothing() -> None:
    """up, up, down and an electron"""
    assert _m().atoms_that_add_up_to_nothing() == 81


def test_what_the_day_counts_for_a_down_quark_is_the_electron() -> None:
    m = _m()
    assert m.counted_is_the_electron("down") and m.counted_is_the_electron("leptons") and not m.counted_is_the_electron("up")


def test_a_down_quark_tells_the_electrons_apart_and_an_up_quark_does_not() -> None:
    """E9's form of a quark with the three generations' electrons"""
    m = _m()
    assert m.form_with_the_electrons("down") == {(-2, 2, 2)} and m.form_with_the_electrons("up") == {(-2, -2, -2)}
    assert m.tells_the_electron_of_its_proton()


def test_the_electron_is_the_one_that_is_steady_only() -> None:
    """the generations' part left out; so all of its second loop is its steady part"""
    assert _m().steady_only() == ("leptons",)


def test_one_yardstick_for_all_three() -> None:
    """the second loop's counts: the electron's first, the body's own second"""
    loops = importlib.import_module("physics.observer.particles.one_rule_two_loops")
    assert {loops.counts("second loop", s)[0] for s in ("leptons", "down", "up")} == {_m().yardstick()} == {24}
    assert [loops.stretch(s) for s in ("leptons", "down", "up")] == [1, 3, Fraction(3, 2)]


def test_the_put_in_says_the_electron() -> None:
    put_in = importlib.import_module("physics.observer.particles.day_and_height").PUT_IN
    assert len(put_in) == 1 and "with the electron" in put_in[0] and "whole" not in put_in[0]


def test_what_has_no_steady_part_has_no_height() -> None:
    """a neutron, a neutrino, a Higgs: against the electron the modem's rule gives no finite one"""
    m = _m()
    assert m.steady_of_neutral_roots() == {0} and m.height_of(Fraction(0)) == math.inf and m.height_of(Fraction(24)) == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
