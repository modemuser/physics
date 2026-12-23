"""What part of its whole a quark is, and which way round the generations' boost goes (run 2965). An EQUATION chapter,
written first; the owner's: build it in.

Targets: the electric charges 1, 1/3, 2/3 in size (Gell-Mann 1964) as the only shares E8 allows; the parts of the proton's
light-like momentum add up to one (Feynman 1969).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

F = Fraction
QUARKS = ("up", "down")
SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.part_of_a_whole")


def _boost():
    return importlib.import_module("physics.observer.particles.boost_of_the_wheel")


def test_two_charges_do_not_tell_colours_or_halves_apart() -> None:
    assert _m().charges_that_may_be_a_share() == 2


def test_target_every_one_of_them_gives_the_same_shares() -> None:
    """against the electron's: 1/3 for a down quark, 2/3 for an up quark, in every generation, which was not asked for"""
    assert _m().shares_by_charge() == {"leptons": {F(1)}, "down": {F(1, 3)}, "up": {F(2, 3)}}


def test_the_boost_has_these() -> None:
    assert all(_m().shares_by_charge()[s] == {_boost().share(s)} for s in SECTORS)


def test_the_number_of_quarks_is_no_such_charge() -> None:
    """0 on an electron, a third on every quark: no direction of E8 reads that"""
    assert not _m().is_a_charge({"leptons": F(0), "down": F(1, 3), "up": F(1, 3)})
    assert _m().is_a_charge({"leptons": F(-1), "down": F(-1, 3), "up": F(2, 3)})


def test_target_the_parts_of_the_larger_light_like_part() -> None:
    """the proton has 18 and 9, as the electron; of the 18 an up quark has 4/9, a down quark 1/9, one in all"""
    m = _m()
    assert m.light_like_parts("leptons") == m.light_like_parts("proton") == (18, 9)
    assert m.parts_of_the_larger() == {"up": {F(4, 9)}, "down": {F(1, 9)}}


def test_a_light_generation_is_all_in_the_down_quark() -> None:
    """(larger, smaller) part along the proton for the heaviest and each light way round the three generations: the light
    ones have equal parts, the down quark has them whole and the up quark none, so no share of a part is the boost's factor"""
    assert _m().parts_round_the_generations() == {"proton": ((30, 3), (12, 12)), "down": ((-18, -3), (12, 12)),
                                                  "up": ((24, 3), (0, 0))}


def test_five_ticks_swap_the_parts_and_not_the_generations() -> None:
    """the wheel comes back every five ticks of sixty, the same way round every time"""
    m = _m()
    assert m.ticks_that_bring_the_wheel_back() == tuple(range(0, 61, 5))
    assert m.ticks_that_turn_the_wheel_over() == ()


def test_an_exchange_of_two_generations_turns_the_wheel_over() -> None:
    """so the angle and the boost turned over together change no mass: one sign, the one against the other, is left"""
    m = _m()
    assert all(m.exchange_turns_the_wheel_over(i) for i in range(3))
    assert all(m.off_when_both_are_turned_over(s) < 1e-9 for s in SECTORS)


def test_the_sign_in_use_makes_the_masses_add_up_to_less() -> None:
    """at A = 1: without the boost, with it, with it the other way round"""
    for q in QUARKS:
        without, used, other = _m().sums(q)
        assert used < without < other


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
