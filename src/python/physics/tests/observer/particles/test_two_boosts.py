"""The boost's own chronon, its size by reading alike, and two boosts on one line (run 2973). An EQUATION chapter,
written first; the owner's: is this SU(2) our chronon again; work it out; build it in.

Targets: E8 beside one root's SU(2) is E7, 248 = (3, 1) + (1, 133) + (2, 56) (Dynkin 1952); velocities along one line
join as (u + v)/(1 + u v) (Einstein 1905).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

import sympy as sp

from physics.math import alphabet
from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
QUARKS = ("down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.two_boosts")


# ------------------------------------------------------------------------------------------------ the chronon

def test_target_the_boost_has_two_partners_and_the_three_close() -> None:
    m = _m()
    assert m.partners_found() == (1, 1) and m.off_closing() < 1e-8


def test_target_beside_it_stands_e7() -> None:
    """3 + 133 + 2 x 56"""
    m = _m()
    assert m.beside() == 133 and m.pairs() == 56 and 3 + m.beside() + 2 * m.pairs() == 248


def test_it_is_of_a_roots_kind() -> None:
    """length squared 2, and its partner's first three powers have the ranks of a root's"""
    m = _m()
    assert abs(m.length_squared() - 2) < 1e-9
    assert m.ranks_of_the_partner() == m.ranks_of_a_root() == (58, 1, 0)


def test_it_joins_the_middle_generation_to_the_lightest_and_leaves_the_heaviest() -> None:
    """both halves of electron, down and up quark"""
    for s in SECTORS:
        for onto_the_lightest, heaviest_moved in _m().partner_on_matter(s):
            assert abs(onto_the_lightest - 1) < 1e-8 and heaviest_moved < 1e-8


def test_the_charge_the_w_and_the_gluons_do_not_see_it() -> None:
    m = _m()
    assert m.unseen_by("gluon") and m.unseen_by("W") and m.unseen_by("charge")
    assert m.charge_along_it() < 1e-9


# ------------------------------------------------------------------------------------------------ the size

def test_the_size_is_the_boost_after_which_two_counts_read_alike() -> None:
    """a e^-phi = b e^phi has one answer, and it is the modem's projection of the two"""
    a, b, phi = sp.symbols("a b phi", positive=True)
    (x,) = sp.solve(sp.Eq(a / phi, b * phi), phi)
    assert sp.simplify(x ** 2 - a / b) == 0
    projection = importlib.import_module("physics.modem.projection")
    for p, q in ((18, 9), (20, 15), (27, 3), (9, 4)):
        assert _m().squared_stretch_to_alike(p, q) == Fraction(p, q) == 1 / projection.from_counts(q, p).N


def test_the_package_s_stretch_is_that_boost() -> None:
    rule, m = importlib.import_module("physics.observer.particles.one_rule_two_loops"), _m()
    assert [rule.stretch(s) for s in SECTORS] == [1, 3, Fraction(3, 2)]
    for s in SECTORS:
        assert rule.stretch(s) ** 2 == m.squared_stretch_to_alike(*rule.counts("charge", s))


def test_the_put_in_names_two_counts_and_no_rule() -> None:
    put_in = importlib.import_module("physics.observer.particles.day_and_height").PUT_IN
    assert len(put_in) == 1 and "rule" not in put_in[0] and "electron" in put_in[0]


# ------------------------------------------------------------------------------------------------ two boosts on one line

def test_the_angle_alone_is_a_boost_of_the_pair() -> None:
    """exact: sum 2 (sqrt2 - cos d), difference 2 sqrt3 sin d, for every angle d"""
    d = sp.symbols("d", real=True)
    light, middle = (sp.sqrt(2) + 2 * sp.cos(d + alphabet.turn_exact() * k / 3) for k in (1, 2))
    total, apart = _m().sum_and_difference(d)
    assert sp.simplify(sp.expand_trig(light + middle - total)) == 0
    assert sp.simplify(sp.expand_trig(middle - light - apart)) == 0


def test_target_the_two_join_by_einsteins_law() -> None:
    """the angle's speed and the charge's, the other way, give the package's middle and lightest mass"""
    boost, m = importlib.import_module("physics.observer.particles.boost_of_the_wheel"), _m()
    for s in SECTORS:
        u, v = m.speed_of_the_angle(s), float(m.speed_of_the_charge(s))
        joined = (u - v) / (1 - u * v)
        _, light, middle = boost.masses(s)
        assert abs(((1 + joined) / (1 - joined)) ** 2 / (middle / light) - 1) < 1e-9


def test_the_charges_speeds_are_shares_of_the_second_loops_sums() -> None:
    assert [_m().speed_of_the_charge(s) for s in SECTORS] == [0, Fraction(1, 2), Fraction(1, 5)]


def test_the_rapidities_add_up() -> None:
    boost, m = importlib.import_module("physics.observer.particles.boost_of_the_wheel"), _m()
    for s in SECTORS:
        _, light, middle = boost.masses(s)
        assert abs(m.log_middle_over_light(s) - math.log(middle / light)) < 1e-9


def test_nothing_is_left_to_choose_in_it() -> None:
    """the straight line is the least: turned against each other the two give more"""
    m = _m()
    for s in QUARKS:
        straight = m.log_middle_over_light(s)
        assert abs(m.log_when_tilted(s, 0.0) - straight) < 1e-9
        assert all(m.log_when_tilted(s, t) > straight for t in (0.1, 0.5, 1.0, 2.0, 3.0))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
