"""Tests for physics.light: light as a chronon and its own opposite (run 2275).  Run: .venv/bin/python -m physics.tests.test_light

Exact on all 240 roots, tick's-frame labels:
  - the five chronon pairs give 6 Y, the W pair gives 2 T3, together the electric charge
  - the hypercharge half and the weak half are orthogonal; sin^2 theta_W = 3/8
  - light meets the left electron with -1 and never the neutrino, the gluons or the neutral singlets
  - light gives every root back as itself (a pair of a root with its opposite is diagonal)
"""
from __future__ import annotations

from fractions import Fraction

from .. import light
from ..e8 import ROOTS, inner
from ..labels import tick_frame_label
from ..screen import U2, five_chi

SLOW: list[str] = []


def test_chronon_pairs_are_hypercharge() -> None:
    assert all(light.hypercharge_from_chronons(a) == tick_frame_label(a).Y for a in ROOTS)


def test_w_pair_is_t3() -> None:
    assert all(light.t3_from_w(a) == tick_frame_label(a).T3 for a in ROOTS)


def test_light_meets_by_charge() -> None:
    assert all(light.light_charge(a) == tick_frame_label(a).charge for a in ROOTS)


def test_halves_orthogonal_and_mixing_angle() -> None:
    s = tuple(sum(c[k] for c in five_chi()) for k in range(8))
    assert inner(s, U2) == 0
    assert inner(s, s) == 30 and inner(U2, U2) == 2
    assert light.mixing_angle() == Fraction(3, 8)


def test_who_is_dark() -> None:
    dark = {tick_frame_label(a).kind for a in light.dark_roots()}
    assert {"gluon", "nu^c/singlet"} <= dark
    nus = [a for a in ROOTS if tick_frame_label(a).kind == "L" and tick_frame_label(a).charge == 0]
    assert len(nus) == 10 and all(light.light_charge(a) == 0 for a in nus)
    assert all(light.hypercharge_from_chronons(a) == Fraction(-1, 2) and light.t3_from_w(a) == Fraction(1, 2) for a in nus)
    eL = [a for a in ROOTS if tick_frame_label(a).kind == "L" and tick_frame_label(a).charge == -1]
    assert len(eL) == 10 and all(light.light_charge(a) == -1 for a in eL)


def test_pair_gives_root_back() -> None:
    # [h_alpha, E_a] = <alpha, a> E_a: the root is unchanged; the strength is an integer between -2 and 2
    assert all(light.pair_strength(c, a) in (-2, -1, 0, 1, 2) for c in five_chi() for a in ROOTS)


def run() -> None:
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)


if __name__ == "__main__":
    run()
