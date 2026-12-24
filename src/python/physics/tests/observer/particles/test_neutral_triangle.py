"""The generations' part C as an element of E8 (run 2911). An EQUATION chapter, written first; no mass ratio in it.

    C = 1 + [x, .],    x = sum over three neutral roots r of (e^(i delta) E_r + e^(-i delta) E_-r)/sqrt2

The three step a generation to the next. The element exists; that it cannot be the equation's C is run 2912's.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import run_module

LIKE, MIRRORED = ("L", "e", "u"), ("Q_down", "d", "Q_up")


def _m():
    return importlib.import_module("physics.observer.particles.neutral_triangle")


def test_three_neutral_roots_close_a_triangle() -> None:
    """no charge of any kind, sum nought, each one step of the generation cycle"""
    m = _m()
    assert m.neutral() and m.closes() and m.steps_once()


def test_the_neutrinos_partners_are_made_of_them() -> None:
    """the roots in the partners are these three and their opposites, no other"""
    m = _m()
    assert m.partners_roots() == m.triangle_roots()


def test_each_of_the_three_has_size_one() -> None:
    """(E_r + E_-r)/sqrt2 is of length one; x has length^2 three at every angle"""
    m = _m()
    assert m.lengths() == (1, 1, 1) and all(m.length2(d) == 3 for d in (0.0, 0.2, 1.0, 2.5))


def test_one_plus_x_is_c_on_the_leptons() -> None:
    """1 + sqrt2 cos(delta + 2 pi k/3) on the three modes of L, of e and of u, at any angle"""
    m = _m()
    assert all(m.error(n, d, 1) < 1e-10 for n in LIKE for d in (0.0, 0.2, 1.0, 2.5))


def test_the_quark_doublet_and_the_down_get_the_mirror_image() -> None:
    """1 - sqrt2 cos(delta - 2 pi k/3) on the same modes"""
    m = _m()
    assert all(m.error(n, d, -1) < 1e-10 for n in MIRRORED for d in (0.0, 0.2, 1.0, 2.5))


def test_the_leptons_there_and_back_is_unchanged() -> None:
    assert _m().lepton_round_trip_error() < 1e-10


def test_x_moves_no_carrier() -> None:
    """W, Z, photon and gluons themselves; what the Higgs makes of them it does move (test_one_vacuum)"""
    assert _m().moves_carriers() < 1e-10


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
