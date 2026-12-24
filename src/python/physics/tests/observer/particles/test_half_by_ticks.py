"""Half a mirror counted by its ticks (run 2932): a proposal for the down quarks. A RATIO chapter: it judges no term of the
equation. Target: PDG's down quark masses, the window of phase_power."""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.half_by_ticks")


def test_the_mirrors_turn_is_a_right_angle_and_the_tetrahedrons() -> None:
    m = _m()
    assert m.cosine_of_the_turn() == {"leptons": 0, "down": Fraction(-1, 3), "up": 0}
    assert m.size_squared() == {"leptons": 1, "down": Fraction(3, 2), "up": 1}


def test_the_angles() -> None:
    """a body with halves of unlike colours, its day shared over the three steps; a lepton's as before"""
    assert _m().angles() == {"leptons": Fraction(2, 9), "down": Fraction(160, 961), "up": Fraction(2, 27)}


def test_target_the_charged_leptons() -> None:
    m = _m()
    assert m.miss("leptons") < 1e-4


@expected_failure(lambda: _m().report())
def test_target_the_down_quarks() -> None:
    m = _m()
    assert m.hits("down"), m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
