"""The alphabet (physics.math.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name.

The observer's part of tests/math/test_alphabet.py (18 Dec: math reads nothing of physics, and a test that reads the
observer stands under tests/observer); the math stays in tests/math/test_alphabet.py."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.math import alphabet as A
from physics.modem.projection.reading_point import reading_point
from physics.tests.targets import run_module


def test_the_letters_and_their_relations() -> None:
    """ℵ = 1, ℷ = ℸ/3 = 10, ℸ = 30, ℶ = 4ℸ = 120; the machine's DAY, YEAR, HOUR are the letters, and the unit labels
    carry the letters' tick counts."""
    from physics.observer import dictionary
    from physics.machine import tick
    from physics.math import counts
    assert (A.ALEPH, A.GIMEL, A.DALETH, A.BETH) == (1, 10, 30, 120)
    assert A.GIMEL * 3 == A.DALETH and 4 * A.DALETH == A.BETH
    assert tick.DAY is A.DALETH and counts.YEAR is A.BETH and counts.HOUR is A.GIMEL
    assert {u.hebrew: u.ticks for u in dictionary.UNITS} == A.LETTERS


def test_the_laws_with_the_ticks_are_one_module() -> None:
    """The old homes call into modem.modulation.tick_laws and give the same numbers."""
    from physics.modem import projection as P
    from physics.modem.modulation import tick_laws as T, windows
    from physics.observer.nuclei import few_body
    from physics.observer import cosmos
    assert windows.energy_gev(A.GIMEL, 1.0) == T.window_energy(A.GIMEL, 1.0) == 3.0
    assert few_body.walk_scale(1.0) == T.walk_scale(1.0)
    assert P.fine_structure(reading_point()) == T.fine_structure(reading_point()) == Fraction(1, 128)
    assert T.fine_structure(Fraction(0)) == Fraction(1, A.BETH)
    assert P.weak_coupling() == T.weak_coupling() == Fraction(1, A.DALETH)
    assert P.strong_coupling() == T.strong_coupling() == Fraction(1, A.GIMEL)
    assert P.body() == T.year() == A.BETH
    assert P.gravitational_coupling(reading_point()) == T.gravitational_coupling(reading_point()) == Fraction(1, 2 ** 127)
    assert cosmos.count(Fraction(1, 2)) == T.universe_count(Fraction(1, 2)) == 16 * A.BETH * 4


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
