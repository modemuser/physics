"""Tests for physics.particles: the two weights reproduce the tick's frame, the counts, charges and the drift."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

from .. import particles as P, tick as TK
from ..e8 import ROOTS
from ..labels import tick_frame_label


def test_every_root_has_a_name_and_the_counts_are_su5_x_su5() -> None:
    c = Counter(p.name for p in P.all_particles())
    assert c == {"Q": 30, "u^c": 15, "e^c": 5, "d^c": 30, "L": 20, "Qbar": 30, "u": 15, "e": 5, "d": 30, "Lbar": 20,
                 "gluon": 6, "W": 2, "X": 12, "ring": 20}
    reps = Counter((sum(p.force), sum(p.ring)) for p in P.all_particles())
    assert reps == {(2, 1): 50, (-1, 2): 50, (-2, -1): 50, (1, -2): 50, (0, 0): 40}


def test_charges_match_the_ticks_frame_and_the_drift() -> None:
    for r in ROOTS:
        p, l = P.particle(r), tick_frame_label(r)
        assert (p.Y, p.T3, p.charge) == (l.Y, l.T3, l.charge)
        assert p.drift == TK.day_sum(r)
        assert p.conjugate().name != p.name or p.name in ("gluon", "W", "X", "ring")
    assert {p.charge for p in P.of("e")} == {Fraction(-1)} and {p.charge for p in P.of("u")} == {Fraction(2, 3)}


def test_one_family_of_the_ring() -> None:
    # a 10 at each of the five places; a 5b on each of the ten pairs
    assert sorted(p.places for p in P.of("e^c")) == [(a,) for a in range(5)]
    assert len({p.places for p in P.of("L")}) == 10 and all(len(p.places) == 2 for p in P.of("L"))
    for a in range(5):
        assert Counter(p.name for p in P.all_particles() if p.places == (a,) and sum(p.ring) == 1) == {"Q": 6, "u^c": 3, "e^c": 1}


if __name__ == "__main__":
    for n in ("test_every_root_has_a_name_and_the_counts_are_su5_x_su5", "test_charges_match_the_ticks_frame_and_the_drift",
              "test_one_family_of_the_ring"):
        globals()[n](); print("ok", n)
