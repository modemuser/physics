"""Tests for physics.particles: the two weights reproduce the tick's frame, the counts, charges and the drift."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

from physics import particles as P
from physics.machine import tick as TK
from physics.e8 import ROOTS


def test_every_root_has_a_name_and_the_counts_are_su5_x_su5() -> None:
    c = Counter(p.name for p in P.all_particles())
    assert c == {"Q": 30, "u^c": 15, "e^c": 5, "d^c": 30, "L": 20, "Qbar": 30, "u": 15, "e": 5, "d": 30, "Lbar": 20,
                 "gluon": 6, "W": 2, "X": 12, "ring": 20}
    reps = Counter((sum(p.force), sum(p.ring)) for p in P.all_particles())
    assert reps == {(2, 1): 50, (-1, 2): 50, (-2, -1): 50, (1, -2): 50, (0, 0): 40}


def test_charges_textbook_and_the_drift() -> None:
    for r in ROOTS:
        p = P.particle(r)
        assert p.charge == p.T3 + p.Y and p.conjugate().charge == -p.charge
        assert p.drift == TK.day_sum(r)
        assert p.conjugate().name != p.name or p.name in ("gluon", "W", "X", "ring")
    F = Fraction                                                       # the textbook hypercharges and isospins
    textbook = {"Q": (F(1, 6), {F(1, 2), F(-1, 2)}), "u^c": (F(-2, 3), {0}), "d^c": (F(1, 3), {0}),
                "L": (F(-1, 2), {F(1, 2), F(-1, 2)}), "e^c": (F(1), {0})}
    for name, (Y, T3s) in textbook.items():
        assert {p.Y for p in P.of(name)} == {Y} and {p.T3 for p in P.of(name)} == T3s
        assert {p.conjugate().name for p in P.of(name)} == {P.CONJUGATE[name]}
    assert {p.charge for p in P.of("e")} == {F(-1)} and {p.charge for p in P.of("u")} == {F(2, 3)}


def test_one_family_of_the_ring() -> None:
    # a 10 at each of the five places; a 5b on each of the ten pairs
    assert sorted(p.places for p in P.of("e^c")) == [(a,) for a in range(5)]
    assert len({p.places for p in P.of("L")}) == 10 and all(len(p.places) == 2 for p in P.of("L"))
    for a in range(5):
        assert Counter(p.name for p in P.all_particles() if p.places == (a,) and sum(p.ring) == 1) == {"Q": 6, "u^c": 3, "e^c": 1}



def test_hand_from_the_z5_grading() -> None:
    """Run 2318: E8's Z5 grading by SU(5) x SU(5), g = 2 sum(force) mod 5, gives the hand: the sixteen kinds of one
    family (Q, u^c, e^c at g = -1; d^c, L at -2) are left, their conjugates right, the gauge roots and the ring 0."""
    from .. import particles as P
    left = {"Q", "u^c", "e^c", "d^c", "L"}
    for p in P.all_particles():
        want = 1 if p.name in left else (-1 if p.name in P.CONJUGATE else 0)
        assert p.hand == want and p.conjugate().hand == -p.hand
    assert sum(p.hand == 1 for p in P.all_particles()) == 100

if __name__ == "__main__":
    for n in ("test_every_root_has_a_name_and_the_counts_are_su5_x_su5", "test_charges_textbook_and_the_drift",
              "test_one_family_of_the_ring", "test_hand_from_the_z5_grading"):
        globals()[n](); print("ok", n)
