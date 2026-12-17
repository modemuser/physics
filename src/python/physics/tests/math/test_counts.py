"""The counts (physics.math.counts, 15 Dec): the whole numbers of the structure, each computed from E8's own objects and
never typed, and every other home of them reading this one.

The chapter, as tests:
  - RANK, the simple roots: the size of E8's Cartan matrix and the rank of it;
  - REFLECTIONS, affine E8's nodes: the eight simple reflections and the reflection in the highest root;
  - ROOT_COUNT and DIMENSION: E8 has 240 roots and dimension 248 (published: Conway and Sloane, Sphere Packings,
    Lattices and Groups, ch. 4 and 8; Bourbaki, Lie groups ch. VI, planche VII);
  - DAY, the order of the tick: the smallest t with w^t = 1 on the tick's own matrix, for every one of the 256 orders;
  - E8's Coxeter number is the day: h = 30 (published: Bourbaki, planche VII; Humphreys, Reflection Groups 3.18),
    also |roots| / rank;
  - YEAR, the sum of E9's squared marks, four days (the alphabet's ℶ = 4ℸ); LINKS = YEAR/DAY are E12's null links,
    and SPACE = LINKS - 1 the space of E12's complement, signature (SPACE, 1) (observed: three directions of space);
  - CLOCKS, the primes of the day; PAIR, the event of two, the order of one reflection (done twice it gives back what
    went in), the clock of two; HALF_DAY = DAY/PAIR, w^HALF_DAY the clock of two alone;
  - HOUR = DAY/3, w^HOUR the clock of three; FAMILIES and COLOURS, the clock of three: the hour's A2 for colour and for
    family each have n(n - 1) roots with n = 3, and trinification's families take three weights (observed: three
    colours and three families of the standard model);
  - the five homes of the day (alphabet.DALETH, tick.DAY, modem.demodulation.durations.DAY, modem.modulation.windows.DAY, chart_shake.DAY) and
    koide_table.PAIR read counts by import, never a copy.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine, the
modem or the observer stand in tests/machine/test_counts_machine.py, tests/modem/test_counts_modem.py and
tests/observer/test_counts_observer.py; here stays what is math alone.
"""
from __future__ import annotations

import sys

import numpy as np

from physics.tests.targets import run_module


SLOW: list[str] = []


def _order(M: np.ndarray) -> int:
    """The smallest t > 0 with M^t = 1 (computed here, not read from the package)."""
    one = np.eye(len(M), dtype=np.int64)
    X, t = M.copy(), 1
    while not (X == one).all():
        X, t = M @ X, t + 1
    return t


def test_rank_is_the_number_of_simple_roots() -> None:
    """RANK = 8: the size of E8's Cartan matrix, which is invertible (its rank is its size), and one coordinate per
    simple root."""
    from physics.math import counts as C, e8
    assert C.RANK == len(e8.CARTAN) == int(np.linalg.matrix_rank(e8.CARTAN)) == len(e8.THETA) == e8.I8.shape[0]
    assert all(len(r) == C.RANK for r in e8.ROOTS)


def test_reflections_are_affine_e8s_nodes() -> None:
    """REFLECTIONS = 9: the eight simple reflections and s_theta, the reflection in the highest root (affine E8's node
    0), all distinct, each its own inverse."""
    from physics.math import counts as C, e8
    assert C.REFLECTIONS == len(e8.S) == C.RANK + 1
    assert len({s.tobytes() for s in e8.S}) == C.REFLECTIONS
    assert all((s @ s == e8.I8).all() for s in e8.S)


def test_e8_has_240_roots() -> None:
    """Target, published (Conway and Sloane ch. 4, Bourbaki planche VII): E8 has 240 roots. The package's closure of
    the simple roots under the reflections has as many, and ROOT_COUNT is its length."""
    from physics.math import counts as C, e8
    assert C.ROOT_COUNT == len(e8.ROOTS) == len(set(e8.ROOTS)) == 240
    assert all(r @ r == 2 for r in e8.ROOTS)


def test_e8_has_dimension_248() -> None:
    """Target, published: E8's Lie algebra has dimension 248 = 240 roots + rank 8."""
    from physics.math import counts as C
    assert C.DIMENSION == C.ROOT_COUNT + C.RANK == 248


def test_e8s_coxeter_number_is_the_day() -> None:
    """Target, published (Bourbaki planche VII; Humphreys, Reflection Groups and Coxeter Groups 3.18): E8's Coxeter
    number is h = 30, also |roots| / rank. A stated fact: the day (the nine reflections) and E8's Coxeter element (the
    eight simple ones) are different elements of the same order."""
    from physics.math import counts as C, e8
    c = e8.word(range(1, C.REFLECTIONS))
    assert C.COXETER_NUMBER == _order(c) == C.ROOT_COUNT // C.RANK == 30
    assert C.COXETER_NUMBER == C.DAY
    assert not (c == e8.word(range(C.REFLECTIONS))).all()


def test_the_year_is_e9s_squared_marks_and_four_days() -> None:
    """YEAR: the sum of E9's squared marks (node 0's 1 and the highest root's coefficients), which is four days, one on
    each of E12's four null links; alphabet's ℶ is it."""
    from physics.math import alphabet as A, counts as C, e8
    assert C.MARKS == (1,) + tuple(e8.THETA)
    assert C.YEAR == sum(m * m for m in C.MARKS) == C.LINKS * C.DAY == A.BETH


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
