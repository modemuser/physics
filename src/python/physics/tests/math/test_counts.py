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
"""
from __future__ import annotations

import ast
import os
import sys

import numpy as np

from physics.tests.targets import run_module

SLOW: list[str] = []
_PKG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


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


def test_the_day_is_the_order_of_the_tick() -> None:
    """DAY: the smallest t with w^t = 1 on the tick's own matrix (machine.tick.tick_matrix), the same for all 256
    application orders of the nine reflections (CRY-246)."""
    from physics.math import counts as C
    from physics.machine import tick
    from physics.math.e8 import coxeter
    assert C.DAY == _order(tick.tick_matrix()) == tick.tick_order()
    orders = coxeter.all_orders()
    assert len(orders) == 2 ** (C.REFLECTIONS - 1)
    assert {_order(tick.tick_matrix(o)) for o in orders} == {C.DAY}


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


def test_the_links_are_e12s_null_links_and_space_is_three() -> None:
    """LINKS = YEAR/DAY: E12's null links; SPACE = LINKS - 1: E12's complement of E8 has signature (SPACE, 1). Target,
    observed: three directions of space (the storey n = 12, where the complement's signature is (3, 1))."""
    from physics.math import counts as C
    from physics.observer import spacetime
    n = C.RANK + C.LINKS
    assert len(spacetime.null_links(n)) == C.LINKS
    assert spacetime.signature(n) == (C.SPACE, 1)
    assert C.SPACE == 3 and n == 12


def test_the_clocks_are_the_primes_of_the_day() -> None:
    """CLOCKS: the primes dividing the day, (2, 3, 5), their product the day; w^(DAY/p) has order p (the clock of p
    alone)."""
    from physics.math import counts as C
    from physics.machine import tick
    w = tick.tick_matrix()
    assert int(np.prod(C.CLOCKS)) == C.DAY
    assert all(C.DAY % p == 0 and all(p % q for q in range(2, p)) for p in C.CLOCKS)
    assert all(_order(np.linalg.matrix_power(w, C.DAY // p)) == p for p in C.CLOCKS)
    assert (C.CLOCK_OF_TWO, C.CLOCK_OF_THREE, C.CLOCK_OF_FIVE) == C.CLOCKS == (2, 3, 5)


def test_pair_is_the_event_of_two() -> None:
    """PAIR = 2: the order of one reflection (an event done twice gives back what went in), the clock of two; the half
    day DAY/PAIR is two_ticks' HALF, and the tick's half day is the clock of two alone."""
    from physics.math import counts as C, e8
    from physics.modem.modulation import two_ticks
    assert C.PAIR == _order(e8.S[0]) == C.CLOCK_OF_TWO
    assert all(_order(s) == C.PAIR for s in e8.S)
    assert C.HALF_DAY == C.DAY // C.PAIR == two_ticks.HALF and C.HALF_DAY * C.PAIR == C.DAY


def test_hour_families_and_colours_are_the_clock_of_three() -> None:
    """HOUR = DAY/3 (alphabet's ℷ), w^HOUR of order 3. Target, observed: three colours and three families. The hour's
    colour A2 (the gluons) and family A2 (the ring roots on places 1, 2, 3) each have n(n - 1) roots, SU(n) with
    n = COLOURS = FAMILIES; trinification's families take FAMILIES distinct weights."""
    from physics.math import alphabet as A, counts as C
    from physics.modem.translation import trinification as TR
    assert C.FAMILIES == C.COLOURS == C.CLOCK_OF_THREE
    assert C.HOUR == C.DAY // C.CLOCK_OF_THREE == A.GIMEL
    colour, family = TR.quad_part("colour"), TR.quad_part("family")
    assert len(colour) == C.COLOURS * (C.COLOURS - 1) and len(family) == C.FAMILIES * (C.FAMILIES - 1)
    assert len({TR.family_weight(j) for j in range(1, C.FAMILIES + 1)}) == C.FAMILIES


def _reads_counts(path: str, name: str) -> bool:
    """The module imports `name` from physics.math.counts, or imports physics.math.counts and its one module-level assignment to
    `name` holds no literal."""
    tree = ast.parse(open(os.path.join(_PKG, path)).read())
    if any(isinstance(n, ast.ImportFrom) and n.module == "physics.math.counts" and any(a.name == name and a.asname is None
                                                                                 for a in n.names) for n in tree.body):
        return True
    imports = any((isinstance(n, ast.ImportFrom) and (n.module == "physics.math.counts"
                                                      or (n.module == "physics.math" and any(a.name == "counts" for a in n.names))))
                  or (isinstance(n, ast.Import) and any(a.name == "physics.math.counts" for a in n.names)) for n in tree.body)
    values = [n.value for n in tree.body if isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None
              and any(isinstance(t, ast.Name) and t.id == name
                      for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]
    return imports and len(values) == 1 and not any(isinstance(x, ast.Constant) for x in ast.walk(values[0]))


def test_the_homes_of_the_day_and_the_pair_read_counts() -> None:
    """alphabet.DALETH, tick.DAY, modem.demodulation.durations.DAY, modem.modulation.windows.DAY, observer.nuclei.chart_shake.DAY and
    observer.particles.koide_table.PAIR read counts by import (no literal on their line), and are equal to it."""
    from physics.math import alphabet, counts as C
    from physics.machine import tick
    from physics.modem.demodulation import durations
    from physics.modem.modulation import windows
    from physics.observer.nuclei import chart_shake
    from physics.observer.particles import koide_table
    assert alphabet.DALETH == tick.DAY == durations.DAY == windows.DAY == chart_shake.DAY == C.DAY
    assert koide_table.PAIR == C.PAIR
    for path, name in (("math/alphabet.py", "DALETH"), ("machine/tick.py", "DAY"), ("modem/demodulation/durations.py", "DAY"),
                       ("modem/modulation/windows.py", "DAY"), ("observer/nuclei/chart_shake.py", "DAY"),
                       ("observer/particles/koide_table.py", "PAIR")):
        assert _reads_counts(path, name), path


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
