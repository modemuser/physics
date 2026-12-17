"""The counts: the whole numbers of the structure, each computed from E8's own objects, never typed (15 Dec).

    RANK            len(CARTAN)                     the simple roots: one coordinate each, the size of E8's Cartan matrix
    REFLECTIONS     len(S)                          affine E8's nodes: the eight simple reflections and s_theta (node 0)
    ROOT_COUNT      len(ROOTS)                      the roots: the closure of the simple roots under the reflections
    DIMENSION       ROOT_COUNT + RANK               E8's Lie algebra: one direction per root and per simple root
    DAY             order of s_0 s_1 ... s_8        the tick, the nine reflections once each (every one of the 256
                                                    orders is conjugate, CRY-246, so any order counts the same day)
    COXETER_NUMBER  order of s_1 ... s_8            E8's Coxeter element: a different element of the same order as the
                                                    day (h = |roots|/rank)
    MARKS           (1,) + THETA                    E9's marks: node 0's one and the highest root's coefficients
    YEAR            sum of the squared marks        four days (the alphabet's ℶ)
    LINKS           YEAR / DAY                      the year's four days, one frame on each of E12's null links
    SPACE           LINKS - 1                       E12's complement of E8 has LINKS = n - 8 null links and signature
                                                    (n - 9, 1): SPACE directions of space
    CLOCKS          the primes of the day           the clocks of two, three and five (w^(DAY/p) is the clock of p
                                                    alone); CLOCK_OF_TWO, CLOCK_OF_THREE, CLOCK_OF_FIVE
    PAIR            order of one reflection         the event of two: done twice it gives back what went in
    HALF_DAY        DAY / PAIR                      w^HALF_DAY is the clock of two alone
    HOUR            DAY / CLOCK_OF_THREE            the alphabet's ℷ; w^HOUR the clock of three
    FAMILIES        CLOCK_OF_THREE                  the fused hour turns the three families (trinification's family A2)
    COLOURS         CLOCK_OF_THREE                  and the three colours (its colour A2) alike

That LINKS are E12's null links and SPACE its three directions is the observation n = 12 (three directions of space),
checked in tests/observer/test_counts_observer.py against spacetime's null links and signature; it is not derived here.

This module reads E8 (physics.math.e8) and nothing else of the package; the alphabet reads its durations from here
(physics.sides puts both with the math). Tests: tests/math/test_counts.py; against the tick, the modem and the
observer in tests/machine/test_counts_machine.py, tests/modem/test_counts_modem.py and tests/observer/test_counts_observer.py.
"""
from __future__ import annotations

from physics.math import e8

RANK: int = len(e8.CARTAN)
REFLECTIONS: int = len(e8.S)
ROOT_COUNT: int = len(e8.ROOTS)
DIMENSION: int = ROOT_COUNT + RANK

DAY: int = e8.matrix_order(e8.word(range(REFLECTIONS)))
COXETER_NUMBER: int = e8.matrix_order(e8.word(range(1, REFLECTIONS)))

MARKS: tuple[int, ...] = (1,) + tuple(e8.THETA)
YEAR: int = sum(m * m for m in MARKS)
LINKS: int = YEAR // DAY
SPACE: int = LINKS - 1


def _primes(n: int) -> tuple[int, ...]:
    """The primes dividing n, in order."""
    return tuple(p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p)))


CLOCKS: tuple[int, ...] = _primes(DAY)
CLOCK_OF_TWO, CLOCK_OF_THREE, CLOCK_OF_FIVE = CLOCKS

PAIR: int = e8.matrix_order(e8.S[0])
HALF_DAY: int = DAY // PAIR
HOUR: int = DAY // CLOCK_OF_THREE
FAMILIES: int = CLOCK_OF_THREE
COLOURS: int = CLOCK_OF_THREE
