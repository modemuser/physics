"""Every bracket's address: four numbers on the links, five on the corners (run 2831; modem.stack.ring_five.address).

The links read a vector's hypercharge, weak isospin and colour (run 2817); the corners are its products with the five
right-handed charged leptons, in the order the tick turns them (run 2830). Together they are the whole vector. No
measured number is a target. Whole-number arithmetic: the module is quick.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from itertools import product

from physics.machine import tick
from physics.math import e8
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def test_an_address_is_nine_whole_numbers_with_one_sum_rule() -> None:
    """On every root: four whole numbers on the links (x_1, x_2, x_3, x_4), five on the corners (c_1 .. c_5), and
    c_1 + .. + c_5 = 2 (x_1 + x_2 + x_3) + 3 x_4, which is -6 times the hypercharge. The 240 addresses differ."""
    seen = set()
    for r in ROOTS:
        a = RF.address(r)
        assert len(a) == 9 and all(isinstance(k, int) for k in a)
        assert sum(a[4:]) == 2 * (a[0] + a[1] + a[2]) + 3 * a[3]
        seen.add(a)
    assert len(seen) == 240


def test_every_whole_address_with_the_sum_rule_is_a_bracket() -> None:
    """Nothing else is asked: any four whole numbers on the links and any four on the first four corners (the fifth
    by the sum rule) are the address of exactly one vector of E8's lattice, a whole sum of roots. Checked on the
    6561 addresses with entries -1, 0, 1 and on the eight unit addresses."""
    for free in product((-1, 0, 1), repeat=8):
        a = RF.complete_address(free[:4], free[4:])
        v = RF.from_address(a)
        assert all(isinstance(k, int) for k in v) and RF.address(v) == a
    for i in range(8):
        unit = tuple(int(i == j) for j in range(8))
        assert RF.address(RF.from_address(RF.complete_address(unit[:4], unit[4:]))) == RF.complete_address(unit[:4], unit[4:])


def test_the_length_reads_in_the_nine_numbers() -> None:
    """|v|^2 = (c_1^2 + .. + c_5^2) - (c_1 + .. + c_5)^2 / 6 + x_4^2 / 2 + the spread of x_1, x_2, x_3 about their
    mean, on every vector up to length^2 4 (2401)."""
    for v in RF.lattice_vectors(4):
        assert RF.address_length_squared(RF.address(v)) == e8.inner(v, v)


def test_the_tick_turns_the_links_and_moves_the_corners_one_on() -> None:
    """On every root the tick acts on the address as n_1 -> n_2 -> n_3 -> n_1, n_4 -> n_1 + n_2 + n_3 - n_4 on the
    links (run 2816) and c_j -> c_(j+1) on the corners. Thirty ticks: back."""
    w = tick.tick_matrix()
    for r in ROOTS:
        a = RF.address(r)
        b = RF.address(tuple(int(x) for x in S._apply(w, r)))
        assert b[:4] == tuple(int(x) for x in S.turned(a[:4])) and b[4:] == a[8:] + a[4:8]


def test_where_the_240_roots_sit_on_the_corners() -> None:
    """By the corners alone (sorted): on no corner, 8: the W's two and the six gluons, which live on the links
    only. Equally on all five, +-1 each, 12: the X-like twelve. One corner up and one down, 20: the neutral ring
    roots, on no link. The right-handed charged leptons (1,1,1,1,2) and their opposites, 10. The other 190 on one
    to four corners with 0 and +-1."""
    shapes = Counter(tuple(sorted(RF.address(r)[4:])) for r in ROOTS)
    assert shapes[(0, 0, 0, 0, 0)] == 8
    assert shapes[(1, 1, 1, 1, 1)] == shapes[(-1, -1, -1, -1, -1)] == 6
    assert shapes[(-1, 0, 0, 0, 1)] == 20
    assert shapes[(1, 1, 1, 1, 2)] == shapes[(-2, -1, -1, -1, -1)] == 5
    for n, count in ((1, 30), (2, 30), (3, 20), (4, 15)):
        assert shapes[tuple([0] * (5 - n) + [1] * n)] == shapes[tuple([-1] * n + [0] * (5 - n))] == count
    assert sum(shapes.values()) == 240 and len(shapes) == 14


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
