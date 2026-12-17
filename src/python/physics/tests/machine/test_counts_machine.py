"""The counts (physics.math.counts, 15 Dec): the whole numbers of the structure, each computed from E8's own objects and
never typed, and every other home of them reading this one.

The machine's part of tests/math/test_counts.py (18 Dec: math reads nothing of physics, and a test that reads the
machine stands under tests/machine); the math stays in tests/math/test_counts.py."""
from __future__ import annotations

import sys

import numpy as np

from physics.tests.targets import run_module
from physics.tests.math.test_counts import _order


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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
