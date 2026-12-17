"""The order of the nine reflections: the obvious or all (run 2775; physics.math.e8.orders). Level 1.

The modem's part of tests/math/e8/test_orders.py (18 Dec: math reads nothing of physics, and a test that reads the modem
stands under tests/modem); the math stays in tests/math/e8/test_orders.py."""
from __future__ import annotations

import sys
from collections import Counter

from physics.machine import tick
from physics.math import e8
from physics.math.e8 import coxeter
from physics.modem import day_sums, readout
from physics.math.e8 import ROOTS
from physics.math.e8 import orders as O
from physics.tests.targets import run_module
from physics.tests.machine.test_orders_machine import _STD


def test_the_label_free_facts_are_the_packages_in_the_standard_order() -> None:
    """The facts read here are the package's own numbers in the standard order (machine.tick, modem.modulation)."""
    f = O.label_free_facts(_STD)
    assert f["order"] == tick.tick_order() == 30
    assert f["rings"] == len(e8.orbits(tick.tick_matrix())) == 23
    assert f["mean square bit"] == readout.mean_square_bit()
    assert O.day_vector(_STD) == day_sums.day_vector()
    assert f["count classes"] == tuple(sorted(Counter(readout.counts(r) for r in ROOTS).items()))
    assert f["ring of nine"] == tuple(sorted(coxeter.ring_lengths_of_nine().items()))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
