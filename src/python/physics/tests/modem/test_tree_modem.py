"""The tree of the tick and the bit (run 2778, the owner 16 Dec: "it's more like a tree. You start with a tick and it creates a
bit. And then you have a tick and a bit, and then you can combine them again and again and again, and out pops all of
physics"). LEVEL 1 (laws and guards, fast; nothing measured).

The modem's part of tests/math/test_tree.py (18 Dec: math reads nothing of physics, and a test that reads the modem
stands under tests/modem); the math stays in tests/math/test_tree.py."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.math import cube as C
from physics.tests.targets import run_module


def test_the_package_forces_the_line() -> None:
    """Target (rule: the machine only ticks): the package's bits are counts of ticks, so the bit is not a second unit.
    Every root's day reads E empty ticks and Q ticks with a bit, E + Q = 30, and omega = Q/30 is a pure fraction; c,
    hbar and k_B span the kernel of the projection onto the tick with index 1 (cube.kernel_index_of_the_counts); the
    walk's mass is (pi/2) flips per tick, a count per tick. The two-axis tree is the line with the bit's place
    labelled (entropy against number), the SI's k_B; the bit lands on the line's 1, tick^0 (the owner, 18 Dec:
    first 0, then the 1)."""
    from physics.math.counts import DAY
    from physics.math.e8 import ROOTS
    from physics.math import tree
    from physics.modem import readout
    for r in ROOTS:
        e, q = readout.counts(r)
        assert e + q == DAY and isinstance(Fraction(q, DAY), Fraction)
    assert C.kernel_index_of_the_counts() == 1
    assert {n.cell: n.generation for n in tree.tick_tree(1)}[tree.on_the_line((0, 1))] == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
