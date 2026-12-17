"""Tests for physics.math.kind: the two weights reproduce the tick's frame, the counts, charges and the drift.

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the modem or the
observer stand in tests/modem/test_particles_modem.py and tests/observer/particles/test_particles_observer.py; here
stays what is math alone.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import kind as P
from physics.math.e8 import ROOTS
from physics.tests.targets import run_module


def test_pauli_by_structure() -> None:
    """Run 2319: every root with a hand occupies five modes at most once each (its weight's representative in {0,1}^5);
    left = 2 or 4 modes, right = 1 or 3: hand = (-1)^N. Two roots in the same mode state (same occupation, same hand,
    at any ring places) never add to a root: no meeting puts two in one state. (Occupations are representatives
    modulo (1,1,1,1,1): overlapping representatives, as Q + d^c -> Lbar, are not a double occupation.)"""
    from collections import Counter
    from physics.math import kind as P
    from physics.math.e8 import ROOTS
    from physics.math.kind import invariants as I
    ps = [p for p in P.all_particles() if p.hand != 0]
    for p in ps:
        I.check_pauli(p)
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == 1) == {2: 50, 4: 50}
    assert Counter(sum(I.occupation(p)) for p in ps if p.hand == -1) == {1: 50, 3: 50}
    rootset = set(ROOTS)
    for a in ps:
        for b in ps:
            if a is not b and a.hand == b.hand and I.occupation(a) == I.occupation(b):
                assert tuple(x + y for x, y in zip(a.root, b.root)) not in rootset


def test_statistics_is_not_a_grading_of_the_bracket() -> None:
    """Run 2322: no nonzero Z2 grading g(a) = <c, a> mod 2 of E8's roots is even on all 40 handless roots (gluons, W, X,
    ring), so none makes the fermions odd: the handless roots span A4 + A4, of odd index 5 in E8. The hand is a Z5
    grading; the swap sign cannot come from it alone."""
    import itertools
    roots = [P.particle(r) for r in ROOTS]
    for c in itertools.product((0, 1), repeat=8):
        if any(c):
            g = [sum(ci * ai for ci, ai in zip(c, p.root)) % 2 for p in roots]
            assert any(gi for gi, p in zip(g, roots) if p.hand == 0)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
