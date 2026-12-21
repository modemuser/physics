"""What a rung is (run 2830; modem.stack.ring_five.rung, corner_and_rest).

Run 2829 found ladders: brackets with the same charges have one mass on the links and energies a step of 12 apart.
This file states what a rung is: how unevenly the bracket's sum sits on the five corners of the pentagon. The
machine does nothing different on a higher rung: the tick turns the spread one corner on and keeps the rung, and so
does every join inside the bracket. Whole-number arithmetic only, so the module is quick.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.machine import tick
from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.tests.targets import run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]


def test_a_body_is_six_spread_over_the_five_corners() -> None:
    """The bodies at rest with hypercharge +-1 up to length^2 8 (290 vectors). Each has five whole products with the
    five right-handed charged leptons of its sign, one a corner: they add to six, and |v|^2 is the sum of their
    squares less six. So the rung, k = (|v|^2 - 2)/2 = (sum of squares - 8)/2, is how unevenly the six sit on the
    five corners: rung 0 the evenest, (1,1,1,1,2); rung 1 (0,1,1,2,2); rung 2 (0,0,2,2,2) or (0,1,1,1,3); rung 3
    (0,0,1,2,3) or (-1,1,2,2,2)."""
    shapes = {k: Counter() for k in range(4)}
    for v in RF.bodies_on_one_charge(8):
        c = RF.spread(v)
        assert sum(c) == 6 and e8.inner(v, v) == sum(x * x for x in c) - 6
        assert RF.rung(v) == (sum(x * x for x in c) - 8) // 2
        shapes[RF.rung(v)][tuple(sorted(c))] += 1
    assert shapes == {0: {(1, 1, 1, 1, 2): 10}, 1: {(0, 1, 1, 2, 2): 60},
                      2: {(0, 0, 2, 2, 2): 20, (0, 1, 1, 1, 3): 40},
                      3: {(0, 0, 1, 2, 3): 120, (-1, 1, 2, 2, 2): 40}}


def test_a_corner_holding_two_is_a_lepton_there_with_a_part_on_no_link_beside_it() -> None:
    """Where a corner holds exactly two, the body is the right-handed charged lepton on that corner plus a rest at
    right angles to it, on no link (no charge of any kind, no mass on the links), of length^2 twice the rung: the
    rung's energy 12 k is all the rest's. As many such readings as corners holding two: one on rung 0, two on rung
    1, none to three above. The 40 bodies with three on one corner have none."""
    for v in RF.bodies_on_one_charge(8):
        ways = RF.corner_and_rest(v)
        assert len(ways) == RF.spread(v).count(2)
        for r, w in ways:
            assert P.particle(r).kind in ((-2, 0, 2), (2, 0, 2)) and e8.inner(r, w) == 0
            assert e8.inner(w, w) == 2 * RF.rung(v) and RF.on_no_link(w)
            assert RF.energy_by_clocks(w) == 12 * RF.rung(v)


def test_the_machine_does_nothing_different_on_a_higher_rung() -> None:
    """The tick carries a body on rung k to a body on rung k (it keeps every length) and turns its spread one
    corner on, as on the lowest rung. A join of two frames inside a bracket keeps the bracket's sum and so its rung. The rung
    changes only by what is put into the bracket or taken out of it."""
    w = tick.tick_matrix()
    bodies = set(RF.bodies_on_one_charge(8))
    for v in bodies:
        moved = tuple(int(x) for x in S._apply(w, v))
        assert moved in bodies and RF.rung(moved) == RF.rung(v)
        c, d = RF.spread(v), RF.spread(moved)
        assert d == c[-1:] + c[:-1] or d == c[1:] + c[:1]
    for a in ROOTS[:40]:
        for b in ROOTS:
            if e8.inner(a, b) == -1:
                joined = tuple(x + y for x, y in zip(a, b))
                assert e8.inner(joined, joined) == e8.inner(a, a) + e8.inner(b, b) + 2 * e8.inner(a, b)


def test_the_neutral_atom_is_all_rung() -> None:
    """A bracket on no link (the neutral atom of run 2823: a proton's quarks and a left-handed electron) has no
    corner part at all: its mass on the links is 0 and all it shows is its rung, energy 12 times half its
    length^2: 0, 12 or 24 for hydrogen with nothing between."""
    neutral = [v for v in RF.lattice_vectors(8) if RF.on_no_link(v)]
    assert Counter(e8.inner(v, v) for v in neutral) == {0: 1, 2: 20, 4: 30, 6: 60, 8: 60}
    for v in neutral:
        assert RF.energy_by_clocks(v) == 6 * e8.inner(v, v)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
