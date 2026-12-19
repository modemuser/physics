"""The order of the nine reflections: the obvious or all (run 2775; physics.math.e8.orders). Level 1.

The owner (16 Dec): "the order of 9 reflections. Why did we pick that one? One of our main tenets, how we build this
structure in the framework, is either the obvious or all."

The tick is w = the nine reflections of E9's diagram once each. Orders that agree on the direction of each of the
diagram's eight joins give the same w (CRY-258), so there are 2^8 = 256 ticks, one per orientation of E9's tree. The
package uses "out from the hub", machine.tick.order_in_use() = (4, 2, 3, 5, 1, 6, 7, 8, 0) as applied.

The chapter, as targets first:
  1. "All": every label-free fact the package tests in the standard order holds in all 256 orders (a sample of the
     machine's and the modem's facts that read only counts, rings or bits; orders.label_free_facts says where each
     one is tested in the standard order).
  2. "All", for names: every tick is the standard one turned by an element g that fixes theta and keeps the form,
         w_o = g w g^-1,   g theta = theta,   bits_o(a) = bits(g^-1 a),
     so the dictionary carried with g (the name of a in order o is the standard name of g^-1 a) holds in every order
     against the charges the order's own tick reads (Y = -(E + O)/6, T3 = (E - O)/30, Q = T3 + Y, colour on the
     carrier of three). The dictionary AS WRITTEN reads its names off fixed directions (math.kind's CS5, CSB5), not
     off w: where it does not move with g is where the order is put in.
  3. "Obvious": the orders the diagram names by its shape alone (the bipartite element of Steinberg and Kostant;
     a single source or a single sink at one node: out from the hub, in to the closing node, the literal
     s_0 ... s_8 which is out from node 8), and what each changes against the standard order.
  4. The bit of size two: the 60 roots on theta's rings are Q and Qbar; under the order the name follows g; the
     reversed order inverts the tick, keeps the rings and the names, and runs the stack's level the other way.

Run: python -m physics.tests.math.e8.test_orders

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the machine, the
modem or the observer stand in tests/machine/test_orders_machine.py, tests/modem/test_orders_modem.py and
tests/observer/test_orders_observer.py; here stays what is math alone.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import kind
from physics.math.e8 import THETA, Root
from physics.math.e8 import orders as O
from physics.tests.targets import run_module


_ALL = list(O.orientations())


def test_the_split_by_the_sign_of_the_signed_day_vector() -> None:
    """Batch 12's 96 / 160 (CRY-1100) is the sign of b_T against an orientation of the tick's objects; the split the
    order itself carries is the stack's sign, 128 / 128, an order against its reverse. Under either sign the names
    carried by g do not change: theta and its rings (and -theta's ring) keep their carried kinds in all 256."""
    assert Counter(O.stack_sign(o) for o in _ALL)[1] == 128
    k_theta = kind.particle(Root(THETA)).kind
    k_neg = kind.particle(Root(-x for x in THETA)).kind
    for o in _ALL:
        p_ring, m_ring = O.theta_rings(o)
        assert len(p_ring) == 30 and len(m_ring) == 30
        assert all(O.carried_kind(r, o) == k_theta for r in p_ring)
        assert all(O.carried_kind(r, o) == k_neg for r in m_ring)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
