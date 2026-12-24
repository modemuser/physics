"""A ring root passed from one body to another (run 2835; modem.stack.ring_five.passed).

The picture under test: light is two halves that can sit far apart on the stack; one leaves where it is given off,
and meets the other where it is taken up. On the map what crosses is one neutral ring root (two half-lights, run
2833). Targets are established observation, without a number: light carries energy in whole quanta from one body
to another and leaves their charges alone; it leaves a neutrino alone.
"""
from __future__ import annotations

import sys
from collections import Counter

from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import ring_five as RF
from physics.tests.targets import expected_failure, run_module

BODIES = [v for v in RF.bodies_on_one_charge(8) if RF.rung(v) <= 2]      # at rest, hypercharge +-1: 130
MOVES = [v for v in RF.lattice_vectors(2) if any(v) and RF.on_no_link(v)]


def test_giving_off_a_ring_root_changes_the_rung_and_nothing_on_the_links() -> None:
    """A body less a ring root h: the same four numbers on the links (the same charge, hypercharge, colour and
    mass there), and the rung changed by 1 - <body, h>. From the lowest rung: 40 stay (the body on another corner),
    120 rise one, 40 rise two."""
    from_lowest = Counter()
    for a in BODIES:
        for h in MOVES:
            after = tuple(x - y for x, y in zip(a, h))
            assert RF.address(after)[:4] == RF.address(a)[:4]
            assert RF.rung(after) - RF.rung(a) == 1 - e8.inner(a, h)
            if RF.rung(a) == 0:
                from_lowest[RF.rung(after)] += 1
    assert from_lowest == {0: 40, 1: 120, 2: 40}


def test_target_one_body_drops_a_rung_the_other_rises_one_and_the_energy_is_kept() -> None:
    """Target (established: light carries a whole quantum of energy from one body to another and leaves both
    charges as they were): a ring root h passed from a to b. The energy by the clocks of the two together is kept
    exactly when <a, h> - <b, h> = 2. Such passings exist from every rung above the lowest: a drops one rung
    (<a, h> = 2), b rises one (<b, h> = 0), twelve passes from a to b, and the links of both are untouched."""
    products = {(a, h): e8.inner(a, h) for a in BODIES for h in MOVES}
    drops = Counter()
    for a in BODIES[::3]:
        for b in BODIES[::5]:
            for h in MOVES:
                after_a, after_b, change = RF.passed(a, b, h)
                assert (change == 0) == (products[a, h] - products[b, h] == 2)
                assert change == 12 * (2 - products[a, h] + products[b, h])
                if products[a, h] == 2 and products[b, h] == 0:
                    assert RF.rung(after_a) == RF.rung(a) - 1 and RF.rung(after_b) == RF.rung(b) + 1
                    assert RF.energy_by_clocks(a) - RF.energy_by_clocks(after_a) == 12
                    drops[RF.rung(a)] += 1
    assert drops[1] > 0 and drops[2] > 0 and drops[0] == 0


def test_the_lowest_rung_can_only_take_up() -> None:
    """A body on the lowest rung has no ring root with product two: it cannot give off a quantum; it can take one
    up or change corner. So the lowest rung is a ground."""
    for a in BODIES:
        if RF.rung(a) == 0:
            assert max(e8.inner(a, h) for h in MOVES) == 1


def _neutrinos_pass_too() -> str:
    nu = next(r for r in RF.lattice_vectors(2) if any(r) and P.particle(r).kind == (1, 0, 1)
              and RF.address(r)[:3] != (0, 0, 0))
    n = sum(1 for h in MOVES if e8.inner(nu, h) != 0)
    return "a ring root pushes on a neutrino as on a charged lepton: %d of the 20 have a product with it" % n


@expected_failure(_neutrinos_pass_too)
def test_target_what_passes_leaves_a_neutrino_alone() -> None:
    """Target (established: a neutrino neither gives off nor takes up light): no ring root has a product with a
    neutrino's root."""
    for r in RF.lattice_vectors(2):
        if any(r) and P.particle(r).kind in ((1, 0, 1), (-1, 0, 1)) and RF.address(r)[:3] != (0, 0, 0):
            assert all(e8.inner(r, h) == 0 for h in MOVES)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
