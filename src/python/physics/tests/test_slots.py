"""Run 2348: the ten slots, disjointness from products, the layers 1, 3, 6, and the bracket's hop between disjoint
slots (levels -3, -1, 2 with multiplicities 1, 5, 4)."""
from __future__ import annotations

import sys

import numpy as np

from physics import e8
from physics.matter import slots as S


def test_slots_disjointness_and_layers() -> None:
    for rs in (S.neutrinos(), S.protons(), S.neutrons()):
        assert len({S.slot(r) for r in rs}) == 10
        assert all((e8.inner(a, b) == 0) == S.disjoint(S.slot(a), S.slot(b)) for a in rs for b in rs if a != b)
        assert S.layers(rs[0], rs) == [1, 3, 6]


def test_lowest_pair_cost_closes_every_five() -> None:
    E = [S.lowest(S.protons(), n, k=2)[0] for n in range(0, 12)]
    d2 = [E[m + 1] - 2 * E[m] + E[m - 1] for m in range(1, 11)]
    assert max(d2) == d2[4] == d2[9] == 4


def test_links_single_out_the_place_and_its_movers() -> None:
    """Run 2350: shell n has n(n+1) roots; up to n = 5 all have C(n,2) links to the filled (n = 2: the six-fillers 0);
    from n = 6 the new place with its movers (2n roots) keeps C(n,2), the fillers have C(n,2) + C(n-3,3)."""
    from math import comb
    for eight in S.eight_places():
        sh = S.shell_links(eight)
        for n, cnt in enumerate(sh, start=1):
            assert sum(cnt.values()) == n * (n + 1)
            low = sum(v for (t, L), v in cnt.items() if t in ("place", "mover"))
            assert all(L == comb(n, 2) for (t, L) in cnt if t in ("place", "mover"))
            fill = {L for (t, L) in cnt if t in ("six", "three")}
            if n >= 3:
                assert fill == {comb(n, 2) + comb(n - 3, 3)} and low == 2 * n


def test_carrier_rules_that_give_all_eight() -> None:
    """Run 2351: counting only links carried by fillers, or only by places, gives 2, 8, 20, 28, 50, 82, 126, 184."""
    eight = S.eight_places()[0]
    assert S.carrier_closures(eight, ("six", "three")) == [2, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240]
    assert S.carrier_closures(eight, ("place",)) == [2, 6, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240]
    # run 2352: every link carried by a place goes into the new place: a + b = +-h_n with b filled
    from physics import e8
    R = [tuple(r) for r in e8.ROOTS]
    names = {r: S.root_type(r, eight) for r in R}
    filled: list = []
    for n in range(1, 9):
        fset = set(filled)
        shell = [r for r in R if r not in fset and names[r][1] <= set(eight[:n])]
        for a in shell:
            for b in filled:
                c = tuple(x + y for x, y in zip(a, b))
                if c in names and names[c][0] == "place":
                    assert c in (eight[n - 1], tuple(-x for x in eight[n - 1]))
        filled += shell


def main() -> int:
    for t in (test_slots_disjointness_and_layers, test_lowest_pair_cost_closes_every_five,
              test_links_single_out_the_place_and_its_movers, test_carrier_rules_that_give_all_eight):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
