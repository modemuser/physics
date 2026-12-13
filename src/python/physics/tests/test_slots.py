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


def main() -> int:
    for t in (test_slots_disjointness_and_layers, test_lowest_pair_cost_closes_every_five):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
