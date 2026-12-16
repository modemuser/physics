"""Runs 2348 to 2358: the ten slots, disjointness from products, the layers 1, 3, 6, the bracket's hop between disjoint
slots, a linked deuteron core, the table of rules for links, the swap's gain and the Higgs-type relation (physics.observer.nuclei.slots)."""
from __future__ import annotations

import sys

import numpy as np

from physics.math import e8
from physics.observer.nuclei import slots as S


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
    from physics.math import e8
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


def test_the_bracket_hop_between_disjoint_slots() -> None:
    """Run 2348 step 6: on the ten proton roots the hop between disjoint slots has levels 3, 1, -2 (1, 5, 4); with the
    bracket's signs -3, -1, 2 (1, 5, 4), symmetric, 30 nonzero entries. On the neutrino roots the signed hop is 0."""
    pr, nu = S.protons(), S.neutrinos()
    assert S.hop_levels(pr, signed=False) == {3: 1, 1: 5, -2: 4} == S.hop_levels(nu, signed=False)
    assert S.hop_levels(pr, signed=True) == {-3: 1, -1: 5, 2: 4}
    M = S.hop_matrix(pr, signed=True)
    assert int((M != 0).sum()) == 30 and (M == M.T).all()
    assert S.hop_levels(nu, signed=True) == {0: 10} and not S.hop_matrix(nu, signed=True).any()


def test_a_linked_deuteron_core_orders_the_slots() -> None:
    """Run 2349: 30 linked deuterons; for each, the field <a, p0 + n0> takes the values 0 (on 4 slots) and 1 (on 6),
    the hop distance from the core's own slot 1, 3, 6; by both: (0,1) 2, (0,2) 2, (1,0) 1, (1,1) 1, (1,2) 4. The
    two-a-slot closures are 8, 20 by field and 2, 8, 20 by distance, the same for protons and neutrons and every core."""
    cores = S.linked_deuterons()
    assert len(cores) == 30 and all(S.disjoint(S.slot(p), S.slot(n)) for p, n in cores)
    want = {"field": [4, 6], "distance": [1, 3, 6],
            "both": [((0, 1), 2), ((0, 2), 2), ((1, 0), 1), ((1, 1), 1), ((1, 2), 4)]}
    for core in cores:
        for roots, own in ((S.protons(), core[0]), (S.neutrons(), core[1])):
            assert S.core_order(roots, own, core) == want
    assert S.closures_two_a_slot(want["field"]) == [8, 20]
    assert S.closures_two_a_slot(want["distance"]) == [2, 8, 20]
    assert S.closures_two_a_slot([2, 2, 1, 1, 4]) == [4, 8, 10, 12, 20]
    assert S.hopdist(S.protons(), S.protons()[0]) and max(S.hopdist(S.protons(), S.protons()[0]).values()) == 2


def test_the_table_of_rules_for_links() -> None:
    """Run 2352 (results.json): every rule's closures on the first set of eight places; only the two place rules give
    all of 2, 8, 20, 28, 50, 82, 126, 184 (8 of 8); Pauli (into a filled root) gets 4 of 8."""
    prof = S.link_profile(S.eight_places()[0])
    got = {k: S.rule_closures(prof, r) for k, r in S.RULES.items()}
    assert got["into a filled root (Pauli)"] == [2, 8, 20, 40, 70, 112, 168, 184, 240]
    assert got["into an open root"] == [2, 4, 8, 20, 40, 70, 82, 112, 126, 168, 224, 240]
    assert got["into a filled place"] == [2, 8, 20, 40, 70, 112, 168, 240]
    assert got["into a filled filler"] == got["into a filled place or filler"] == [2, 8, 20, 40, 70, 112, 168, 184, 240]
    place = [2, 6, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240]
    assert got["carried by a place"] == got["into the open (new) place"] == place
    magic = [2, 8, 20, 28, 50, 82, 126, 184]
    assert {k: sum(m in v for m in magic) for k, v in got.items()}["carried by a place"] == 8
    assert sum(m in got["into a filled root (Pauli)"] for m in magic) == 4


def test_the_swap_gain_along_a_chain() -> None:
    """Runs 2353 and 2355: one swap_gain. Over all roots it depends on <a, b> only: {-2: 112, -1: 54, 0: 24, 1: 2,
    2: 0}. In the shells of the first eight places (n <= 5) the binding by type and the closures 2, 6, 8, 20, 40, 50,
    70 are run 2353's; filling freely from a deuteron by the greatest binding gives 2, 4, 60, 168, 240 (run 2355)."""
    assert S.gain_by_pairing() == {-2: 112.0, -1: 54.0, 0: 24.0, 1: 2.0, 2: 0.0}
    per, clos = S.binding_closures(S.eight_places()[0], shells=5)
    assert clos == [2, 6, 8, 20, 40, 50, 70]
    assert per[1] == {"place": [2.0], "mover": [2.0], "six": [0.0]}
    assert per[2] == {t: [26.0] for t in ("three", "place", "mover", "six")}
    assert per[3] == {t: [144.0] for t in ("three", "place", "mover", "six")}
    assert per[4] == {"six": [404.0], "mover": [428.0], "three": [404.0], "place": [428.0]}
    lv = S.free_filling()
    assert [c for c, _ in lv] == [2, 2, 56, 108, 72]
    assert [round(b, 4) for _, b in lv[1:]] == [57.0, 28.0, 25.7333, 25.7143]
    assert [sum(c for c, _ in lv[:k]) for k in range(1, 6)] == [2, 4, 60, 168, 240]


def test_the_higgs_type_relation_sits_on_every_linked_deuteron() -> None:
    """Run 2358: between nucleon roots the carriers are 120 ring roots and 10 + 10 W roots (+1, -1); e^c_k + e + nu = 0
    holds on all 30 linked deuterons with disjoint slots, e the charged partner, the place an e^c."""
    assert S.carrier_kinds() == {("ring", "0"): 120, ("W", "1"): 10, ("W", "-1"): 10}
    cores = S.linked_deuterons()
    assert len(cores) == 30 and all(S.higgs_relation_holds(p, n) for p, n in cores)
    p, n = cores[0]
    assert not S.higgs_relation_holds(p, p)


def main() -> int:
    for t in (test_slots_disjointness_and_layers, test_lowest_pair_cost_closes_every_five,
              test_links_single_out_the_place_and_its_movers, test_carrier_rules_that_give_all_eight,
              test_the_bracket_hop_between_disjoint_slots, test_a_linked_deuteron_core_orders_the_slots,
              test_the_table_of_rules_for_links, test_the_swap_gain_along_a_chain,
              test_the_higgs_type_relation_sits_on_every_linked_deuteron):
        t()
        print(f"ok {t.__name__}")
    return 0


def test_the_machine_is_charge_symmetric() -> None:
    """the changer's reflection carries the ten protons onto the ten neutrons, slot by slot, keeping every inner product;
    through the screen they differ by T3 alone: own time -1 (p), -2 (n) (run 2396)"""
    from collections import Counter
    from physics.math import e8
    from physics.observer.nuclei.force import exchange as nf
    from physics.modem import screen
    P, N = list(nf.protons()), list(nf.neutrons())
    assert sorted(S.charge_swap(p) for p in P) == sorted(N) and sorted(S.charge_swap(n) for n in N) == sorted(P)
    pp = Counter(e8.inner(a, b) for i, a in enumerate(P) for b in P[i + 1:])
    nn = Counter(e8.inner(a, b) for i, a in enumerate(N) for b in N[i + 1:])
    assert pp == nn == Counter({1: 30, 0: 15})
    assert {screen.own_time(screen.pi5(p)) for p in P} == {-1} and {screen.own_time(screen.pi5(n)) for n in N} == {-2}


if __name__ == "__main__":
    sys.exit(main())
