"""The tower of seesaws (matter.seesaws): each reading is a function, each claim an experiment (runs 2361 to 2366)."""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

from physics import e8
from physics.matter import seesaws as S
from physics.matter import slots


def test_the_seesaws_carry_the_package_labels() -> None:
    """the readings agree with the one label set: proton and electron, neutron and neutrino, place and right electron"""
    for k in S.all_slots():
        assert S.names(S.proton(k)) == ("Lbar", 1) and S.names(S.electron(k)) == ("L", -1)
        assert S.names(S.neutron(k)) == ("Lbar", 0) and S.names(S.neutrino(k)) == ("L", 0)
    for k, l in S.deuterons():
        assert S.names(S.place(k, l)) == ("e^c", 1) and S.names(S.right_electron(k, l)) == ("e", -1)
    assert S.names(S.w())[0] == "W"


def test_one_w_trades_every_proton_for_its_neutron() -> None:
    assert all(tuple(p + x for p, x in zip(S.proton(k), S.w())) == S.neutron(k) for k in S.all_slots())
    assert S.loop_sign() == {-1}


def test_the_tower_closes_into_su4() -> None:
    assert len(S.deuterons()) == 30
    for k, l in S.deuterons():
        assert len(S.closure(k, l)) == 12                                   # A3 = SU(4): six seesaws
        simple = (S.proton(k), S.w(), S.proton(l))
        assert [[e8.inner(a, b) for b in simple] for a in simple] == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
        assert {s.up for s in S.tower(k, l)} | {s.down for s in S.tower(k, l)} == set(S.closure(k, l))
        n_k, p_l = S.partner(k, l)
        assert S.place(k, l) == tuple(a + b for a, b in zip(n_k, p_l))     # the partner deuteron sits on the same place
        assert S.place(k, l) in set(slots.places())


def test_the_day_product_in_slots() -> None:
    nucleons = list(slots.protons()) + list(slots.neutrons())
    assert all(S.day_product(a, b) == S.day_product_in_slots(a, b) for a, b in itertools.combinations(nucleons, 2))


def test_channels_and_su4_in_the_mean() -> None:
    for b, (deuteron_channel, singlet) in {0: (54, 6), 1: (42, 18), 2: (30, 30)}.items():
        ch = S.channels(b)
        assert ch[(1, 0)] == deuteron_channel and ch[(0, 1)] == singlet
        assert (ch[(1, 0)] + ch[(0, 1)]) / 2 == 30


def test_ground_pulls() -> None:
    assert S.ground_pull(2, 1) == (54.0, (0,))
    assert S.ground_pull(2, 2)[0] == S.ground_pull(2, 0)[0] == 18.0     # like pairs: the singlet sharing a place
    for A, Z in ((3, 1), (3, 2), (4, 2)):
        assert abs(S.ground_pull(A, Z)[0] - 30.524174696) < 1e-8


def test_closed_units_barely_pull_on_each_other() -> None:
    """two helium-4 units: the cross pull is the scalar part only, 3/4 w at best per touching pair (run 2397)"""
    best, worst = S.cross_pull(4, 2)
    assert abs(best - 0.75) < 1e-12 and abs(worst - 0.375) < 1e-12
    assert best < S.ground_pull(4, 2)[0] / 40


def test_the_deuteron_crystal_alternates_in_spin() -> None:
    """k deuterons on touching pixels: ground spin 1, 0, 1 for k = 1, 2, 3, the gains alternate (run 2398, CRY-NEW-186)"""
    c = [S.crystal(k) for k in (1, 2, 3)]
    assert [x["spin"] for x in c] == [1.0, 0.0, 1.0] and [x["degeneracy"] for x in c] == [3, 1, 3]
    assert abs(c[1]["pull_per_pair"] - 30.524174696) < 1e-8 and abs(c[2]["pull_per_pair"] - 16.779860852) < 1e-8
    g = [c[0]["total"], c[1]["total"] - c[0]["total"], c[2]["total"] - c[1]["total"]]
    assert g[2] < g[1] and g[2] > g[0]


def test_lithium7_and_the_gap_at_five() -> None:
    """lithium-7 (three deuterons and a neutron) has spin 1/2 and is the mirror of beryllium-7; a fifth nucleon on
    helium-4 gains only 12.4 w, against 91.6 onto the triton and 50.5 onto lithium-6 (run 2398, CRY-NEW-187)"""
    li7, he5 = S.touching(7, 3), S.touching(5, 2)
    assert li7["spin"] == 0.5 and he5["spin"] == 0.5
    gain = lambda a, b: a["total"] - b["total"]
    assert 12 < gain(he5, S.touching(4, 2)) < 13 and gain(li7, S.touching(6, 3)) > 4 * gain(he5, S.touching(4, 2))


def main() -> int:
    for t in (test_the_seesaws_carry_the_package_labels, test_one_w_trades_every_proton_for_its_neutron,
              test_the_tower_closes_into_su4, test_the_day_product_in_slots, test_channels_and_su4_in_the_mean,
              test_ground_pulls, test_closed_units_barely_pull_on_each_other,
              test_the_deuteron_crystal_alternates_in_spin,
              test_lithium7_and_the_gap_at_five):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0



if __name__ == "__main__":
    sys.exit(main())
