"""The bottom of the nucleus (observer.nuclei.day_split): one day convention, the charge from the day, the three parts of a
nucleon's day, the two spreads."""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.math import e8
from physics.math import kind as P
from physics.observer.nuclei import census as LN
from physics.observer.nuclei import day_split as DS
from physics.observer.nuclei.force import exchange as nf
from physics.observer.nuclei import slots as S


def test_charge_from_the_day_on_all_roots() -> None:
    for p in P.all_particles():
        assert DS.charge(p.root) == Fraction(p.charge), p


def test_nucleon_and_lepton_days_split_15() -> None:
    o = LN.nucleus_objects()
    for key, c2 in (("protons", Fraction(15, 13)), ("electrons", Fraction(15, 13)), ("neutrons", 0), ("neutrinos", 0)):
        for r in o[key]:
            c, a = DS.parts(r)
            assert abs(c * c - float(c2)) < 1e-12
            assert abs(c * c + a * a + 36 / 5 - 15) < 1e-12          # the rest is 36/5 for every one of them
            assert sum(x * x for x in DS.day(r)) == 15
    for h in o["places"]:
        assert DS.eo(h) == (-3, -3) and DS.charge(h) == 1


def test_spreads() -> None:
    assert abs(DS.watson_fcc() - 1.3446611832) < 1e-9
    # free spread: g(0) - g(neighbour) = 1 (in units of g(0): 1/W)
    assert abs((1 - DS.spread(0.0, (1, 1, 0))) * DS.watson_fcc() - 1) < 2e-3
    # taken in at every second pixel: neighbour weight 0.0523 (8 Dec)
    assert abs(DS.spread(0.5, (1, 1, 0)) - 0.0523) < 5e-4


def _nucleons():
    P, N = list(nf.protons()), list(nf.neutrons())
    return P + N, [1] * len(P) + [0] * len(N)


def test_frequency_overlaps_run2346() -> None:
    roots, _ = _nucleons()
    OV = DS.frequency_overlaps(roots)
    assert list(OV) == [0, 6, 12, 15]
    V = np.array([DS.day(r) for r in roots], float)
    assert np.allclose(sum(OV.values()), V @ V.T)
    for k, self_ in ((0, 0.300), (6, 6.283), (12, 0.917), (15, 7.500)):
        assert abs(OV[k][0, 0] - self_) < 5e-4


def test_kernels_by_frequency_run2346() -> None:
    for k, first in ((0, 0.2563), (6, -0.0034), (12, -0.0555), (15, -0.0674)):
        K = DS.kernel_at_frequency(k)
        assert K[0, 0, 0] == 1 and abs(K[1, 1, 0] - first) < 5e-5, k
    assert abs(DS.kernel_at_frequency(6)[2, 0, 0] + 0.0245) < 5e-5
    assert abs(DS.kernel_at_frequency(0)[8, 8, 0] - 0.0314) < 5e-5


def test_lightest_balance_by_frequency_run2346() -> None:
    roots, flag = _nucleons()
    OV = DS.frequency_overlaps(roots)
    T = DS.TETRAHEDRON
    # deuteron: gain = 15 A - D = -0.461 counts, by frequency {0: -0.154, 6: 0.006, 12: 0.697, 15: -1.011}
    D, by_k, s = DS.best_roots_by_frequency(T[:2], OV, flag, 1)
    assert abs((30 - D) + 0.461) < 5e-4
    gain = {k: -(v - sum(OV[k][i, i] for i in s)) for k, v in by_k.items()}
    for k, g in ((0, -0.154), (6, 0.006), (12, 0.697), (15, -1.011)):
        assert abs(gain[k] - g) < 5e-4
    # the sum over frequencies is the balance with the free spread everywhere only for k = 0 alone: no mu is put in
    assert abs(sum(by_k.values()) - D) < 1e-12


def test_round_cluster_sweeps_run2346() -> None:
    roots, _ = _nucleons()
    OV = DS.frequency_overlaps(roots)
    rng = np.random.default_rng(5)
    for n, g in ((2, 0.780), (4, 1.836)):          # the run's first two clusters, same random stream
        tot, _s = DS.lowest_by_sweeps(DS.round_sites(n), OV, rng)
        assert abs((15 * n - tot) / n - g) < 5e-4


def test_cross_terms_run2354() -> None:
    eight = S.eight_places()[0]
    R = [tuple(r) for r in e8.ROOTS]
    Rset = set(R)
    names = {r: S.root_type(r, eight) for r in R}
    hn = eight[1]
    mh = tuple(-x for x in hn)
    shell = [r for r in R if names[r][1] <= set(eight[:2])]
    seen = set()
    for a in shell:
        for b in shell:
            c = tuple(x + y for x, y in zip(a, b))
            if a != b and c in Rset and c in (hn, mh) and names[a][0] == "mover":
                x = DS.cross_terms(a, b)
                seen.add(tuple((k, str(v)) for k, v in x.items()))
    # run 2354 (set of eight 0, n=2): a mover folds onto the new place with
    assert seen == {(("E8", "-1"), ("part1", "0"), ("part2", "0"), ("part3", "0"), ("part5", "-1"), ("day", "-6"))}


def test_holding_run2357() -> None:
    o = LN.nucleus_objects()
    pools = {"p": list(o["protons"]), "n": list(o["neutrons"]), "d": list(o["places"])}
    A = {"deuteron": (("pn", 2), ("d", 2)), "helium-4": (("ppnn", 4), ("dd", 4))}
    expect = {"B": {"pn": 1.255, "d": 24.0, "ppnn": 2.0392, "dd": 47.5292},
              "A": {"pn": 6.1518, "d": 24.0, "ppnn": 12.3035, "dd": 48.0}}
    mus = {"A": (0.0, 0.0, 0.0), "B": (0.0, 0.5, 0.5)}
    for f in "AB":
        for hold, g in expect[f].items():
            nuc = 15 * (2 if hold in ("pn", "d") else 4)
            D, _ = DS.best_holding(hold, pools, mus[f])
            assert abs(nuc - D - g) < 6e-5, (f, hold)
    # form D (only charge crosses): helium-3 held as p, p, n has gain -0.5915
    D, arg = DS.best_holding("ppn", pools, (0.0, 1.0, 1.0))
    assert abs(45 - D + 0.5915) < 6e-5
    # the fast form is the balance itself
    allr = pools["p"] + pools["n"] + pools["d"]
    assert abs(DS.holding_balance([allr[i] for i in arg], 0.0, 1.0, 1.0) - D) < 1e-9


def main() -> int:
    for t in (test_charge_from_the_day_on_all_roots, test_nucleon_and_lepton_days_split_15, test_spreads,
              test_frequency_overlaps_run2346, test_kernels_by_frequency_run2346,
              test_lightest_balance_by_frequency_run2346, test_round_cluster_sweeps_run2346,
              test_cross_terms_run2354, test_holding_run2357):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
