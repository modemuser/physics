"""The bottom of the nucleus (matter.day_split): one day convention, the charge from the day, the three parts of a
nucleon's day, the two spreads."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics import e8
from physics import particles as P
from physics.light import nucleus as LN
from physics.matter import day_split as DS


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
    assert abs(DS.WATSON_FCC - 1.3446611832) < 1e-9
    # free spread: g(0) - g(neighbour) = 1 (in units of g(0): 1/W)
    assert abs((1 - DS.spread(0.0, (1, 1, 0))) * DS.WATSON_FCC - 1) < 2e-3
    # taken in at every second pixel: neighbour weight 0.0523 (8 Dec)
    assert abs(DS.spread(0.5, (1, 1, 0)) - 0.0523) < 5e-4


def main() -> int:
    for t in (test_charge_from_the_day_on_all_roots, test_nucleon_and_lepton_days_split_15, test_spreads):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
