"""The nuclear force in the observer's durations (observer.nuclei.force.period_product, run 2423): experiments."""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

import numpy as np

from physics import config
from physics.observer.nuclei import few_body as F, slots, spin_isospin as SI
from physics.observer.nuclei.force import day_product as DP, period_product as PP

# measured, passed in here only: the nucleons' mean rest energy m c^2 (CODATA 2022, MeV)
M_N = F.nucleon_rest_energy()

# measured, passed in here only: the deuteron's binding (IAEA, data.iaea), the setting observer.nuclei.chart reads
B_D = config.get("deuteron_binding")

NUCLEONS = list(slots.protons()) + list(slots.neutrons())


def test_the_slots_live_only_in_the_hours_clocks() -> None:
    """On all 190 nucleon pairs the day product splits by frequency into the steady part 3/10, the clock of two
    30 t3 t3' and the clocks of three and five, 6 shared - 24/5: everything the slots do is in the hour."""
    for a, b in itertools.combinations(NUCLEONS, 2):
        k0, k15, hour = PP.frequency_parts(a, b)
        assert k0 == Fraction(3, 10) and k15 == 30 * DP.t3(a) * DP.t3(b)
        assert hour == 6 * DP.shared(a, b) - Fraction(24, 5)


def test_over_a_period_the_slots_drop_out() -> None:
    """The product of two nucleons' periods in E12's link form is 30 (k15 - 3 k0) = -27 + 900 t3 t3': 198 for pp and
    nn, -252 for pn, whatever slots they share."""
    for a, b in itertools.combinations(NUCLEONS, 2):
        k0, k15, _ = PP.frequency_parts(a, b)
        assert PP.period_product(a, b) == 30 * (k15 - 3 * k0) == PP.period_product_in_slots(a, b)
    assert {PP.period_product(a, b) for a, b in itertools.combinations(NUCLEONS, 2)} == {198, -252}


def test_under_the_default_order_the_isospin_term_is_gone() -> None:
    """Open (run 2445): read over the default order's period (the year) every nucleon moves c_j = f on every link, the
    clock of two adds to nothing, and the product of two periods is -12 f f' = -12 x 9 = -108 (f = -3) for every pair, pp, nn
    and pn alike: the isospin term 900 t3 t3' of 't mod 4' is gone."""
    from physics.modem.demodulation import durations as D
    vals = set()
    for a, b in itertools.combinations(NUCLEONS, 2):
        ca, cb = D.per_link(a, D.PERIOD), D.per_link(b, D.PERIOD)
        assert len(set(ca)) == 1 and len(set(cb)) == 1
        vals.add(sum(x * y for x, y in zip(ca, cb)) - sum(ca) * sum(cb))
    assert vals == {-108}


def test_light_nuclei_are_wigners_su4_in_the_observers_durations() -> None:
    """Pull per pair by the mean 900, and the ground spin: deuteron 39/25 (S = 1), pp 11/25 (S = 0), triton and
    helium-3 exactly 1 (S = 1/2), helium-4 exactly 1 (S = 0), A = 5 0.612, A = 6 13/25 (S = 1). In the machine's
    day: 1.8, 0.6, 1.0175, 1.0175, 0.652, 0.559."""
    want = {(2, 1): (39 / 25, 2.0), (2, 2): (11 / 25, 0.0), (3, 1): (1.0, 0.75), (3, 2): (1.0, 0.75),
            (4, 2): (1.0, 0.0), (5, 2): (0.612, 0.75), (6, 3): (13 / 25, 2.0)}
    for (A, Z), (p, s2) in want.items():
        got = PP.ground_pull(A, Z)
        assert abs(got[0] - p) < 1e-9 and abs(got[1] - s2) < 1e-9
    assert abs(SI.ground_pull(3, 1)[0] / 30 - 1.0175) < 1e-4


def test_binding_with_the_deuteron_pinned_in_each_durations() -> None:
    """A guide, not a result (measured values passed here only): the deuteron pinned at its binding (IAEA), m c^2 = M_N (CODATA),
    s = 1/4. Machine pulls with the day's scale kappa = m c^2/30: triton 8.173, helium-3 7.582. Observer pulls with
    the period's scale kappa = m c^2/60: triton 8.853, helium-3 8.402 (measured 8.482, 7.718). With the day's scale the
    observer's pulls overbind (triton 10.29): the deuteron's pull falls more than the triton's."""
    from scipy.optimize import brentq
    from physics import config
    s = float(config.get("nucleon_spin_split"))
    mach = lambda A, Z: ((1 - s) * 30 + s * SI.ground_pull(A, Z)[0]) / 30
    obsv = lambda A, Z: PP.pull_per_pair(A, Z, s)
    out = {}
    for name, pull, d in (("machine", mach, 30), ("observer", obsv, 60), ("mixed", obsv, 30)):
        kappa = M_N / d
        xd = brentq(lambda x: F.gain(2, x, 400) * kappa - B_D, 0.71, 3.0)
        x3 = xd * pull(3, 1) / pull(2, 1)
        bt = F.gain(3, x3, 50) * kappa
        light = F.light_per_unit(float(config.get("alpha_em")), M_N / kappa) * F.mean_inverse_distance(3, x3, 50) * kappa
        out[name] = (round(bt, 3), round(bt - light, 3))
    assert out == {"machine": (8.173, 7.582), "observer": (8.853, 8.402), "mixed": (10.291, 9.685)}


def test_the_observers_pulls_bind_no_better_with_the_share_we_have() -> None:
    """Run 2424, a test thrown out as a fit: with the one share in config (1/4), the deuteron's binding (IAEA) and m c^2 = M_N (CODATA)
    (measured, passed here only), the observer's pulls bind triton, helium-3, helium-4 at 8.853, 8.402, 25.898 with the
    period's scale (m c^2/60) and 12.32, 11.508, 41.09 with a link share's (m c^2/15); the machine's day 8.173, 7.582,
    26.297 (measured 8.482, 7.718, 28.296). The observer's durations do not improve the bindings."""
    from physics import config
    a = float(config.get("alpha_em"))
    s = float(config.get("nucleon_spin_split"))
    got = {(side, d): tuple(round(float(v), 3) for v in PP.bindings(PP.grounds(side), d, s, M_N, B_D, a).values())
           for side, d in (("machine", 30), ("observer", 60), ("observer", 15))}
    assert got == {("machine", 30): (8.173, 7.582, 26.297), ("observer", 60): (8.853, 8.402, 25.898),
                   ("observer", 15): (12.32, 11.508, 41.092)}


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
