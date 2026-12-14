"""The hollow nuclear established results (registry/established.json H-105, H-106, H-110, H-117, H-118) against the
package as it is, with no new setting and no refit (run 2567). A pass where the package reaches the result; a miss is
kept as a test that states the miss and its size. H-119 (first 2+ energies and B(E2)) and H-123 (no single photon
between two 0+ states) have no route in the package: sims/run2567/lab_notes.md says what would be needed.

Every measured value comes from nuclei.measured (IAEA) inside the module; the tests pin differences and outputs, written
after the run saw them (run 2567, 14 Dec), with bands round what was seen so a change shows.

Run:  PYTHONPATH=. python -m physics.tests.nuclei.test_established_nuclei
"""
from __future__ import annotations

import math
import sys

from physics.nuclei import established as EST


# ------------------------------------------------------------------------------------------------ H-105: 184

def test_H105_the_chart_closes_at_184_and_nothing_measured_reaches_it() -> None:
    """A closure at 184 neutrons, or none: the package says one. The first closure of config's chart_closures above the
    measured neutron edge is the last closure E8's place rule counts below its 240 roots (slots.carrier_closures), and
    on the chart the two-neutron gap D(N) = [B(N) - B(N - 2)] - [B(N + 2) - B(N)] of every even element from the heaviest
    measured to the next proton closure peaks there, between the closures on either side. A prediction: the measured
    masses end below it."""
    target, e8_closures = EST.next_neutron_closure(), EST.e8_place_closures()
    assert EST.measured_neutron_edge() < target
    assert e8_closures[-2] == target and e8_closures[-1] == EST.root_count()
    peaks = EST.superheavy_gap_peaks()
    assert len(peaks) == 8, peaks                                     # the even elements 110 to 124
    for Z, (n_peak, d_peak, d_next) in peaks.items():
        assert n_peak == target, (Z, n_peak)
        assert 1.0 < d_peak < 3.6 and d_next < 0.75 and d_peak - d_next > 0.35, (Z, d_peak, d_next)


# ------------------------------------------------------------------------------------------------ H-106: shell gaps

def test_H106_the_gaps_sit_at_the_closures() -> None:
    """Reached in place: at every closure of config's chart_closures with measured lines (neutrons 6 to 126, protons
    6 to 82), the drop D(c), averaged over the measured lines of the other kind, is larger than the drop two nucleons
    before and two after, each where it is not a closure itself; the measured drops show the same at every one."""
    peaks = EST.closure_peaks()
    assert sorted(peaks) == sorted([("n", c) for c in (6, 8, 14, 20, 28, 50, 82, 126)]
                                   + [("p", c) for c in (6, 8, 14, 20, 28, 50, 82)]), sorted(peaks)
    for key, (measured_peak, chart_peak) in peaks.items():
        assert measured_peak and chart_peak, (key, measured_peak, chart_peak)


def test_H106_gap_sizes_miss_by_up_to_four_MeV() -> None:
    """Missed in size: chart less measured, MeV, at each closure (both from closure_drop, nothing refitted). Too large at
    14 and 20 (both kinds) by 3.1 to 3.8; too small at 50 (both) and 82 neutrons by 1.9 to 2.1; within 0.6 at
    126 neutrons and 6, 8, 28, 82 protons; 1.0 to 1.4 at 6, 8 and 28 neutrons. rms over the fifteen closures 2.04 MeV,
    mean of the size 1.66."""
    gaps = EST.closure_gaps()
    miss = {k: chart - meas for k, (meas, chart, _lines) in gaps.items()}
    seen = {("n", 6): -0.96, ("n", 8): 1.42, ("n", 14): 3.10, ("n", 20): 3.11, ("n", 28): 1.14, ("n", 50): -1.89,
            ("n", 82): -2.05, ("n", 126): -0.21,
            ("p", 6): -0.20, ("p", 8): -0.41, ("p", 14): 3.80, ("p", 20): 3.35, ("p", 28): -0.57, ("p", 50): -2.14,
            ("p", 82): -0.55}
    for k, v in seen.items():
        assert abs(miss[k] - v) < 0.05, (k, miss[k], v)
    rms = math.sqrt(sum(v * v for v in miss.values()) / len(miss))
    assert len(miss) == 15 and abs(rms - 2.04) < 0.02, (len(miss), rms)


# ------------------------------------------------------------------------------------------------ H-110: the drip line

def test_H110_the_drip_line_misses_the_light_edge() -> None:
    """Missed on the light edge. The chart holds a nuclide when it pays more than its lighter neighbour,
    payout_less_cost(Z, N) > binding(Z, N - 1); its border is the heaviest held. The masses show the drip where an
    unbound measured isotope lies beyond the heaviest bound one: helium, lithium, beryllium, boron, oxygen. There the
    chart is short by 2, 2, 2, 4 and right at oxygen. From helium to magnesium every element but oxygen has a measured
    bound nuclide beyond the chart's border (1 to 6 neutrons); from aluminium on the border lies beyond the measured
    edge for every element (a prediction there: the masses give only a lower bound)."""
    table = EST.drip_table()
    shown = {Z: chart - meas for Z, (chart, meas, edge, s) in table.items() if s}
    assert shown == {2: -2, 3: -2, 4: -2, 5: -4, 8: 0}, shown
    short = {Z: chart - meas for Z, (chart, meas, edge, s) in table.items() if chart < meas}
    assert short == {2: -2, 3: -2, 4: -2, 5: -4, 6: -6, 7: -2, 9: -4, 10: -1, 11: -3, 12: -3}, short
    assert all(chart >= edge for Z, (chart, meas, edge, s) in table.items() if Z >= 13), \
        [Z for Z, (chart, meas, edge, s) in table.items() if Z >= 13 and chart < edge]


# ------------------------------------------------------------------------------------------------ H-117: hypernuclei

def test_H117_the_lambda_is_a_baryon_of_its_own() -> None:
    """In part: the Lambda (u, d and the d of another ring place) is built as a colourless baryon of charge 0 with one
    strange quark, and its quarks are neither the neutron's nor the proton's, so no nucleon's exclusion holds it out of
    a nucleus. That it binds there has no route: no Lambda on the slots, no pull between a Lambda and a nucleon."""
    lam = EST.lambda_hyperon()
    assert lam["charge"] == 0 and lam["strange"] == 1
    assert not lam["same_as_neutron"] and not lam["same_as_proton"]


# ------------------------------------------------------------------------------------------------ H-118: 0+

def test_H118_even_even_ground_spin_is_zero_on_touching_slots() -> None:
    """In part: every even-even nucleus the touching slots hold (A <= 8: helium-4, -6, -8, beryllium-6, -8, carbon-8)
    has a ground state of total spin S = 0, not degenerate (nuclei.spin_isospin.touching). No orbital part and no
    parity are in the package, and nothing above A = 8; the measured J^pi are not in nuclei.measured."""
    spins = EST.even_even_spins()
    assert sorted(spins) == [(2, 2), (2, 4), (2, 6), (4, 2), (4, 4), (6, 2)], sorted(spins)
    for k, (S, degeneracy) in spins.items():
        assert S == 0 and degeneracy == 1, (k, S, degeneracy)


if __name__ == "__main__":
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith("test_") and callable(f)]
    bad = 0
    for n, f in tests:
        try:
            f()
            print("ok   ", n, flush=True)
        except AssertionError as e:
            bad += 1
            print("FAIL ", n, e, flush=True)
    sys.exit(1 if bad else 0)
