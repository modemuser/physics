"""The hollow nuclear established results (registry/established.json H-105, H-106, H-110, H-117, H-118) against the
package as it is, with no new setting and no refit (run 2567). A pass where the package reaches the result; a result
not reached is a target marked an expected failure (rule 14), its reason giving today's distance. H-119 (first 2+ energies and B(E2)) and H-123 (no single photon
between two 0+ states) have no route in the package: sims/run2567/lab_notes.md says what would be needed.

Every measured value comes from data.iaea (IAEA) inside the module; the tests pin differences and outputs, written
after the run saw them (run 2567, 14 Dec), with bands round what was seen so a change shows.

Run:  PYTHONPATH=. python -m physics.tests.observer.nuclei.test_established_nuclei
"""
from __future__ import annotations

import math
import sys

from physics.observer.nuclei import established as EST
from physics.tests.targets import expected_failure, run_module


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


def test_H106_the_charts_gap_sizes() -> None:
    """The chart's own gap at each closure, MeV (closure_drop, nothing refitted; a fact of the package, the measured
    sizes are the target below): neutrons 8.63, 9.68, 8.55, 7.43, 6.25, 2.64, 2.45, 3.38 at 6, 8, 14, 20, 28, 50, 82,
    126; protons 12.52, 11.83, 11.68, 9.55, 6.21, 3.87, 3.17 at 6, 8, 14, 20, 28, 50, 82."""
    gaps = EST.closure_gaps()
    chart = {("n", 6): 8.627, ("n", 8): 9.681, ("n", 14): 8.546, ("n", 20): 7.433, ("n", 28): 6.245, ("n", 50): 2.637,
             ("n", 82): 2.454, ("n", 126): 3.384, ("p", 6): 12.524, ("p", 8): 11.833, ("p", 14): 11.68, ("p", 20): 9.547,
             ("p", 28): 6.211, ("p", 50): 3.869, ("p", 82): 3.167}
    assert set(gaps) == set(chart)
    for k, v in chart.items():
        assert abs(gaps[k][1] - v) < 0.002, (k, gaps[k][1], v)


def _gap_sizes_today() -> str:
    d = {k: chart - meas for k, (meas, chart, _lines) in EST.closure_gaps().items()}
    rms = math.sqrt(sum(v * v for v in d.values()) / len(d))
    big = sorted(d, key=lambda k: -abs(d[k]))[:4]
    return (f"chart less IAEA at the {len(d)} closures: rms {rms:.2f} MeV; largest "
            + ", ".join(f"{kind} {c} {d[(kind, c)]:+.2f}" for kind, c in big))


@expected_failure(_gap_sizes_today)
def test_target_H106_the_gap_sizes_are_iaeas() -> None:
    """Target (IAEA, data.iaea): at every closure the chart's gap equals the measured one within 0.1 MeV."""
    # tolerance: 0.1 MeV (100 keV), nuclear mass-formula target band (IAEA propagated error on averaged gaps is a few keV)
    assert all(abs(chart - meas) < 0.1 for meas, chart, _lines in EST.closure_gaps().values())


def test_H110_the_charts_border() -> None:
    """The chart holds a nuclide when it pays more than its lighter neighbour, payout_less_cost(Z, N) > binding(Z, N - 1);
    its border is the heaviest held (a fact of the package): N = 4, 6, 8, 10, 10, 14, 16, 16, 20, 20, 22 from helium to
    magnesium. From aluminium on the border lies at or beyond the heaviest measured isotope of every element (a
    prediction there: the masses give only a lower bound). Where the border stands against the measured drip is the
    target below."""
    table = EST.drip_table()
    border = {Z: chart for Z, (chart, meas, edge, s) in table.items() if Z <= 12}
    assert border == {2: 4, 3: 6, 4: 8, 5: 10, 6: 10, 7: 14, 8: 16, 9: 16, 10: 20, 11: 20, 12: 22}, border
    assert all(chart >= edge for Z, (chart, meas, edge, s) in table.items() if Z >= 13), \
        [Z for Z, (chart, meas, edge, s) in table.items() if Z >= 13 and chart < edge]


def _drip_today() -> str:
    table = EST.drip_table()
    shown = {Z: chart - meas for Z, (chart, meas, edge, s) in table.items() if s}
    short = {Z: chart - meas for Z, (chart, meas, edge, s) in table.items() if chart < meas}
    return (f"chart border less the heaviest measured bound nuclide where the masses show the drip: {shown}; elements "
            f"with a measured bound nuclide beyond the border: {short}")


@expected_failure(_drip_today)
def test_target_H110_the_drip_line_is_the_measured_one() -> None:
    """Target (IAEA, data.iaea): where the masses show the drip (an unbound measured isotope beyond the heaviest
    bound one) the chart's border is the heaviest bound nuclide, and no element has a measured bound nuclide beyond the
    chart's border."""
    table = EST.drip_table()
    assert all(chart == meas for chart, meas, edge, s in table.values() if s)
    assert all(chart >= meas for chart, meas, edge, s in table.values())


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
    has a ground state of total spin S = 0, not degenerate (observer.nuclei.spin_isospin.touching). No orbital part and no
    parity are in the package, and nothing above A = 8; the measured J^pi are not in data.iaea."""
    spins = EST.even_even_spins()
    assert sorted(spins) == [(2, 2), (2, 4), (2, 6), (4, 2), (4, 4), (6, 2)], sorted(spins)
    for k, (S, degeneracy) in spins.items():
        assert S == 0 and degeneracy == 1, (k, S, degeneracy)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
