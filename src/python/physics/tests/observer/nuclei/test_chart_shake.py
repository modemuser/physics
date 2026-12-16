"""The cluster chart shaken (run 2558): every number it uses lives in config, and each is taken out in turn.

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [push + 1/4 (layers + inner) + odd] - BIT x kind,   u = A/4

The take-out table (observer.nuclei.chart_shake.take_out_table) sets one put-in or term at a time to its neutral value and
measures the chart, unrefitted, on the IAEA table. The day's fractions put PAIR = kappa/6 and UNIT = kappa/DAY with
kappa = m_N c^2/DAY. The numbers pinned below are discovery numbers, written after the run saw them (run 2558).

Run:  PYTHONPATH=. python -m physics.tests.observer.nuclei.test_chart_shake
"""
from __future__ import annotations

import math
import sys

from physics.math import alphabet
from physics import config
from physics.observer.nuclei import chart as nu
from physics.observer.nuclei import chart_shake as CS
from physics.observer.nuclei import few_body

CHART_PUT_INS = ("chart_push", "chart_layer", "chart_inner", "chart_inner_range", "chart_odd", "chart_left_out",
                 "chart_closures", "chart_bit_positions")


def test_every_number_of_the_chart_lives_in_config() -> None:
    for name in CHART_PUT_INS:
        s = config.setting(name)
        assert s.kind == "put in" and name in config.PRICES, name
        assert config.PRICES[name].number in ("whole", "rational"), name
    assert config.get("chart_closures") == (0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258)
    with config.override(chart_bit_positions=0):
        assert nu.bit() == 0.0
    with config.override(chart_left_out=0):
        assert nu.joining(3) == config.get("chart_pair") * 3          # three units, three touching pairs, none left out
    assert abs(nu.bit() - 20 * math.log(2) * config.get("deuteron_binding")) < 1e-12


def test_kappa_is_a_days_share_of_the_nucleon() -> None:
    assert CS.DAY == alphabet.DALETH == 30
    assert CS.kappa() == few_body.nucleon_rest_energy() / alphabet.DALETH
    assert CS.raster_neighbours() == 12                              # counted on the raster the chart's pile lives on
    assert CS.PAIRS_A_UNIT == CS.raster_neighbours() // 2 == 6       # a unit in the bulk touches six pairs' worth
    pair, unit = CS.day_fractions()
    assert pair == CS.kappa() / CS.PAIRS_A_UNIT and unit == CS.kappa() / CS.DAY


def test_the_shipped_row_is_the_chart() -> None:
    row = CS.measure()
    assert abs(row["mean"] - 1.688) < 5e-4, row["mean"]             # test_chart's mean miss over 2540 nuclides (1.69)
    assert abs(row["single"]["helium-4"]) < 1e-9


# ------------------------------------------------------------------------------------------------ discovery numbers
# Written after the run saw them (run 2558, 14 Dec): bands round what was seen, so a change shows.

def test_take_out_table_headlines() -> None:
    """rms over the 2540 measured nuclides, MeV, with one number at its neutral value and nothing refitted."""
    t = CS.take_out_table()
    expect = {"shipped": 2.212, "units (B(He-4) = 0)": 1024.02, "pairs (PAIR = 0)": 735.33, "counts (UNIT = 0)": 516.78,
              "bits of kind (BIT = 0)": 155.76, "push (ratio 0)": 508.62, "layers (ratio 0)": 8.077, "inner (ratio 0)": 2.358,
              "odd (ratio 0)": 2.710, "no pair left out": 5.629, "no closures": 8.077, "no nucleon rule": 2.785,
              "all out": 135.94}
    for k, v in expect.items():
        assert abs(t[k]["rms"] - v) < 0.01, (k, t[k]["rms"], v)
    assert t["no closures"]["rms"] == t["layers (ratio 0)"]["rms"]     # with no closures no layer is ever open
    assert t["all out"]["peak"] is None                                # B = u B(He-4): B/A the same everywhere
    assert t["shipped"]["peak"] == (28, 34)                            # nickel-62, where the measured B/A tops


def test_the_days_fractions_against_the_fit() -> None:
    """PAIR = kappa/6 and UNIT = kappa/DAY both take binding away (less paid a pair, more charged a count): rms 15.3 MeV
    against the fit's 2.21; relative rms over A >= 16 is 1.26 per cent (the fit 0.55), 27 per cent of nuclides within 1."""
    r = CS.day_fraction_result()
    assert abs(r["fit"]["pair"] - config.get("chart_pair")) < 0.002 and abs(r["fit"]["unit"] - config.get("chart_count")) < 0.001
    assert abs(r["fit"]["rms"] - 2.212) < 0.01 and abs(r["kappa"]["rms"] - 15.31) < 0.01, (r["fit"]["rms"], r["kappa"]["rms"])
    assert abs(r["kappa/6 only"]["rms"] - 9.31) < 0.01 and abs(r["kappa/DAY only"]["rms"] - 6.49) < 0.01
    assert abs(r["kappa"]["rel_rms_16"] - 0.01262) < 1e-4 and abs(r["kappa"]["within_1pc_16"] - 0.273) < 0.002, r["kappa"]
    assert abs(r["scale"]["s"] - 1.0625) < 2e-4 and abs(r["scale"]["rms"] - 5.507) < 0.01, r["scale"]
    assert r["kappa"]["peak"] == (28, 34)


def test_closures_live_in_the_counts() -> None:
    """At the day's fractions the drops after a closure are the fitted chart's within 0.05 MeV; with every number out
    they are gone (the binding is linear in A)."""
    pk, uk = CS.day_fractions()
    for kind, a in CS.DROPS:
        _m, f0, _n = CS.closure_drop(kind, a)
        _, fk, _ = CS.closure_drop(kind, a, chart_pair=pk, chart_count=uk)
        _, fz, _ = CS.closure_drop(kind, a, **CS.take_outs()["all out"][1])
        assert abs(fk - f0) < 0.05 and abs(fz) < 1e-9, (kind, a, f0, fk, fz)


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
    print(f"{len(tests) - bad} of {len(tests)} pass")
    sys.exit(1 if bad else 0)
