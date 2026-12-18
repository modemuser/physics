"""The cluster chart shaken (run 2558): every number it uses lives in config, and each is taken out in turn.

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [push + 1/4 (layers + inner) + odd] - BIT x kind,   u = A/4

The take-out table (observer.nuclei.chart_shake.take_out_table) sets one put-in or term at a time to its neutral value and
measures the chart, unrefitted, on the IAEA table. The day's fractions put PAIR = kappa/6 and UNIT = kappa/DAY with
kappa = m_N c^2/DAY. The numbers pinned below are discovery numbers, written after the run saw them (run 2558).

Run:  PYTHONPATH=. python -m physics.tests.observer.nuclei.test_chart_shake
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

from physics.math import alphabet
from physics import config
from physics.observer.nuclei import chart as nu
from physics.observer.nuclei import chart_shake as CS
from physics.observer.nuclei import few_body
from physics.tests.targets import expected_failure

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


_TRACED_IMPORT = r"""
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("tools_read_graph_chart", sys.argv[1])
rg = importlib.util.module_from_spec(spec); spec.loader.exec_module(rg)
tracer = rg.install_tracer()
with tracer.capture("import") as cap:
    from physics.observer.nuclei import chart
print("__CHART__ " + json.dumps({"reads": sorted(cap.reads),
                                 "by": {k: sorted(v) for k, v in sorted(tracer.caller_reads.items())}}))
"""


@lru_cache(maxsize=1)
def _traced_import() -> tuple[tuple[str, ...], tuple[tuple[str, tuple[str, ...]], ...]]:
    """(the settings read while the chart is imported, (reading module, its settings) for each), by the tracer
    (tools/read_graph.py of run 2795) in a fresh interpreter"""
    root = Path(__file__).resolve().parents[6]
    env = dict(os.environ, PYTHONPATH=str(root / "src" / "python"))
    r = subprocess.run([sys.executable, "-c", _TRACED_IMPORT, str(root / "tools" / "read_graph.py")], env=env,
                       capture_output=True, text=True, timeout=300)
    line = next((x for x in r.stdout.splitlines() if x.startswith("__CHART__ ")), None)
    assert line, r.stdout[-2000:] + r.stderr[-3000:]
    t = json.loads(line.removeprefix("__CHART__ "))
    return tuple(t["reads"]), tuple((k, tuple(v)) for k, v in t["by"].items())


def test_importing_the_chart_the_chart_reads_no_setting() -> None:
    """Importing a module reads no setting, the chart's part: while the chart is imported no chart_* setting (none of
    CHART_SETTINGS) is read by anything and the chart's own module reads nothing; its numbers are read from config
    when a function of the chart is called. Until 18 Dec: LAYER = chart_layer, read at import."""
    reads, by = _traced_import()
    assert not [s for s in reads if s in nu.CHART_SETTINGS or s.startswith("chart_")], reads
    assert not [m for m, _ in by if m.startswith("physics.observer.nuclei")], by


@expected_failure(lambda: "importing the chart still reads " + "; ".join(
    f"{', '.join(v)} (read by {m})" for m, v in _traced_import()[1]) + ": the chart imports observer.light.exchange, "
    "which imports modem.screen, which imports machine.tick, whose STANDARD_ORDER = config.get('reflection_order') is "
    "read at import; the chart's own reads are none (test_importing_the_chart_the_chart_reads_no_setting)")
def test_importing_the_chart_reads_no_setting_when_traced() -> None:
    """Target: importing a module reads no setting (as tests/observer/test_one_dictionary.py::
    test_importing_the_dictionary_reads_no_setting_when_traced): while the chart is imported, with everything it
    imports, the tracer sees no read of any setting."""
    assert not _traced_import()[0], _traced_import()[0]


def test_the_charts_numbers_are_read_when_asked() -> None:
    """The chart holds no setting's value as a module constant: each real number of CHART_SETTINGS (the two tuples,
    the closures and the inner range, left out), changed in config, changes the binding the chart gives at once (no
    reload), the four numbers of the cost its cost too, and the chart gives the old values again when it is put back."""
    held = [n for n, v in vars(nu).items() if n.isupper() and isinstance(v, (int, float)) and not isinstance(v, bool)]
    assert not held, held                                             # until 18 Dec: LAYER, chart_layer at import
    def gives(Z: int, N: int) -> tuple[float, float]:
        return nu.cost(Z, N), nu.binding(Z, N)
    tin, iodine, iron = (50, 70), (53, 74), (26, 30)                  # an open layer; an odd seat; inner seats
    assert nu.layers(*tin) > 0 and nu.odd(*iodine) > 0 and nu.inner(*iron) > 0
    other = {"chart_layer": (0, tin), "chart_push": (2 * config.get("chart_push"), tin), "chart_inner": (0, iron),
             "chart_odd": (0, iodine), "chart_count": (2 * config.get("chart_count"), tin),
             "chart_pair": (2 * config.get("chart_pair"), tin), "chart_left_out": (0, tin),
             "chart_bit_positions": (0, tin), "helium4_binding": (2 * config.get("helium4_binding"), tin),
             "deuteron_binding": (2 * config.get("deuteron_binding"), tin)}
    for name, (value, nucleus) in other.items():
        was = gives(*nucleus)
        with config.override(**{name: value}):
            now = gives(*nucleus)
        assert now[1] != was[1] and (now[0] != was[0]) == (name in ("chart_layer", "chart_push", "chart_inner",
                                                                    "chart_odd")), (name, was, now)
        assert gives(*nucleus) == was, name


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
            out = f()
            print(f"xfail {n} -- {out[len('expected failure: '):]}" if isinstance(out, str) else f"ok    {n}", flush=True)
        except AssertionError as e:
            bad += 1
            print("FAIL ", n, e, flush=True)
    print(f"{len(tests) - bad} of {len(tests)} pass")
    sys.exit(1 if bad else 0)
