"""Labels on the machine's outputs (physics.observer.dictionary, 13 Dec), and the dials' facts on the traced read graph.

The dials (dictionary.dials until 18 Dec) moved each numeric setting a little (a float by a thousandth, an int by one),
cleared every cache and watched six outputs; importing the dictionary built those outputs, so every module that imported
it for a name was traced as reading the nuclear chart (run 2795). The dials retired; their three facts stand on what the
method already measures, each output pinned by the test that states it: the traced read graph (sims/run2795/
read_graph.json: what each test reads, tools/read_graph.py) and the fuzz table (sims/run2795/
ledger_fuzz_incremental.json: which setting's alternatives turn a test red or move a value it compares,
tools/fuzz_ledger.py).
"""
from __future__ import annotations

import json
import sys
from functools import lru_cache
from pathlib import Path

from physics import config
from physics.observer import dictionary as L
from physics.observer.nuclei import seesaws as S
from physics.math import e8

SLOW: list[str] = []


def test_nucleus_labels_name_the_machines_outputs() -> None:
    """a label is a name on an output: lithium-7 is (7, 3); helium-4's spin is 0, the deuteron's 1"""
    assert L.nucleus("lithium-7") == L.NucleusLabel("lithium-7", 7, 3)
    assert L.spin(L.nucleus("helium-4")) == 0.0 and L.spin(L.nucleus("deuteron")) == 1.0
    assert L.nucleus_name(3, 1) == "triton" and L.nucleus_name(8, 4) == "beryllium-8"


def test_the_deuteron_grain_is_a_body() -> None:
    """the nucleus picture's place (a proton slot's root plus a neutron slot's, CRY-NEW-188) is one root and arrives
    through the screen as a body; the dictionary names that root by its field, e^c, and the deuteron by its layer: two
    nucleons, a proton and a neutron (run 2736)"""
    from physics.modem import screen
    assert {screen.arrives_as(S.place(k, l))["form"] for k, l in S.deuterons()} == {"body"}
    assert {L.name(S.place(k, l)) for k, l in S.deuterons()} == {"e^c"}
    assert sorted(n.name for n in L.nucleus("deuteron").nucleons) == ["neutron", "proton"]


def test_readings_are_the_measured_reals() -> None:
    assert [r.name for r in config.readings()] == config.measured_reals()


RUN2795 = Path(__file__).resolve().parents[5] / "sims" / "run2795"
# the outputs the dials watched, each pinned by the test that states it
WALK_SCALE = "physics.tests.observer.nuclei.test_nucleon_views::test_CRY_NEW_291_nucleon_quantum"   # kappa = m_N/30
TRITON_PAIR = "physics.tests.observer.nuclei.test_few_body::test_the_scale_without_the_deuterons_pin"   # pull_per_pair(3, 1)
CHART_NAMED = "physics.tests.observer.nuclei.test_chart::test_the_bindings_of_six_named_nuclides"   # the chart's bindings
# the dials' chart settings that moved carbon-12's binding (helium4_binding is measured: the fuzz has no alternative)
CARBON_DIALS = frozenset({"helium4_binding", "chart_pair", "chart_count", "chart_push", "chart_left_out"})


@lru_cache(maxsize=1)
def _graph() -> dict:
    return json.loads((RUN2795 / "read_graph.json").read_text(encoding="utf-8"))


@lru_cache(maxsize=1)
def _fuzz() -> dict:
    return json.loads((RUN2795 / "ledger_fuzz_incremental.json").read_text(encoding="utf-8"))


def _reads(test: str) -> set[str]:
    """the settings a test reads, traced (the read graph)"""
    return set(_graph()["test_to_settings"][test])


@lru_cache(maxsize=None)
def _moved_by(test: str) -> frozenset[str]:
    """the settings some alternative of which, in the fuzz table, turns the test red or moves a value it compares"""
    out = set()
    for key, cell in _fuzz()["cells"].items():
        s = key.split("|", 1)[0]
        if any(r.startswith(test + " ") for r in cell["red"]) or any(
                d.startswith(test + ":") and v for d, v in cell["deltas"].items()):
            out.add(s)
    return frozenset(out)


def _numeric(name: str) -> bool:
    v = config.setting(name).value
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def test_the_walks_scale_is_moved_by_no_setting() -> None:
    """kappa = m c^2/ℸ comes from the day, not a setting (the dials' first fact): the test that pins the walk's scale
    (kappa = m_N/30, u = sqrt(45) hbar/(m_N c)) reads no numeric setting in the read graph (only the tick's order and
    element, which are not numbers), and no alternative of any setting in the fuzz table turns it red or moves it"""
    assert _reads(WALK_SCALE) and not [s for s in _reads(WALK_SCALE) if _numeric(s)], sorted(_reads(WALK_SCALE))
    assert not _moved_by(WALK_SCALE), sorted(_moved_by(WALK_SCALE))


def test_the_spin_split_moves_the_triton_pair_and_not_the_scale_or_the_chart() -> None:
    """the dials' second fact: of their outputs nucleon_spin_split moved the triton's pull per pair alone. In the read
    graph one module of the package reads it, observer.nuclei.spin_isospin (pull_per_pair), and neither the walk's scale
    nor the chart's bindings read it; in the fuzz table its alternatives move the triton's pair and neither of them"""
    assert _graph()["setting_to_modules"]["nucleon_spin_split"] == ["physics.observer.nuclei.spin_isospin"]
    assert "nucleon_spin_split" in _reads(TRITON_PAIR) and "nucleon_spin_split" in _moved_by(TRITON_PAIR)
    for out in (WALK_SCALE, CHART_NAMED):
        assert "nucleon_spin_split" not in _reads(out) | _moved_by(out), out


def test_the_chart_settings_that_move_its_bindings() -> None:
    """the dials' third fact: chart_pair, chart_count, chart_push, chart_left_out and helium4_binding moved carbon-12's
    binding. No test pins carbon-12; the chart's bindings of six named nuclides (helium-4 to uranium-238) stand for it:
    all five are read there (read graph), and the four the fuzz varies move it (fuzz table). The fuzz table moves five
    more chart settings there: the layer, the inner term and its range, the closures and the bit positions reach nuclides
    carbon-12 does not (oxygen-16 to nickel-56 lie in the inner range), and the dials varied no tuple (the closures)"""
    assert CARBON_DIALS <= _reads(CHART_NAMED), sorted(CARBON_DIALS - _reads(CHART_NAMED))
    fuzzed = {m["setting"] for m in _fuzz()["settings"]}
    assert CARBON_DIALS - fuzzed == {"helium4_binding"}
    assert CARBON_DIALS & fuzzed <= _moved_by(CHART_NAMED), sorted(CARBON_DIALS & fuzzed - _moved_by(CHART_NAMED))
    assert {s for s in _moved_by(CHART_NAMED) if s.startswith("chart_")} - CARBON_DIALS == {
        "chart_layer", "chart_inner", "chart_inner_range", "chart_closures", "chart_bit_positions"}


def test_the_units_and_their_letters() -> None:
    """The four durations (13 Dec): tick, hour, day, year in ticks, matching the machine's constants, with the thing
    that lives that long and its Greek letters."""
    from physics.machine import tick
    from physics.math import e8
    from physics.math import counts
    assert [(u.name, u.hebrew, u.ticks) for u in L.UNITS] == [("tick", "ℵ", 1), ("hour", "ℷ", counts.HOUR),
                                                              ("day", "ℸ", tick.DAY), ("year", "ℶ", counts.YEAR)]
    assert (counts.HOUR, tick.DAY, counts.YEAR) == (10, 30, 120)
    assert [u.greek for u in L.UNITS] == [("α", "ω", "χ"), ("μ", "ξ"), ("ρ",), ("δ",)]
    assert [u.thing for u in L.UNITS] == ["chronon", "colour", "holon", "body"]


def test_the_carriers_carry_the_charges() -> None:
    """Run 2408 (CRY-NEW-197): the tick's four carriers, ranks 1, 1, 2, 4, carry hypercharge, weak isospin, colour and
    the ring of five; on all 240 roots each carrier's label reads the charge squared exactly."""
    from fractions import Fraction as F
    from physics.math import kind as P
    from physics.modem import modulation as Mo
    assert [(c.period, c.rank) for c in L.CARRIERS] == [(1, 1), (2, 1), (3, 2), (5, 4)]
    assert all(Mo.rank(c.period) == c.rank for c in L.CARRIERS)
    for p in P.all_particles():
        f = p.force[:3]
        m = F(sum(f), 3)
        colour_sq = sum((F(x) - m) ** 2 for x in f)
        assert L.charge_squared(L.carrier("hypercharge"), p.root) == F(p.Y) ** 2
        assert L.charge_squared(L.carrier("weak isospin"), p.root) == F(p.T3) ** 2
        assert L.charge_squared(L.carrier("colour"), p.root) == colour_sq
        assert sum(L.charge_squared(c, p.root) * c.weight for c in L.CARRIERS) == 2


def test_the_hours_pair_is_colour() -> None:
    """mu, xi (labels.hour_pair): zero exactly for the colourless roots, and one tick turns every pair by a third of a
    turn, (mu, xi) -> (-xi, mu - xi); a gluon at (1, 0) is the basis."""
    from physics.math import kind as P
    from physics.machine import tick
    w = tick.tick_matrix()
    for p in P.all_particles():
        a = tuple(int(x) for x in p.root)
        mu, xi = L.hour_pair(a)
        assert ((mu, xi) == (0, 0)) == (L.charge_squared(L.carrier("colour"), a) == 0)
        assert L.hour_pair(tuple(int(x) for x in e8.act(w, a))) == (-xi, mu - xi)
    g = next(tuple(int(x) for x in p.root) for p in P.all_particles() if L.name(p) == "gluon")
    assert L.hour_pair(g) == (1, 0)


def test_every_element_by_name_and_maxium() -> None:
    """Batch 18 (A.1): every Z from 1 to 118 has a lowercase IUPAC name, plus Maxium at (Z=146, N=240, A=386)."""
    assert len(L.ELEMENTS) == 118, f"expected 118 elements, got {len(L.ELEMENTS)}"
    assert len(set(L.ELEMENTS)) == 118
    assert all(e.isascii() and e.isalpha() and e.islower() for e in L.ELEMENTS)
    assert L.nucleus_name(56, 26) == "iron-56"
    assert L.nucleus_name(294, 118) == "oganesson-294"
    for z in range(1, 119):
        a = 2 * z + 2
        assert L.nucleus_name(a, z) == f"{L.ELEMENTS[z - 1]}-{a}"
    assert L.element_z("polonium") == 84
    assert L.element_z("iron") == 26
    assert L.element_z("oganesson") == 118
    assert L.element_z("Polonium") == 84
    assert L.nucleus_name(386, 146) == "Maxium"
    assert L.nucleus_name(300, 120) == "unbinilium-300"
    assert L.nucleus_name(385, 146) == "unquadhexium-385"
    assert L.nucleus_name(299, 119) == "ununennium-299"
    assert L.nucleus_name(310, 122) == "unbibium-310"
    assert L.nucleus_name(312, 123) == "unbitrium-312"
    assert L.nucleus_name(480, 190) == "unennilium-480"


def main() -> int:
    for t in (test_nucleus_labels_name_the_machines_outputs, test_the_deuteron_grain_is_a_body,
              test_readings_are_the_measured_reals, test_the_walks_scale_is_moved_by_no_setting,
              test_the_spin_split_moves_the_triton_pair_and_not_the_scale_or_the_chart,
              test_the_chart_settings_that_move_its_bindings,
              test_the_units_and_their_letters, test_the_carriers_carry_the_charges, test_the_hours_pair_is_colour,
              test_every_element_by_name_and_maxium):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
