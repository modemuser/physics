"""Labels on the machine's outputs, and the dials (physics.observer.dictionary, 13 Dec)."""
from __future__ import annotations

import sys

from physics import config
from physics.observer import dictionary as L
from physics.observer import properties
from physics.observer.nuclei import seesaws as S
from physics.math import e8

SLOW: list[str] = []


def test_nucleus_labels_name_the_machines_outputs() -> None:
    """a label is a name on an output: lithium-7 is (7, 3); helium-4's spin is 0, the deuteron's 1"""
    assert L.nucleus("lithium-7") == L.NucleusLabel("lithium-7", 7, 3)
    assert properties.spin(L.nucleus("helium-4")) == 0.0 and properties.spin(L.nucleus("deuteron")) == 1.0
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
    assert [r.name for r in properties.readings()] == config.measured_reals()


def test_the_walks_scale_is_moved_by_no_setting() -> None:
    """kappa = m c^2/ℸ comes from the day, not a setting; the spin share and the chart's numbers are dials"""
    d = properties.dials()
    assert all("walk scale" not in v for v in d.values())
    assert d["nucleon_spin_split"] == ["pull a pair, triton"]
    assert set(n for n, v in d.items() if "chart, carbon-12" in v) == {"helium4_binding", "chart_pair", "chart_count", "chart_push", "chart_left_out"}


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
        assert properties.charge_squared(L.carrier("hypercharge"), p.root) == F(p.Y) ** 2
        assert properties.charge_squared(L.carrier("weak isospin"), p.root) == F(p.T3) ** 2
        assert properties.charge_squared(L.carrier("colour"), p.root) == colour_sq
        assert sum(properties.charge_squared(c, p.root) * c.weight for c in L.CARRIERS) == 2


def test_the_hours_pair_is_colour() -> None:
    """mu, xi (labels.hour_pair): zero exactly for the colourless roots, and one tick turns every pair by a third of a
    turn, (mu, xi) -> (-xi, mu - xi); a gluon at (1, 0) is the basis."""
    from physics.math import kind as P
    from physics.machine import tick
    w = tick.tick_matrix()
    for p in P.all_particles():
        a = tuple(int(x) for x in p.root)
        mu, xi = properties.hour_pair(a)
        assert ((mu, xi) == (0, 0)) == (properties.charge_squared(L.carrier("colour"), a) == 0)
        assert properties.hour_pair(tuple(int(x) for x in e8.act(w, a))) == (-xi, mu - xi)
    g = next(tuple(int(x) for x in p.root) for p in P.all_particles() if L.name(p) == "gluon")
    assert properties.hour_pair(g) == (1, 0)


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
              test_the_units_and_their_letters, test_the_carriers_carry_the_charges, test_the_hours_pair_is_colour,
              test_every_element_by_name_and_maxium):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
