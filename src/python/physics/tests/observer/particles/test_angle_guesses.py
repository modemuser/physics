"""Guesses for the quarks' Koide angle and amplitude from the structure's own numbers, counted (run 2582;
physics.observer.particles.angle_guesses).

Uniform forms first (each sector reads its own numbers in the same slot, the leptons' exact 2/9 and r = 1 the filter),
then free forms per sector with the count of distinct values and their density at each target, so the chance of a hit
is explicit. Complete exclusions over the defined uniform families are stated as results; a target not reached is an
expected failure (tests/targets.py)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer.particles import angle_guesses as G
from physics.observer.particles import hand_pairing as H
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

QUARK_BRANCHES = ("up", "minus_up", "down", "minus_down")


def test_the_vocabulary_is_the_structure() -> None:
    """The sides of each part of a sector's Dirac mass (sorted), read from the package: the doublet and the singlet
    (their kinds' sides), the fused joined pair and the colour-summed pairs (hand_pairing), the mediant on summed sides."""
    ps = G.part_sides("leptons")
    assert ps == {"doublet": (6, 9), "singlet": (3, 3), "fused": (9, 18), "colour sum": (9, 18), "mediant": (9, 12)}, ps
    ps = G.part_sides("up")
    assert ps == {"doublet": (9, 10), "singlet": (6, 6), "fused": (21, 26), "colour sum": (69, 114),
                  "mediant": (15, 16)}, ps
    ps = G.part_sides("down")
    assert ps == {"doublet": (9, 10), "singlet": (7, 7), "fused": (25, 26), "colour sum": (105, 114),
                  "mediant": (16, 17)}, ps
    # the fused pair's u is run 2576's rule
    for s in ("leptons", "up", "down"):
        lo, hi = G.part_sides(s)["fused"]
        assert {Fraction(hi - lo, hi + lo)} == set(H.rule_u(s)), s
    s = G.slots("up")
    assert (s["doublet E"], s["mediant E"], s["fused D"]) == (19, 31, 5), s
    assert G.slots("down")["mediant E"] == 33
    c = G.counts()
    assert sorted(c.values()) == [1, 2, 3, 5, 8, 12, 30, 120], c
    assert 19 in G.vocabulary() and 33 in G.vocabulary() and 0 not in G.vocabulary()


def test_targets_come_from_quark_angle() -> None:
    """The targets are quark_angle's triples (one scale for the quarks, pole for the leptons); the windows are 2 PDG
    errors (narrow) and the larger of that and the scheme spread (wide)."""
    for b in QUARK_BRANCHES:
        t = QA.triple(b, "common")
        assert G.target(b, "delta")[0] == t.delta and G.target(b, "r")[0] == t.r
        narrow, wide = G.windows(b, "delta")
        assert narrow == 2 * t.delta_err and wide == max(narrow, H.scheme_spread(b)[0])
    assert G.target("leptons", "delta")[0] == QA.triple("leptons", "quoted").delta
    assert G.windows("leptons", "delta")[0] == G.windows("leptons", "delta")[1]


def test_the_leptons_pass_uniform_two_over_on_the_nines() -> None:
    """delta = n/X: the leptons' 2/9 holds exactly on n = 2 and the slots worth 9 (prediction P1)."""
    v = G.uniform_verdict()["n/X"]
    passed = {name for name, _ in v["passes"]}
    assert passed == {"2/doublet hi", "2/fused lo", "2/fused D", "2/colour sum lo", "2/colour sum D",
                      "2/mediant lo"}, passed


def test_no_uniform_delta_form_hits_both_quark_sectors_narrow() -> None:
    """Result: enumerating all 182 uniform delta forms across DELTA_FAMILIES = ('n/X', 'lepton scaled',
    'sigma_e sigma_o') over all 13 distinct non-zero uniform_slots() of (doublet, singlet, fused, colour sum,
    mediant) x (lo, hi, E, D), none of the 65 forms that pass the leptons hits an up and a down branch at once in the
    narrow window (2 PDG errors at one scale). The PDG target stands below."""
    for fam in G.DELTA_FAMILIES:
        v = G.uniform_verdict()[fam]
        assert v["double_narrow"] == [], (fam, v["double_narrow"])


def test_the_uniform_count() -> None:
    """Result: complete census over all 182 forms of DELTA_FAMILIES and all 563 forms of R_FAMILIES = ('shares',
    '1+u', '1-u', 'X/Y') across the 13 distinct non-zero uniform_slots(): 65 delta forms and 63 r forms pass the
    leptons within 2 PDG errors, with 0 double hits (narrow or wide) for either; expected double wide hits < 1. The
    PDG target stands below."""
    u = G.uniform_count()
    assert u["delta"]["tried"] == U_DELTA_TRIED and u["delta"]["passed"] == U_DELTA_PASSED, u["delta"]
    assert u["r"]["tried"] == U_R_TRIED and u["r"]["passed"] == U_R_PASSED, u["r"]
    assert u["delta"]["double_narrow"] == 0
    assert u["delta"]["double_wide"] == U_DELTA_DOUBLE_WIDE, u["delta"]
    assert u["delta"]["expected_wide"] < 1, u["delta"]
    assert u["r"]["double_narrow"] == 0 and u["r"]["double_wide"] == U_R_DOUBLE_WIDE, u["r"]


def test_the_free_shapes_are_counted() -> None:
    """Free forms per sector: the distinct values of each shape in its domain, and at every quark target the local
    chance (the share of the band [t/2, 3t/2] the candidates' narrow windows cover). Prediction P5 said 0.1 to 0.4 for
    p/q; it is about one half at the up targets and about nine tenths at the down targets: a narrow hit there is near
    certain by chance. In the wide window every quark band is covered whole."""
    n = {shape: len(G.free_candidates(shape)) for shape in G.FREE_SHAPES}
    assert n == FREE_COUNTS, n
    v = G.free_verdict()
    for b in ("up", "minus_up"):
        assert 0.45 < v["p/q", b, "delta"]["local_narrow"] < 0.55, (b, v["p/q", b, "delta"])
    for b in ("down", "minus_down"):
        assert v["p/q", b, "delta"]["local_narrow"] > 0.85, (b, v["p/q", b, "delta"])
    for shape in ("p/q", "sigma_e sigma_o(a/b)"):
        for b in QUARK_BRANCHES:
            assert v[shape, b, "delta"]["local_wide"] == 1, (shape, b)
    # the leptons: 2/9 is a narrow hit of p/q and of sigma_e sigma_o(a/b), at a local chance near one per cent
    assert v["p/q", "leptons", "delta"]["narrow_hits"] == ["2/9"]
    assert v["p/q", "leptons", "delta"]["local_narrow"] < 0.02
    c = G.free_count()
    assert {s: c[s]["narrow_hit"] for s in G.FREE_SHAPES} == FREE_NARROW_HITS, c


def test_the_two_guides_of_the_brief() -> None:
    """delta_down near 2/19 (19 = E of the quark doublet), delta_up near 2/33 (33 = E of the down mediant) and 2/31
    (31 = E of the up mediant), all inside the wide window only (2/19 was inside the narrow one while the masses ran with
    the package's own alpha_s = 1/10, before run 2935); uniform n/X expressions for
    2/doublet E and 2/mediant E. Their narrow-window and lepton-passing target stands below."""
    g = G.guides()
    assert g["2/19", "down"]["wide"] and not g["2/19", "down"]["narrow"], g["2/19", "down"]
    assert g["2/33", "up"]["wide"] and g["2/31", "up"]["wide"], (g["2/33", "up"], g["2/31", "up"])
    f = G.uniform_forms()["n/X"]
    assert f["2/doublet E"] == (Fraction(2, 15), Fraction(2, 19), Fraction(2, 19)), f["2/doublet E"]
    assert f["2/mediant E"] == (Fraction(2, 21), Fraction(2, 31), Fraction(2, 33)), f["2/mediant E"]


def test_the_single_wide_hits_of_the_uniform_forms() -> None:
    """Result: enumerating all 182 forms of DELTA_FAMILIES and 563 forms of R_FAMILIES across uniform_slots(), the only
    uniform delta forms that pass the leptons and hit one quark sector in the wide window are five in 'lepton scaled',
    one in 'n/X' and one in 'sigma_e sigma_o'; none of R_FAMILIES hits any quark branch."""
    v = G.uniform_verdict()
    assert {f: v[f]["single_wide"] for f in G.DELTA_FAMILIES if v[f]["single_wide"]} == {
        "lepton scaled": ["2/9 x lep/doublet lo", "2/9 x doublet D/lep", "2/9 x lep/fused hi", "2/9 x lep/colour sum D",
                          "2/9 x lep/mediant hi"],
        "n/X": ["2/colour sum D"], "sigma_e sigma_o": ["singlet lo/colour sum D"]}
    assert all(not v[f]["single_wide"] for f in G.R_FAMILIES)


def _uniform_today() -> str:
    u = G.uniform_count()
    return (f"delta: 0 double hits narrow (0 wide) across {u['delta']['passed']} lepton-passing forms of "
            f"{u['delta']['tried']} (7 single wide hits); r: 0 double hits narrow (0 wide, "
            f"0 single wide) across {u['r']['passed']} lepton-passing forms of {u['r']['tried']}")


@expected_failure(_uniform_today)
def test_target_a_uniform_form_hits_both_quark_sectors() -> None:
    """Target (PDG, data.pdg via quark_angle.triple at one scale): a uniform delta form of DELTA_FAMILIES and a
    uniform r form of R_FAMILIES that pass the leptons within 2 PDG errors each hit an up branch and a down branch at
    once in the narrow window (2 PDG errors)."""
    u = G.uniform_count()
    assert u["delta"]["double_narrow"] > 0 and u["r"]["double_narrow"] > 0


def _guides_today() -> str:
    g = G.guides()
    passed = {n for fam in G.DELTA_FAMILIES for n, _ in G.uniform_verdict()[fam]["passes"]}
    return (f"2/19 on down and 2/33 and 2/31 on up lie outside the narrow window (pulls "
            f"{g['2/19', 'down']['pull']:+.2f}, {g['2/33', 'up']['pull']:+.2f}, {g['2/31', 'up']['pull']:+.2f}; "
            f"inside the wide one); read uniformly, 2/doublet E gives leptons 2/15 and 2/mediant E gives 2/21 against 2/9 "
            f"(in lepton passes: {'2/doublet E' in passed or '2/mediant E' in passed})")


@expected_failure(_guides_today)
def test_target_the_mediant_and_doublet_guides_hit_narrowly_and_uniformly() -> None:
    """Target (PDG, data.pdg via quark_angle.triple at one scale and pole leptons): the doublet-E and mediant-E
    guides (2/19, 2/33, 2/31) hit both sectors in the narrow window (2 PDG errors) and pass the leptons as uniform
    n/X forms."""
    g = G.guides()
    passed = {n for fam in G.DELTA_FAMILIES for n, _ in G.uniform_verdict()[fam]["passes"]}
    assert g["2/19", "down"]["narrow"] and (g["2/33", "up"]["narrow"] or g["2/31", "up"]["narrow"])
    assert "2/doublet E" in passed and "2/mediant E" in passed


# values filled from the first green run (listed in the lab notes' slips where a prediction did not state them)
U_DELTA_TRIED, U_DELTA_PASSED, U_DELTA_DOUBLE_WIDE = 182, 65, 0
U_R_TRIED, U_R_PASSED, U_R_DOUBLE_WIDE = 563, 63, 0
FREE_COUNTS = {"p/q": 386, "sigma_e sigma_o(a/b)": 381, "r shares": 304, "r 1+-u": 762, "r p/q": 490}
FREE_NARROW_HITS = {"p/q": 4, "sigma_e sigma_o(a/b)": 2, "r shares": 1, "r 1+-u": 3, "r p/q": 0}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
