"""Guesses for the quarks' Koide angle and amplitude from the structure's own numbers, counted (run 2582;
physics.observer.particles.angle_guesses).

Uniform forms first (each sector reads its own numbers in the same slot, the leptons' exact 2/9 and r = 1 the filter),
then free forms per sector with the count of distinct values and their density at each target, so the chance of a hit
is explicit. Misses are kept as tests that state the miss."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer.particles import angle_guesses as G
from physics.observer.particles import hand_pairing as H
from physics.observer.particles import quark_angle as QA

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


def test_no_uniform_delta_hits_both_quark_sectors_narrow() -> None:
    """P1 to P3: no uniform delta form that passes the leptons hits an up and a down branch in the narrow window."""
    for fam in G.DELTA_FAMILIES:
        v = G.uniform_verdict()[fam]
        assert v["double_narrow"] == [], (fam, v["double_narrow"])


def test_the_uniform_count() -> None:
    """How many uniform forms were tried, how many passed the leptons, the double hits (up and down at once) and the
    double hits chance gives (the sum over the passing forms of p_up p_down, p the share of the domain a window covers)."""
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
    """delta_down near 2/19 (19 = E of the quark doublet) inside the narrow window; delta_up near 2/33 (33 = E of the
    down mediant) outside it and inside the wide one; each in the p/q shape, whose local chance is stated."""
    g = G.guides()
    assert g["2/19", "down"]["narrow"] and abs(g["2/19", "down"]["pull"]) < 1, g["2/19", "down"]
    assert not g["2/33", "up"]["narrow"] and g["2/33", "up"]["wide"], g["2/33", "up"]
    assert -3 < g["2/33", "up"]["pull"] < -2, g["2/33", "up"]
    # the up sector's own mediant gives 2/31: outside the narrow window, inside the wide one
    assert not g["2/31", "up"]["narrow"] and g["2/31", "up"]["wide"], g["2/31", "up"]
    # read uniformly, the guides fail the leptons: 2/(doublet E) gives them 2/15, 2/(mediant E) 2/21
    f = G.uniform_forms()["n/X"]
    assert f["2/doublet E"] == (Fraction(2, 15), Fraction(2, 19), Fraction(2, 19)), f["2/doublet E"]
    assert f["2/mediant E"] == (Fraction(2, 21), Fraction(2, 31), Fraction(2, 33)), f["2/mediant E"]
    passed = {n for fam in G.DELTA_FAMILIES for n, _ in G.uniform_verdict()[fam]["passes"]}
    assert "2/doublet E" not in passed and "2/mediant E" not in passed


def test_the_single_wide_hits_of_the_uniform_forms() -> None:
    """The uniform delta forms that pass the leptons and hit one quark sector in the wide window: (2/9)(1/3) = 2/27
    for the up branches (the doublet's D over the leptons': CRY-1112's old 2/27 lead, the scheme spread its window),
    and two values near 0.155 for the minus_down branch; no r form hits any quark branch."""
    v = G.uniform_verdict()
    assert v["lepton scaled"]["single_wide"] == ["2/9 x doublet D/lep", "2/9 x lep/fused hi", "2/9 x lep/mediant hi"]
    assert all(not v[f]["single_wide"] for f in G.DELTA_FAMILIES if f != "lepton scaled")
    assert all(not v[f]["single_wide"] for f in G.R_FAMILIES)


# values filled from the first green run (listed in the lab notes' slips where a prediction did not state them)
U_DELTA_TRIED, U_DELTA_PASSED, U_DELTA_DOUBLE_WIDE = 182, 65, 0
U_R_TRIED, U_R_PASSED, U_R_DOUBLE_WIDE = 563, 63, 0
FREE_COUNTS = {"p/q": 386, "sigma_e sigma_o(a/b)": 381, "r shares": 304, "r 1+-u": 762, "r p/q": 490}
FREE_NARROW_HITS = {"p/q": 2, "sigma_e sigma_o(a/b)": 3, "r shares": 1, "r 1+-u": 4, "r p/q": 2}


def main() -> None:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)]
    failed = 0
    for t in tests:
        try:
            t()
            print(f"ok   {t.__name__}", flush=True)
        except Exception as e:                                   # noqa: BLE001
            failed += 1
            print(f"FAIL {t.__name__}: {type(e).__name__}: {e}", flush=True)
    print(f"{len(tests) - failed} ok, {failed} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
