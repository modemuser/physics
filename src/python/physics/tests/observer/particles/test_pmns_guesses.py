"""Guesses for the neutrino mixing from the structure's own angles (run 2584; physics.observer.particles.pmns_guesses).

GUESSING MODE: every candidate is a guide, counted by its shape, with the chance of a hit. The tests state the hits
(a target not reached is an expected failure, tests/targets.py), the counts and the chances, the whole-matrix
patterns with their chi^2, and the phase and the Jarlskog invariant of the pattern that holds. Measured values only
through data.pdg."""
from __future__ import annotations

import cmath
import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.math.alphabet import DALETH as DAY
from physics.data import pdg as M
from physics.observer.particles import pmns_guesses as G
from physics.tests.targets import expected_failure, run_module


def test_the_standard_form_round_trips() -> None:
    """angles(pdg_matrix(s12, s23, s13, delta)) gives the four back (delta in units of pi, in [0, 2)), and the Jarlskog
    invariant is s12 c12 s23 c23 s13 c13^2 sin(delta)."""
    for s12, s23, s13, d in ((0.3, 0.55, 0.02, 1.3), (0.31, 0.45, 0.03, 0.4), (0.5, 0.5, 0.01, 1.5)):
        U = G.pdg_matrix(s12, s23, s13, d)
        assert np.allclose(U @ U.conj().T, np.eye(3), atol=1e-12)
        a = G.angles(U)
        for k, v in (("s12", s12), ("s23", s23), ("s13", s13), ("delta", d)):
            assert math.isclose(a[k], v, abs_tol=1e-10), (k, a[k], v)
        c = lambda s: math.sqrt(1 - s)
        J = math.sqrt(s12 * s23 * s13) * c(s12) * c(s23) * c(s13) ** 2 * math.sin(alphabet.half_turn() * d)
        assert math.isclose(G.jarlskog(U), J, abs_tol=1e-12)
    # rephasing rows and columns leaves the angles, the phase and J unchanged
    U = G.pdg_matrix(0.3, 0.55, 0.02, 1.3)
    P = np.diag([cmath.exp(1j * x) for x in (0.4, -1.1, 2.0)])
    Q = np.diag([cmath.exp(1j * x) for x in (0.7, 0.2, -0.5)])
    a, b = G.angles(U), G.angles(P @ U @ Q)
    assert all(math.isclose(a[k], b[k], abs_tol=1e-10) for k in a)


def test_the_vocabulary_is_read_from_the_structure() -> None:
    """The tick's angles on R^8 are 0, +-6, +-10, +-12, 15 thirtieths of a turn (positive ones 6, 10, 12, 15); E8's
    Coxeter element's smallest is 1 (the smallest turn); the holon's ladder |u| is 0, 1/19, 1/5, 1/3; the side shares
    at u = 1/3 are the thirds and sigma_e sigma_o = 2/9; phi^2 = phi + 1."""
    assert G.tick_thirtieths() == (6, 10, 12, 15)
    assert G.smallest_turn() == Fraction(1, DAY)
    assert G.ladder() == (Fraction(0), Fraction(1, 19), Fraction(1, 5), Fraction(1, 3))
    assert G.thirds() == (Fraction(1, 3), Fraction(2, 3))
    assert math.isclose(G.PHI ** 2, G.PHI + 1)
    turns = G.structural_angles()
    assert Fraction(1, DAY) in turns and Fraction(1, 2 * DAY) in turns and Fraction(1, 2) in turns
    assert len(turns) == len(set(turns)) == 9                 # half of 12/30 is 6/30: nine, not ten


def test_targets_come_from_the_pdg_reader() -> None:
    """The five targets are the PDG's (normal ordering) through data.pdg; the splitting ratio is
    dm2_21/dm2_32 with errors in quadrature."""
    pm = M.pmns("normal")
    t = G.targets()
    assert t["s12"].value == pm["sin2_theta12"].value and t["s13"].value == pm["sin2_theta13"].value
    assert t["s23"].value == pm["sin2_theta23"].value and t["delta"].value == pm["delta_cp"].value
    r = pm["dm2_21"].value / pm["dm2_32"].value
    assert math.isclose(t["ratio"].value, r)
    assert 0 < t["ratio"].plus < t["ratio"].value


def test_the_shapes_are_counted() -> None:
    """Every shape has candidates for every quantity it serves; chances are in [0, 1] and grow with n_sigma."""
    table = G.census()
    for (shape, q), row in table.items():
        assert row["count"] > 0, (shape, q)
        assert 0 <= row["chance_1"] <= row["chance_2"] <= 1, (shape, q, row)
        assert row["hits_1"] <= row["hits_2"] <= row["count"]


def test_theta13_from_the_smallest_turn() -> None:
    """Guess S3: sin^2 theta13 = sin^2(2 pi/DAY)/2 (the literature's lambda^2/2 with the structure's smallest turn for
    lambda) is within 1 sigma of the PDG's; phi^-8 (golden) is within 1 sigma too. The chance of the small-turn shape
    hitting theta13 at 2 sigma is under a tenth; of all shapes together between 0.3 and 0.7. The literature's form with
    the CKM's own lambda, and the counts' rationals, clocks and thirds, are the targets
    test_theta13_from_the_measured_cabibbo_angle and test_theta13_from_a_rational_or_a_clock_of_the_counts."""
    small = G.candidates("small turn", "s13")
    x = small["sin^2(2pi/DAY)/2"]
    assert math.isclose(x, math.sin(alphabet.turn() / DAY) ** 2 / 2)
    assert abs(G.pull("s13", x)) < 1
    assert abs(G.pull("s13", G.candidates("golden", "s13")["phi^-8"])) < 1
    assert G.census()[("small turn", "s13")]["chance_2"] < 0.1
    assert 0.3 < G.combined_chance("s13", 2) < 0.7


@expected_failure("with the CKM's measured lambda, lambda^2/2 lies beyond 2 sigma of sin^2 theta13; the structure's "
                  "smallest turn in its place is within 1 sigma (run 2584)")
def test_theta13_from_the_measured_cabibbo_angle() -> None:
    """Target (PDG): the literature's sin^2 theta13 = lambda^2/2 with the CKM's measured lambda gives the measured
    sin^2 theta13 within 2 sigma."""
    assert abs(G.pull("s13", G.candidates("small turn", "s13")["lambda_CKM^2/2"])) < 2


@expected_failure("no rational of the counts reaches theta13 (the smallest is 1/DAY), and the clock and thirds shapes "
                  "have no candidate within 2 sigma; only the small turn and the golden shape reach it (run 2584)")
def test_theta13_from_a_rational_or_a_clock_of_the_counts() -> None:
    """Target (PDG): a rational of the counts, or a candidate of the clock or of the thirds, gives the measured
    sin^2 theta13 within 2 sigma."""
    assert any(G.census()[(shape, "s13")]["hits_2"] > 0 for shape in ("rationals", "clock", "thirds"))


def test_single_angles_theta12_and_theta23() -> None:
    """s12: 3/10 (rationals, thirds' sigma_e/2 at u = 1/5) and phi^-1/2 (golden) within 1 sigma; the clock's nearest
    candidate is sin^2 of a tenth of a turn, 0.345. s23: 8/15 on the value; 1/2 within 2 sigma. The rationals' chance
    for s12 and s23 is near one: those hits weigh nothing. The splitting ratio is the target below."""
    c = G.census()
    assert c[("rationals", "s12")]["best"][0] == "3/10" and abs(c[("golden", "s12")]["best"][2]) < 1
    assert math.isclose(G.candidates("clock", "s12")["sin^2(1/10 turn)"], math.sin(alphabet.turn() / 10) ** 2)
    assert c[("rationals", "s23")]["best"][0] == "8/15" and abs(G.pull("s23", 1 / 2)) < 2
    assert c[("rationals", "s12")]["chance_2"] > 0.9 and c[("rationals", "s23")]["chance_2"] > 0.9


def _ratio_today() -> str:
    c = G.census()
    near = sorted((abs(c[(s, "ratio")]["best"][2]), c[(s, "ratio")]["best"][0]) for s in G.SHAPES if (s, "ratio") in c)
    return ("no shape has a candidate within 2 sigma of the measured dm2_21/dm2_32 "
            f"({G.targets()['ratio'].value:.4f}); nearest " + ", ".join(f"{n} at {x:.1f} sigma" for x, n in near[:3]))


@expected_failure(_ratio_today())
def test_target_a_shape_gives_the_splitting_ratio() -> None:
    """Target (PDG, data.pdg.pmns, normal ordering): a candidate of the structure's shapes gives the measured
    ratio of the neutrino splittings dm2_21/dm2_32 within 2 sigma."""
    c = G.census()
    assert any(c[(s, "ratio")]["hits_2"] > 0 for s in G.SHAPES if (s, "ratio") in c)


def test_the_phase_alone_says_nothing() -> None:
    """Guess S4: the thirtieths of a turn are finer than the phase's error: a hit at 2 sigma is certain."""
    row = G.census()[("phase", "delta")]
    assert row["hits_2"] > 0 and row["chance_2"] == 1


def test_the_bare_patterns_have_no_theta13() -> None:
    """Guess W1: TBM, BM, GR1 and GR2 have sin^2 theta13 = 0 and s23 = 1/2; the trimaximal F3 has s13 = 1/3. The
    measured angles are reached only with the charged leptons' correction by the smallest turn
    (test_whole_patterns_ranked)."""
    for name, U in G.left_matrices().items():
        a = G.angles(U)
        assert math.isclose(a["s13"], Fraction(1, 3) if name == "F3" else 0, abs_tol=1e-12), name
        if name != "F3":
            assert math.isclose(a["s23"], 1 / 2, abs_tol=1e-12), name


def test_whole_patterns_ranked() -> None:
    """The whole-matrix family: counted (distinct angle triples), each with chi^2 over the three angles; the patterns
    that hold within 2 sigma on all three are listed, and the chance that a Haar-random triple is hit by some pattern
    of the family is computed."""
    res = G.pattern_results()
    assert len(res) == G.pattern_count()
    held = [r for r in res if r["max_pull"] < 2]
    assert len(held) == 4
    # every held triple is a charged leptons' correction (R^dagger on the left) by the smallest turn, 1/w
    for r in held:
        assert r["side"] == "left" and r["theta"] == Fraction(1, DAY), r
        assert math.isclose(r["angles"]["s13"], math.sin(alphabet.turn() / DAY) ** 2 / 2, rel_tol=1e-12)
    best = res[0]
    assert best["left"] == "GR2" and best["plane"] == "12" and best["psi"] == Fraction(1, 5) and best["swap"]
    tbm = [r for r in held if r["left"] == "TBM"]
    assert len(tbm) == 1 and tbm[0]["plane"] == "12" and tbm[0]["psi"] == Fraction(1, 5) and tbm[0]["chi2"] < 2
    assert G.pattern_count() > 2000
    ch1, ch2 = G.pattern_chance(1, samples=20000), G.pattern_chance(2, samples=20000)
    assert 0 < ch1 < ch2 < 0.02, (ch1, ch2)


def _whole_pattern_one_sigma_today() -> str:
    best = G.pattern_results()[0]
    return (f"0 of {G.pattern_count()} distinct whole-matrix triples hit all three PDG angles within 1 sigma "
            f"(4 hit within 2 sigma); best is {best['left']} ({best['side']} {best['plane']}, theta={best['theta']}, "
            f"psi={best['psi']}, swap={best['swap']}) at max pull {best['max_pull']:.2f} sigma "
            f"(s23 pull {best['pulls']['s23']:+.2f})")


@expected_failure(_whole_pattern_one_sigma_today)
def test_target_a_whole_pattern_hits_within_one_sigma() -> None:
    """Target (PDG, data.pdg.pmns, normal ordering): some pattern of the whole-matrix guess family hits all three
    mixing angles within 1 sigma."""
    assert any(r["max_pull"] < 1 for r in G.pattern_results())


def test_the_prediction() -> None:
    """W3's pattern: delta and J from the one structural phase that holds; stated as a guess to stick our neck out."""
    p = G.prediction()["patterns"]
    assert len(p) == 10
    for q in p:
        assert 0 <= q["delta"] < 2 and abs(q["J"]) < 0.05
    # the clock of five's phase psi = +-1/5 turn: TBM and GR2 give delta = 1.563 pi and 1.566 pi (J = -0.032) with
    # delta within 2 sigma, or 0.437 pi and 0.434 pi (J = +0.032), beyond 4 sigma: the measured phase picks the sign
    near = [q for q in p if abs(q["delta_pull"]) < 2 and q["left"] in ("TBM", "GR2")]
    assert {q["left"] for q in near} == {"TBM", "GR2"} and all(q["psi"] == Fraction(4, 5) for q in near)
    for q in near:
        assert 1.55 < q["delta"] < 1.57 and -0.033 < q["J"] < -0.032 and 1.8 < q["delta_pull"] < 1.9
    far = [q for q in p if q["left"] in ("TBM", "GR2") and q["psi"] == Fraction(1, 5)]
    assert all(q["delta_pull"] < -4 for q in far)
    J_ckm = M.review("J").value
    assert all(abs(q["J"]) > 100 * J_ckm for q in near)          # three orders above the quarks' J


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
