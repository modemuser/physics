"""The pairing of a family's two hands (run 2576; physics.particles.hand_pairing).

The rule is fixed on the leptons first: a sector's mass pair is the doublet root and the singlet root that the lifted
day's Dirac block joins (the Yukawa vertex as a root sum, singlet = doublet + a standing root); the pair fused into one
vector is read by its sides, u = (E_e - E_o)/(E_e + E_o), and Koide's delta = sigma_e sigma_o = (1 - u^2)/4. Two laws for
the amplitude r are carried (the triangle, r = 1; the shares, r^2 = sigma_+/(2 sigma_-)); on the leptons both give r = 1.
The lepton tests were written and seen red before the quark side was computed. Exploring: a match is a guide; a target
the package does not reach is a test that states it, marked an expected failure (rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.particles import hand_pairing as H
from physics.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

THIRD = Fraction(1, 3)


# ------------------------------------------------------------------------------------------------ the lepton rule

def test_lepton_pairs_census() -> None:
    """Every pair (charge -1 root of L, root of e): the 30 with <a, b> = 1 stand on different ring places, their
    difference is a standing neutral L root (H_d), and they fuse to |u| = 1/3; the 20 with <a, b> = 0 share a place,
    have no root between them and fuse to |u| = 3/5."""
    c = H.pair_census("leptons")
    assert c == {(1, False, THIRD, True): 30, (0, True, Fraction(3, 5), False): 20}, c


def test_day_joins_exactly_the_vertex_pairs() -> None:
    """The lifted day's Dirac block e|L(-1) is non-zero exactly on the pairs whose difference is a standing root (a
    corner: a line a meets h with <a, h> = -1 and becomes a + h); its entries there are +-15."""
    assert H.joined_pairs("leptons") == H.vertex_pairs("leptons")
    assert len(H.joined_pairs("leptons")) == 30
    assert H.entry_sizes("leptons") == {15}


def test_lepton_rule_gives_two_ninths_and_r_one() -> None:
    """The rule: one |u| on the joined pairs, 1/3; delta = sigma_e sigma_o = 2/9; r = 1 under both laws (Q = 2/3)."""
    assert H.rule_u("leptons") == frozenset({THIRD})
    assert H.rule_delta("leptons") == frozenset({Fraction(2, 9)})
    for law in H.R_LAWS:
        assert H.rule_r_squared("leptons", law) == frozenset({Fraction(1)}), law


def test_lepton_rule_against_measured() -> None:
    """The measured leptons (pole masses) sit on the rule's delta and r within one PDG error; the masses the form gives
    from (delta, r) match the measured ratios to the tau within a part in ten thousand."""
    t = QA.triple("leptons")
    p = H.prediction("leptons", "triangle")
    assert abs(t.delta - p["delta"]) < t.delta_err
    assert abs(t.r - p["r"]) < t.r_err
    for got, want in zip(p["ratios"], H.measured_ratios("leptons", "quoted")):
        assert abs(got / want - 1) < 10 ** -4, (got, want)


def test_rules_tried_on_the_leptons() -> None:
    """Seven earlier rules miss 2/9 on the leptons; the eighth, the day's joined pairs, is the only one that gives it."""
    tried = H.lepton_rules_tried()
    hits = [k for k, v in tried.items() if v == frozenset({Fraction(2, 9)})]
    assert hits == ["joined by the day"], tried
    assert len(tried) == 8


# ------------------------------------------------------------------------------------------------ the quarks (written
# after the lepton rule was fixed and before the quark side was computed: the predictions Q1, Q2 of the lab notes)

def test_quark_joined_pairs_are_vertex_pairs() -> None:
    """Q1: the day joins exactly the vertex pairs: up 60 of 225 (same colour, different places), down 90 of 450."""
    for sector, n in (("up", 60), ("down", 90)):
        assert H.joined_pairs(sector) == H.vertex_pairs(sector), sector
        assert len(H.joined_pairs(sector)) == n, (sector, len(H.joined_pairs(sector)))


def test_quark_rule_gives_one_u_a_sector() -> None:
    """Q2: one |u| on each quark sector's joined pairs."""
    for sector in ("up", "down"):
        assert len(H.rule_u(sector)) == 1, (sector, H.rule_u(sector))


def test_quark_rule_values() -> None:
    """The rule's |u|: up 5/47, the fused pair (21, 26) on all 60; down 1/51, (25, 26) on all 90. delta = sigma_e sigma_o =
    546/2209 (up) and 650/2601 (down). The guess of Q2 (|u| in {1/19, 1/9, 1/5}) failed: the fused pairs are not roots
    and carry their own energies 47 and 51 (the leptons' 27)."""
    assert H.rule_u("up") == frozenset({Fraction(5, 47)})
    assert H.rule_u("down") == frozenset({Fraction(1, 51)})
    assert H.rule_delta("up") == frozenset({Fraction(546, 2209)})
    assert H.rule_delta("down") == frozenset({Fraction(650, 2601)})
    assert H.rule_r_squared("up", "shares") == frozenset({Fraction(13, 21)})
    assert H.rule_r_squared("down", "shares") == frozenset({Fraction(13, 25)})


def test_quark_rule_misses() -> None:
    """Q3, Q4: no hit for delta or r in any branch (all-positive and the lightest root negative) at either scale, under
    either amplitude law. At one scale (the rule's scale) the rule's delta is 4.06 times the up triple's and 2.38 times
    the down triple's, 13.7 and 30.3 scheme spreads away; the hits chance gives over the 8 delta entries: 0.15."""
    for law in H.R_LAWS:
        v = H.quark_verdict(law)
        for sector in ("up", "down"):
            assert v[sector]["delta_hits"] == 0 and v[sector]["r_hits"] == 0, (law, sector)
            assert v[sector]["entries"] == 4
        assert 4.05 < v["up"]["delta_ratio"] < 4.06 and 2.38 < v["down"]["delta_ratio"] < 2.39
        assert 13 < v["up"]["delta_in_spreads"] < 14 and 30 < v["down"]["delta_in_spreads"] < 31
        assert 0.14 < v["up"]["delta_chance"] + v["down"]["delta_chance"] < 0.16


def test_quark_mass_ratios_of_the_form() -> None:
    """Q5: the form at the rule's (delta, r = 1) gives m_2/m_3 = 0.0671 (up) and 0.0679 (down), m_1/m_3 = 3.86e-5 and
    2.55e-5 (a fact of the package; that they are the measured ratios is the target below)."""
    want = {"up": (3.8616e-5, 0.067055), "down": (2.5486e-5, 0.067925)}
    for sector, (r13, r23) in want.items():
        got = H.prediction(sector, "triangle")["ratios"]
        assert math.isclose(got[0], r13, rel_tol=10 ** -4) and math.isclose(got[1], r23, rel_tol=10 ** -4), (sector, got)


def _quark_ratios_today() -> str:
    parts = []
    for sector in ("up", "down"):
        got, want = H.prediction(sector, "triangle")["ratios"], H.measured_ratios(sector, "common")
        parts.append(f"{sector}: m_1/m_3 {got[0]:.3g}, m_2/m_3 {got[1]:.4f} against {want[0]:.3g}, {want[1]:.4g}")
    return "the form at the rule's (delta, r = 1), against the PDG masses at one scale: " + "; ".join(parts)


@expected_failure(_quark_ratios_today())
def test_target_the_quark_mass_ratios_come_from_the_rule() -> None:
    """Target (PDG, the quark masses run to one scale): the form at the rule's (delta, r = 1) gives each quark triple's
    mass ratios, i.e. its (delta, r) within three of their PDG errors, as the leptons' within one."""
    for sector in ("up", "down"):
        t, p = QA.triple(sector, "common"), H.prediction(sector, "triangle")
        assert abs(t.delta - p["delta"]) <= 3 * t.delta_err and abs(t.r - p["r"]) <= 3 * t.r_err, sector


# ------------------------------------------------------------------------------------------------ after the quarks
# (computed after the quark side: guides, counted in the lab notes)

def test_the_chronon_is_the_fused_pairs_momentum() -> None:
    """On every joined pair, in all three sectors, the fused pair's momentum D = E_e - E_o is minus its hypercharge
    chronon f = -6(Y_L + Y_R) (walk_spin): (E, D, f) = (27, -9, 9) leptons, (47, -5, -5) up, (51, -1, 1) down, so
    |u| = |f|/E. The chronon fixes the numerator of the angle; it is no free factor to change it."""
    assert H.chronon_numerator("leptons") == {(27, -9, 9)}
    assert H.chronon_numerator("up") == {(47, -5, -5)}
    assert H.chronon_numerator("down") == {(51, -1, 1)}


def test_colour_and_gluon_keep_delta_near_a_quarter() -> None:
    """Two colour factors the structure fixes: the three colours' pairs summed (15/61 up, 3/73 down) and a pair fused
    with one gluon (5/27, 5/67, 5/107 up; 1/31, 1/71, 1/111 down): every delta stays above 2/9."""
    assert H.colour_sum_u("up") == frozenset({Fraction(15, 61)})
    assert H.colour_sum_u("down") == frozenset({Fraction(3, 73)})
    assert H.with_one_gluon_u("up") == frozenset({Fraction(5, 27), Fraction(5, 67), Fraction(5, 107)})
    assert H.with_one_gluon_u("down") == frozenset({Fraction(1, 31), Fraction(1, 71), Fraction(1, 111)})
    for sector in ("up", "down"):
        for u in H.colour_sum_u(sector) | H.with_one_gluon_u(sector):
            assert QA.side_product(u) > Fraction(2, 9)


def test_no_pair_of_roots_reaches_the_quark_angles() -> None:
    """The largest |u| over every sum of two roots is 3/5, so delta = sigma_e sigma_o of a fused pair is at least 4/25; the
    all-positive quark triples need |u| = sqrt(1 - 4 delta) of 0.75 to 0.87 at both scales: no pairing of two hands
    under delta = sigma_e sigma_o can give them. (The lightest-down-negative branch needs 0.58 to 0.60.)"""
    assert H.largest_pair_u() == Fraction(3, 5)
    floor = QA.side_product(H.largest_pair_u())
    assert floor == Fraction(4, 25)
    for branch in ("up", "down", "minus_up"):
        for scale in ("quoted", "common"):
            t = QA.triple(branch, scale)
            assert t.delta < floor and H.needed_u(t.delta) > 0.74, (branch, scale)
    for scale in ("quoted", "common"):
        assert 0.57 < H.needed_u(QA.triple("minus_down", scale).delta) < 0.61


def test_one_hop_a_colour_guide() -> None:
    """A guide, not fixed by the structure: delta = sigma_e sigma_o/3 for the quarks (one hop instead of one tick) gives
    0.0824 (up) and 0.0833 (down). Up: inside the scheme spread at the quoted scales (both branches), 1.6 and 1.1
    spreads off at one scale; down: 4.5 to 11.9 spreads off. A hit at the quoted scales only, where the scheme spread
    is the window."""
    v = H.hop_variant()
    assert v["up", "quoted"]["hit"] and v["minus_up", "quoted"]["hit"]
    assert not v["up", "common"]["hit"] and not v["minus_up", "common"]["hit"]
    assert not any(v[b, s]["hit"] for b in ("down", "minus_down") for s in ("quoted", "common"))

def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
