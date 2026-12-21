"""The pairing of a family's two hands (run 2576; physics.observer.particles.hand_pairing).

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

from physics.observer.particles import hand_pairing as H
from physics.observer.particles import quark_angle as QA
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
    """The measured leptons (pole masses) sit on the rule's delta and r within one PDG error (the mass ratios are
    checked canonically in test_koide_table.py::test_T3_the_lepton_mass_ratios).
    tolerance: 1 sigma propagated from PDG charged-lepton mass uncertainties (quark_angle.triple)."""
    t = QA.triple("leptons")
    p = H.prediction("leptons", "triangle")
    assert abs(t.delta - p["delta"]) < t.delta_err
    assert abs(t.r - p["r"]) < t.r_err
    for got, want in zip(p["ratios"], H.measured_ratios("leptons", "quoted")):
        assert abs(got / want - 1) < 10 ** -4, (got, want)


def test_rules_tried_on_the_leptons() -> None:
    """Of eight rules tried on the leptons, only the eighth, the day's joined pairs, gives delta = 2/9; the seven earlier
    give other values (facts of the package: 2/9 is the rule's own number; that it is the measured leptons' is
    test_lepton_rule_against_measured)."""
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


def _quark_rule_today() -> str:
    parts = []
    for law in H.R_LAWS:
        v = H.quark_verdict(law)
        hits = ", ".join(f"{s} {v[s]['delta_hits']} delta and {v[s]['r_hits']} r hits of {v[s]['entries']} entries"
                         for s in ("up", "down"))
        parts.append(f"{law}: {hits}")
    v = H.quark_verdict()
    return ("; ".join(parts) + f"; at one scale the rule's delta is {v['up']['delta_ratio']:.2f} times the up triple's "
            f"and {v['down']['delta_ratio']:.2f} times the down triple's, {v['up']['delta_in_spreads']:.1f} and "
            f"{v['down']['delta_in_spreads']:.1f} scheme spreads away; the hits chance gives over the 8 delta entries: "
            f"{v['up']['delta_chance'] + v['down']['delta_chance']:.2f}")


@expected_failure(_quark_rule_today)
def test_target_the_rule_lands_in_each_quark_triples_window() -> None:
    """Target (PDG, the quark masses at their quoted scales and run to one scale; predictions Q3, Q4): under one of the
    two amplitude laws, the rule's (delta, r) lands in each quark sector's window, max(2 PDG errors, scheme spread),
    on some branch (all positive, or the lightest root negative) at some scale."""
    assert any(all(v[s]["delta_hits"] and v[s]["r_hits"] for s in ("up", "down"))
               for v in (H.quark_verdict(law) for law in H.R_LAWS))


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


@expected_failure(_quark_ratios_today)
def test_target_the_quark_mass_ratios_come_from_the_rule() -> None:
    """Target (PDG, the quark masses run to one scale): the form at the rule's (delta, r = 1) gives each quark triple's
    mass ratios, i.e. its (delta, r) within three of their PDG errors, as the leptons' within one.
    tolerance: 3 sigma (99.7% PDG interval propagated from quark masses run to one scale; 1 sigma for leptons in test_lepton_rule_against_measured)."""
    for sector in ("up", "down"):
        t, p = QA.triple(sector, "common"), H.prediction(sector, "triangle")
        assert abs(t.delta - p["delta"]) <= 3 * t.delta_err and abs(t.r - p["r"]) <= 3 * t.r_err, sector


# ------------------------------------------------------------------------------------------------ run 2812
# energy and mass on the fused pair: the phase is (m/2E)^2, the amplitude the Doppler factor

def test_the_phase_is_the_mass_over_twice_the_energy_squared_and_the_doppler_law_the_clock() -> None:
    """On every sector's fused pair, with the package's own (E, D) = (E_e + E_o, E_e - E_o) and m^2 = 4 E_e E_o
    (composites): the rule's delta = sigma_e sigma_o is m^2/(4 E^2), and the Doppler law's r^2/2 is the clock
    (E - |D|)/(E + |D|) = sigma_-/sigma_+, the Doppler factor squared at the speed |u| = |D|/E. On the leptons
    (E, D, m^2) = (27, -9, 648): speed 1/3, delta = 2/9, r = 1 as under the two older laws."""
    from physics.observer.particles import composites as C
    assert "doppler" in H.R_LAWS
    for sector in ("leptons", "up", "down"):
        (sides,) = {C.sides(C.vsum(pair)) for pair in H.joined_pairs(sector)}
        E, D = C.energy_momentum(sides)
        (u,) = H.rule_u(sector)
        assert abs(u) == Fraction(abs(D), E)
        assert QA.side_product(u) == Fraction(C.mass_squared(sides), 4 * E * E)
        assert H.r_squared(u, "doppler") / 2 == Fraction(E - abs(D), E + abs(D)) == Fraction(min(sides), max(sides))
    assert H.r_squared(THIRD, "doppler") == 1
    assert {C.energy_momentum(C.sides(C.vsum(pair))) for pair in H.joined_pairs("leptons")} == {(27, -9)}


def test_one_tick_swaps_the_sides_and_keeps_the_phase() -> None:
    """The view from the other side is one tick later: the tick carries a fused pair with sides (E_e, E_o) to one with
    (E_o, E_e) (a day has an even number of ticks). Energy, mass and the phase are kept; the momentum changes sign and
    the clock E_e/E_o is inverted: 1/2 becomes 2 on the leptons."""
    from physics.machine import tick
    from physics.observer.particles import composites as C
    w = tick.tick_matrix()
    for sector in ("leptons", "up", "down"):
        for pair in H.joined_pairs(sector):
            v = C.vsum(pair)
            e, o = C.sides(v)
            assert C.sides(tuple(int(x) for x in w @ [int(x) for x in v])) == (o, e)


def test_the_doppler_law_gives_the_up_types_amplitude_at_one_scale() -> None:
    """Target (PDG, the up, charm and top masses run to one scale, the Z mass, all three roots positive): the amplitude
    r of the up type's wheel is the Doppler law's on its fused pair, sides (21, 26): r^2 = 2 x 21/26, r = 1.27098,
    within 2 of its PDG errors (measured 1.27065 +- 0.00029). The law was fixed on the leptons before this was
    computed; a guide, one hit of eight entries (two sectors, two branches, two scales)."""
    (u,) = H.rule_u("up")
    assert H.r_squared(u, "doppler") == Fraction(2 * 21, 26)
    t = QA.triple("up", "common")
    assert abs(math.sqrt(H.r_squared(u, "doppler")) - t.r) <= 2 * t.r_err, (t.r, t.r_err)


def _down_doppler_today() -> str:
    (u,) = H.rule_u("down")
    r = math.sqrt(H.r_squared(u, "doppler"))
    parts = [f"{s}: measured r {QA.triple('down', s).r:.4f}, asking |u| = "
             f"{(1 - QA.triple('down', s).r ** 2 / 2) / (1 + QA.triple('down', s).r ** 2 / 2):.4f}" for s in SCALES]
    return (f"run 2812: the down type's fused pair has sides (25, 26), |u| = {u}, and the Doppler law gives r = {r:.4f}; "
            + "; ".join(parts) + "; and the rule's phase is off for both quark sectors as before (ONE-419)")


@expected_failure(_down_doppler_today)
def test_target_the_doppler_law_gives_the_down_types_amplitude() -> None:
    """Target (PDG, the down, strange and bottom masses, quoted or run to one scale): the down type's amplitude r is
    the Doppler law's on its fused pair, within max(2 PDG errors, the scheme spread)."""
    assert H.quark_verdict("doppler")["down"]["r_hits"]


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


def test_a_fused_pair_has_delta_at_least_four_twenty_fifths() -> None:
    """The largest |u| over every sum of two roots is 3/5, so delta = sigma_e sigma_o = (1 - u^2)/4 of any fused pair
    is at least 4/25 (a fact of the package; whether the quarks' angles lie within that reach is the target below)."""
    assert H.largest_pair_u() == Fraction(3, 5)
    assert QA.side_product(H.largest_pair_u()) == Fraction(4, 25)


QUARK_SECTORS = {"up": ("up", "minus_up"), "down": ("down", "minus_down")}
SCALES = ("quoted", "common")


def _pair_reach_today() -> str:
    top = H.largest_pair_u()
    asks = ", ".join(f"{b} {s} {H.needed_u(QA.triple(b, s).delta):.3f}"
                     for bs in QUARK_SECTORS.values() for b in bs for s in SCALES)
    return (f"a sum of two roots has |u| at most {top} (delta at least {QA.side_product(top)}); the quark triples ask "
            f"|u| = sqrt(1 - 4 delta): {asks}")


@expected_failure(_pair_reach_today)
def test_target_a_fused_pair_reaches_each_quark_sectors_angle() -> None:
    """Target (PDG, the quark masses at their quoted scales and run to one scale): each quark sector's angle, on one of
    its branches (all positive, or the lightest root negative) at one of the two scales, lies within the reach of a
    fused pair of roots: delta at least 4/25, the side |u| = sqrt(1 - 4 delta) it asks at most the largest |u| of a sum
    of two roots."""
    top = H.largest_pair_u()
    for sector, branches in QUARK_SECTORS.items():
        assert any(H.needed_u(QA.triple(b, s).delta) <= top for b in branches for s in SCALES), sector


def test_one_hop_a_colour_gives_these_deltas() -> None:
    """A guide, not fixed by the structure: delta = sigma_e sigma_o/3 for the quarks (one hop instead of one tick) gives
    0.0824 (up) and 0.0833 (down) (facts of the package; where they land against the PDG's triples is below)."""
    v = H.hop_variant()
    for sector, want in (("up", 0.0824), ("down", 0.0833)):
        (u,) = H.rule_u(sector)
        assert float(QA.side_product(u) / QA.HOPS_A_TICK) == v[sector, "common"]["delta"]
        assert math.isclose(v[sector, "common"]["delta"], want, abs_tol=10 ** -4), (sector, v[sector, "common"])


def test_one_hop_a_colour_lands_in_the_up_triples_window_at_the_quoted_scales() -> None:
    """Agreement, at the quoted scales only, where the scheme spread is the window: the one-hop delta of the up sector
    lies within max(2 PDG errors, scheme spread) of the up triple's, on both branches."""
    v = H.hop_variant()
    assert v["up", "quoted"]["hit"] and v["minus_up", "quoted"]["hit"]


def _hop_today() -> str:
    v = H.hop_variant()
    return "the one-hop delta against each triple, in scheme spreads: " + ", ".join(
        f"{b} {s} {x['in_spreads']:+.1f}" + (" (in the window)" if x["hit"] else "") for (b, s), x in sorted(v.items()))


@expected_failure(_hop_today)
def test_target_one_hop_a_colour_lands_in_every_quark_triples_window() -> None:
    """Target (PDG, the quark masses at their quoted scales and run to one scale): the one-hop delta lands in every
    quark triple's window, max(2 PDG errors, scheme spread), on both branches and at both scales."""
    assert all(x["hit"] for x in H.hop_variant().values())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
