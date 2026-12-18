"""The two pairs of whole counts a root has over a day, and which one each law reads.

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. The day's bits g_t = <w^t a, theta> (modem.readout.bits) give a root two pairs of whole counts:

  the ticks   (E, Q): E empty ticks (g_t = 0), Q ticks with a bit; alpha = E/30, omega = Q/30, u = omega - alpha.
              The owner's definition: alpha the share of empty ticks, omega of ticks with a bit, alpha + omega = 1.
  the sides   (E_e, E_o): the squared bits summed over even and odd ticks (modem.screen.reflect.sides); the side shares
              sigma_e = E_e/B, sigma_o = E_o/B, B = E_e + E_o, and u_s = sigma_e - sigma_o.

The projection (modem.projection.from_counts) reads either: from_counts(E, Q) the ticks, from_counts(E_o, E_e) the
sides. The facts tested here:

  P1  the two censuses over the 240 roots;
  P2  the two readings differ on every root (|u| != |u_s| on all 240);
  P3  the share product 2/9 stands in both pairs, on disjoint roots: alpha omega = 2/9 on the 6 gluons (sides equal
      there), sigma_e sigma_o = 2/9 on the 12 X roots (ticks equal there);
  P4  the link: B = Q + sum_t (g_t^2 - 1) over the ticks with a bit (Q + 3 n_2 on a root, n_2 the ticks with |g| = 2),
      E_e - E_o = f s_2/15 = -12 Y T3; so the ticks are a function of the sides on the roots, the sides are not a
      function of the ticks (the charges split them);
  P5  the projection's u = 1/3 at eta = (ln 2)/2 (CRY-NEW-369's root) stands in both pairs, on different roots;
  P6  the decisive one: the leptons' phase arg c = 2/9 (CRY-NEW-390, observer.particles.koide_table) reads the SIDES of the
      fused Yukawa pair; the tick shares of the pair, of its parts and of their mediant give no 2/9;
  P7  every law that calls the projection on a root, with the pair it reads.

Run: python -m physics.tests.modem.demodulation.test_two_pairs
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

import sympy as sp

from physics.math import kind as P
from physics.math.e8 import ROOTS, Root
from physics.modem.screen import reflect
from physics.machine import tick
from physics.modem import readout
from physics.modem import projection as J
from physics.modem.demodulation import two_pairs as TP
from physics.tests.targets import run_module
from physics.observer import dictionary

ROOTS = [Root(r) for r in ROOTS]


# ---- P1: the two censuses ---------------------------------------------------------------------------------------------

def test_the_tick_pair_census() -> None:
    """(E, Q) over the 240 roots: 2 (0, 30), 6 (10, 20), 60 (14, 16), 52 (15, 15), 60 (16, 14), 50 (18, 12),
    10 (24, 6); E + Q = 30 on every root; alpha, omega = E/30, Q/30."""
    c = Counter(TP.ticks(a) for a in ROOTS)
    assert c == {(0, 30): 2, (10, 20): 6, (14, 16): 60, (15, 15): 52, (16, 14): 60, (18, 12): 50, (24, 6): 10}
    for a in ROOTS:
        E, Q = TP.ticks(a)
        assert TP.ticks(a) == readout.counts(a) and TP.tick_shares(a) == (Fraction(E, tick.DAY), Fraction(Q, tick.DAY))


def test_the_side_pair_census() -> None:
    """(E_e, E_o) over the 240 roots: 2 (15, 15), 6 (10, 10), 30 each (9, 10) and (10, 9), 6 each (5, 10) and (10, 5),
    20 each (6, 9) and (9, 6), 60 (7, 7), 50 (6, 6), 10 (3, 3); sigma_e, sigma_o = E_e/B, E_o/B."""
    c = Counter(TP.sides(a) for a in ROOTS)
    assert c == {(15, 15): 2, (10, 10): 6, (9, 10): 30, (10, 9): 30, (5, 10): 6, (10, 5): 6, (6, 9): 20, (9, 6): 20,
                 (7, 7): 60, (6, 6): 50, (3, 3): 10}
    for a in ROOTS:
        ev, od = TP.sides(a)
        assert (ev, od) == reflect.sides(a) and TP.side_shares(a) == (Fraction(ev, ev + od), Fraction(od, ev + od))


# ---- P2, P3: they differ everywhere; 2/9 on disjoint roots ------------------------------------------------------------

def test_the_two_pairs_read_differently_on_every_root() -> None:
    """|u| = |omega - alpha| and |u_s| = |sigma_e - sigma_o| differ on all 240 roots: |u| in {1, 1/3, 1/15, 0, 1/5,
    3/5}, |u_s| in {0, 1/19, 1/5, 1/3}; where one is 0 the other is not."""
    assert all(abs(TP.tick_u(a)) != abs(TP.side_u(a)) for a in ROOTS)
    assert {abs(TP.tick_u(a)) for a in ROOTS} == {Fraction(1), Fraction(1, 3), Fraction(1, 15), 0, Fraction(1, 5),
                                                  Fraction(3, 5)}
    assert {abs(TP.side_u(a)) for a in ROOTS} == {0, Fraction(1, 19), Fraction(1, 5), Fraction(1, 3)}


def test_two_ninths_stands_in_both_pairs_on_disjoint_roots() -> None:
    """alpha omega = 2/9 on exactly the 6 gluon roots, whose sides are equal (sigma_e sigma_o = 1/4);
    sigma_e sigma_o = 2/9 on exactly the 12 X roots, whose ticks are equal (alpha omega = 1/4). No root has 2/9 in
    both: the six roots of test_paper's 2/9 (ticks) and the roots of the sides' u = 1/3 are different roots."""
    two_ninths = Fraction(2, 9)
    by_ticks = {a for a in ROOTS if math.prod(TP.tick_shares(a)) == two_ninths}
    by_sides = {a for a in ROOTS if math.prod(TP.side_shares(a)) == two_ninths}
    assert len(by_ticks) == 6 and {dictionary.name(P.particle(a)) for a in by_ticks} == {"gluon"}
    assert len(by_sides) == 12 and {dictionary.name(P.particle(a)) for a in by_sides} == {"X"}
    assert not by_ticks & by_sides
    assert {math.prod(TP.side_shares(a)) for a in by_ticks} == {Fraction(1, 4)}
    assert {math.prod(TP.tick_shares(a)) for a in by_sides} == {Fraction(1, 4)}


# ---- P4: the link ------------------------------------------------------------------------------------------------------

def test_the_sides_sum_is_the_ticks_with_a_bit_plus_the_surplus() -> None:
    """B = E_e + E_o = Q + sum over the ticks with a bit of (g_t^2 - 1), for any vector. On a root |g_t| <= 2, so
    B = Q + 3 n_2; n_2 = 1 on the 60 roots of the left quarks Q, Qbar (B = 19, Q = 16) and 0 on the other 180,
    where B = Q: there the sides split the ticks with a bit into even and odd."""
    for a in ROOTS:
        ev, od = TP.sides(a)
        E, Q = TP.ticks(a)
        n2 = sum(1 for g in readout.bits(a) if abs(g) == 2)
        assert ev + od == Q + TP.surplus(a) == Q + 3 * n2
        assert n2 == (1 if dictionary.name(P.particle(a)) in ("Q", "Qbar") else 0)
    non_roots = ((1, 0, 0, 0, 0, 0, 0, 0), (1, 2, 3, -1, 0, 2, -1, 1),
                 tuple(x + y for x, y in zip(ROOTS[0], ROOTS[5])), (0,) * 8)
    for v in non_roots:
        ev, od = TP.sides(v)
        _, Q = TP.ticks(v)
        assert ev + od == Q + TP.surplus(v) == Q + sum(g * g - 1 for g in readout.bits(v) if g)


def test_the_sides_split_is_the_charges() -> None:
    """E_e - E_o = f s_2/15 = -12 Y T3 (run 2452, modem/test_seesaw.py), f = sum g_t, s_2 = sum (-1)^t g_t; so
    u_s = f s_2 / (15 (Q + surplus)) = -12 Y T3 / (Q + 3 n_2), the link of the two pairs through the charges."""
    for a in ROOTS:
        p = P.particle(a)
        ev, od = TP.sides(a)
        assert ev - od == -12 * p.Y * p.T3
        assert TP.side_u(a) == TP.side_u_from_the_ticks(a) == -12 * p.Y * p.T3 / (TP.ticks(a)[1] + TP.surplus(a))


def test_the_ticks_follow_from_the_sides_not_the_sides_from_the_ticks() -> None:
    """On the 240 roots each side pair has one tick pair (Q = B - 3 [B = 19]); the tick pair (15, 15) carries four
    side pairs, (5, 10), (6, 9), (9, 6), (10, 5): the ticks do not see the charges' split."""
    up: dict = {}
    down: dict = {}
    for a in ROOTS:
        up.setdefault(TP.sides(a), set()).add(TP.ticks(a))
        down.setdefault(TP.ticks(a), set()).add(TP.sides(a))
    assert all(len(v) == 1 for v in up.values())
    assert down[(15, 15)] == {(5, 10), (6, 9), (9, 6), (10, 5)}


# ---- P5: the letter's u = 1/3 ------------------------------------------------------------------------------------------

def test_the_projections_one_third_stands_in_both_pairs() -> None:
    """The projection's u = 1/3 at eta = (ln 2)/2 (CRY-NEW-369; tests/modem/test_first_numbers_modem.py reads the sides):
    in the sides it is the X roots' |u_s|, in the ticks the gluons' |u|; the transcendental is the same, the roots are
    not."""
    tick_third = {a for a in ROOTS if abs(TP.tick_u(a)) == Fraction(1, 3)}
    side_third = {a for a in ROOTS if abs(TP.side_u(a)) == Fraction(1, 3)}
    assert tick_third and side_third and not tick_third & side_third
    assert sp.simplify(2 * J.phi_exact(Fraction(1, 3)) - sp.log(2)) == 0


# ---- P6: the decisive test, the leptons' phase --------------------------------------------------------------------------

def test_the_leptons_phase_reads_the_sides_of_the_fused_pair() -> None:
    """The phase arg c = delta of CRY-NEW-390 (observer.particles.koide_table.phase, hand_pairing's rule) on the Yukawa pairs
    the lifted day joins, (a, b) = (doublet, singlet), fused into a + b:
        leptons  30 pairs, a + b: sides (9, 18), sigma_e sigma_o = 2/9 = delta;   ticks (12, 18), alpha omega = 6/25;
        down     90 pairs:        sides (25, 26),                 650/2601 = delta; ticks (8, 22),         44/225;
        up       60 pairs:        sides (21, 26),                 546/2209 = delta; ticks (9, 21),         21/100.
    The parts' ticks (L (15, 15): 1/4; e^c (24, 6): 4/25) and their mediant (39, 21): 91/400 give no 2/9 either. The
    phase is the side product sigma_e sigma_o; 'alpha omega' with alpha the share of empty ticks does not give it."""
    from physics.observer.particles import hand_pairing as HP
    from physics.observer.particles import koide_table as K
    want = {"leptons": ((9, 18), (12, 18)), "down": ((25, 26), (8, 22)), "up": ((21, 26), (9, 21))}
    for s, (side_pair, tick_pair) in want.items():
        fused = {TP.fused(a, b) for a, b in HP.joined_pairs(s)}
        assert {tuple(sorted(TP.sides(v))) for v in fused} == {side_pair}
        assert {TP.ticks(v) for v in fused} == {tick_pair}
        assert {math.prod(TP.side_shares(v)) for v in fused} == {K.phase(s)}
        assert {math.prod(TP.tick_shares(v)) for v in fused} != {K.phase(s)}
    assert K.phase("leptons") == Fraction(2, 9)
    for a, b in HP.joined_pairs("leptons"):
        (Ea, Qa), (Eb, Qb) = TP.ticks(a), TP.ticks(b)
        products = {math.prod(TP.tick_shares(a)), math.prod(TP.tick_shares(b)),
                    Fraction((Ea + Eb) * (Qa + Qb), (Ea + Eb + Qa + Qb) ** 2)}
        assert products == {Fraction(1, 4), Fraction(4, 25), Fraction(91, 400)}
        assert Fraction(2, 9) not in products


# ---- P7: which pair each law reads ---------------------------------------------------------------------------------------

def _root_laws() -> list[tuple[str, str, str, object]]:
    """(law, pair, projection field, root -> value): every law that reads a single root through the projection."""
    from physics.observer.sheets import storeys
    from physics.modem.demodulation import root_reading as RR
    from physics.modem.translation import families_from_the_side as FS
    from physics.modem.translation import momentum as M
    from physics.observer.particles import composites as C
    from physics.observer.matter.thermo import temperature as TT
    return [
        ("modem.translation.momentum.seesaw", "sides", "u", lambda a: M.seesaw(a).u),
        ("modem.translation.families_from_the_side.through_the_projection", "sides", "u",
         lambda a: FS.through_the_projection(a).u),
        ("observer.particles.composites.u_of", "sides", "u", lambda a: C.u_of(C.sides(a))),
        ("observer.sheets.storeys.wave_shares", "sides", "u", lambda a: storeys.wave_shares(a)["u"]),
        ("observer.matter.thermo.temperature.seesaw_temp_ratio", "sides", "N", lambda a: TT.seesaw_temp_ratio(a)),
        ("observer.matter.thermo.temperature.tick_count_ratio", "ticks", "N", lambda a: TT.tick_count_ratio(a)),
        ("modem.demodulation.root_reading.read_root", "ticks", "u", lambda a: RR.read_root(a).u),
    ]


def test_each_law_on_a_root_reads_its_pair() -> None:
    """Each law equals the projection of the pair it reads on all 240 roots, and the other pair's on none:
        sides: modem.translation.momentum.seesaw (E, p, m), families_from_the_side.through_the_projection, composites.u_of,
               storeys.wave_shares (u = f s_2/15B), observer.matter.thermo.temperature.seesaw_temp_ratio (N = sigma_o/sigma_e);
        ticks: modem.demodulation.root_reading.read_root (u = (Q - E)/30), observer.matter.thermo.temperature.tick_count_ratio (N = E/Q)."""
    for law, pair, field, fn in _root_laws():
        for a in ROOTS:
            got = fn(a)
            assert got == getattr(TP.reading(a, pair), field), (law, a)
            assert got != getattr(TP.reading(a, TP.OTHER[pair]), field), (law, a)


def test_the_quark_angle_kinds_read_the_sides() -> None:
    """observer.particles.quark_angle.u_by_kind (the |u| of each kind, feeding Koide's delta in quark_angle, hand_pairing,
    mass_law_guesses) reads the sides: L at 1/5, X at 1/3, Q at 1/19, every singlet at 0."""
    from physics.observer.particles import quark_angle as QA
    k = QA.u_by_kind()
    assert k["L"] == {Fraction(1, 5)} and k["X"] == {Fraction(1, 3)} and k["Q"] == {Fraction(1, 19)}
    assert k["e"] == k["u"] == k["d"] == {0}
    for a in ROOTS:
        assert abs(TP.side_u(a)) in k[dictionary.name(P.particle(a))]


def test_the_composite_views_read_the_summed_sides() -> None:
    """observer.atoms.element_views, observer.nuclei.nucleon_views read from_counts(E_o, E_e) of the parts' summed sides:
    H (1, 0), He (2, 2), and C (6, 6) read the u_s of their protons', electrons', and neutrons' sides added; every
    proton and neutron slot's u is its root's u_s."""
    from physics.observer.atoms import element_views as EV
    from physics.observer.nuclei import nucleon_views as NV
    from physics.observer.nuclei import seesaws as S
    k0 = S.all_slots()[0]
    (pe, po), (ee, eo), (ne, no) = TP.sides(S.proton(k0)), TP.sides(S.electron(k0)), TP.sides(S.neutron(k0))
    for Z, N in ((1, 0), (2, 2), (6, 6)):
        ev = Z * (pe + ee) + N * ne
        od = Z * (po + eo) + N * no
        assert EV.element_waves_and_projection(Z, N)["u"] == Fraction(ev - od, ev + od)
    np_proj = NV.nucleon_projection()
    assert np_proj["proton"]["u"] == {TP.side_u(S.proton(k)) for k in S.all_slots()}
    assert np_proj["neutron"]["u"] == {TP.side_u(S.neutron(k)) for k in S.all_slots()}


def test_the_paper_and_the_number_tests_name_their_pair() -> None:
    """The tests behind the papers' sentences: test_paper's share product 2/9 on six roots reads the ticks
    (readout.counts); test_first_numbers' u = 1/3 at eta = (ln 2)/2 and test_series_overview's holon fractions read the
    sides (reflect.sides). Both sets of u hold the 1/3, on different roots (test above)."""
    import inspect
    from physics.tests import test_paper
    from physics.tests.modem import test_first_numbers_modem as test_first_numbers
    from physics.tests.modem import test_series_overview_modem as test_series_overview
    assert "readout.counts" in inspect.getsource(test_paper.test_share_product_two_ninths_iff_u_is_one_third_CRY_1288_1508)
    assert "reflect.sides" in inspect.getsource(test_first_numbers.test_the_transcendentals_enter_at_the_projection)
    assert "reflect.sides" in inspect.getsource(test_series_overview.test_the_holon_counts_whole_numbers_and_fractions)
    assert sum(1 for a in ROOTS if math.prod(TP.tick_shares(a)) == Fraction(2, 9)) == 6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
