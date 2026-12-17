"""Why the families' phase reads the sides and the observer's angle the ticks; whether the 2/9 at the thirds is one fact.

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter (CRY-NEW-433's open lead). A vector v of the lattice has its day of bits g_t = <w^t v, theta>; the tick w
splits the eight directions into the modem's carriers d = 1 (steady), 2, 3, 5 (modem.modulation), so the day is a sum
of waves, g_t = sum_d <w^t P_d v, theta>. Two pairs of counts read it (modem.demodulation.two_pairs): the ticks (E, Q), how many
ticks carry a bit, and the sides (E_e, E_o), the squared bits on even and odd ticks. The facts tested here, one block
per candidate mechanism; no published target enters (the leptons' 2/9 and what it reaches are in test_koide_table):

  M1  the clock of two.  The steady carrier's amplitude c_1 = <P_1 v, theta> and the carrier of two's c_2 =
      <P_2 v, theta> are the day sum and the alternating sum over the day: f = DAY c_1, s_2 = DAY c_2. The side split
      is their BEAT, E_e - E_o = 2 DAY c_1 c_2: not the carrier of two alone nor its square; no other two carriers
      beat at the period of two. The side sum is the day's power, B = DAY sum_d b_d(v) b_d(theta)/rank_d
      (b_d the brightness, modulation.brightness_of). So u_s = 2 c_1 c_2 / (B/DAY): the steady-two beat over the mean
      power a tick.
  M2  the charges.  c_1 = -Y/5, c_2 = T3 (the steady carrier is hypercharge, the carrier of two weak isospin), so the
      beat is -12 Y T3: M1 and M2 are one mechanism. The sum B is not a charge: equal (Y, T3) with different B. On the
      leptons' fused Yukawa pair (L + e: Y = -3/2, T3 = -1/2) the split is -9, the power 27, u_s = -1/3; the meeting's
      interference writes two thirds of the split (-6 of -9) and 6 of the 27.
  M3  the same 2/9.  The gluons light the carrier of three only (period 3): one tick in three empty, alpha omega = 2/9.
      The roots whose two half days (the even and the odd ticks) each have a third or two thirds of their ticks with a
      bit, product 2/9 on each half, are exactly the gluons and the X roots, exactly the roots that light the carrier
      of three and not of five: on the gluons the halves agree (the day's alpha omega), on the X roots they differ and
      B = Q = DAY/2 (the sides' sigma_e sigma_o). No Weyl element carries the gluons into the X roots (the gluons hold a
      root sum, the X roots none), and the tick keeps each set. The leptons' fused pair lights no carrier of three
      (period 10), its half days give 6/25: its 2/9 is a second fact.
  M4  the modem's two readings.  The carriers' brightness fixes the sides (B, |E_e - E_o|) on every sum of two roots,
      the ticks not (8 brightness classes carry two tick pairs or more): the sides are the modulation's reading
      (quadratic in the carriers), the ticks a count of where the bits are. The projection's u of the sides is the beat
      over the mean power.

Run: python -m physics.tests.modem.modulation.test_why_sides
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from physics.math import kind as P
from physics.math.e8 import ROOTS, Root
from physics.machine import tick
from physics.modem import readout
from physics.modem import modulation as M
from physics.modem.demodulation import two_pairs as TP
from physics.modem.modulation import why_sides as WS
from physics.observer.particles import hand_pairing as HP
from physics.tests.targets import run_module
from physics.observer import dictionary

ROOTS = [Root(r) for r in ROOTS]
TWO_NINTHS = Fraction(2, 9)


@lru_cache(maxsize=None)
def _sums() -> tuple[tuple[int, ...], ...]:
    """Every non-zero sum a + b of two different roots (9120 vectors)."""
    out = {TP.fused(a, b) for i, a in enumerate(ROOTS) for b in ROOTS[i + 1:]}
    return tuple(sorted(v for v in out if any(v)))


def _vectors() -> list:
    return list(ROOTS) + list(_sums())


def _lepton_pair():
    return sorted(HP.joined_pairs("leptons"))[0]


# ---- M1: the clock of two ---------------------------------------------------------------------------------------------

def test_the_day_sum_is_the_steady_carrier_and_the_alternating_sum_the_carrier_of_two() -> None:
    """f = sum_t g_t = DAY c_1 and s_2 = sum_t (-1)^t g_t = DAY c_2, c_d = <P_d v, theta>, on every root and every sum
    of two roots: the carriers of three and five add nothing to either sum over a day."""
    for v in _vectors():
        g = readout.bits(v)
        f, s2 = sum(g), sum(x if t % 2 == 0 else -x for t, x in enumerate(g))
        assert f == tick.DAY * WS.amplitude(v, WS.STEADY)
        assert s2 == tick.DAY * WS.amplitude(v, WS.TWO)


def test_the_side_split_is_the_beat_of_the_steady_carrier_and_the_carrier_of_two() -> None:
    """E_e - E_o = 2 DAY c_1 c_2 on every root and sum of two roots; squared, (2 DAY)^2 b_1(v) b_1(theta) b_2(v)
    b_2(theta). It is not the carrier of two alone: the W roots light the carrier of two fully (b_2 = 2) and have
    E_e = E_o; nor its square."""
    for v in _vectors():
        ev, od = TP.sides(v)
        assert ev - od == WS.beat(v)
        assert (ev - od) ** 2 == (2 * tick.DAY) ** 2 * math.prod(WS.brightness(v, d) * WS.brightness(WS.THETA, d)
                                                                 for d in (WS.STEADY, WS.TWO))
    w = [a for a in ROOTS if dictionary.name(P.particle(a)) == "W"]
    assert w and all(WS.brightness(a, WS.TWO) == 2 and TP.sides(a)[0] == TP.sides(a)[1] for a in w)


def test_no_other_two_carriers_beat_at_the_period_of_two() -> None:
    """A squared bit's wave at frequency 1/2 turn comes from two frequencies k/d + k'/d' = 1/2 (mod 1), k and k' prime
    to d and d': among the carriers 1, 2, 3, 5 only the steady and the two do it (and two with two gives 0 or 1)."""
    assert WS.carriers_beating_at_two() == {(WS.STEADY, WS.TWO)}


def test_the_side_sum_is_the_mean_power_of_the_carriers() -> None:
    """B = E_e + E_o = DAY sum_d b_d(v) b_d(theta)/rank_d on every root and sum of two roots (Parseval on the day,
    theta's part of five shared evenly by its two planes)."""
    for v in _vectors():
        assert sum(TP.sides(v)) == tick.DAY * WS.mean_power(v)


# ---- M2: the charges --------------------------------------------------------------------------------------------------

def test_the_steady_carrier_is_hypercharge_and_the_carrier_of_two_weak_isospin() -> None:
    """c_1 = -Y/5 and c_2 = T3 on all 240 roots (and so on every sum: both sides linear), so the beat is
    2 DAY (-Y/5) T3 = -12 Y T3: the charge mechanism and the clock of two are one."""
    for a in ROOTS:
        p = P.particle(a)
        assert WS.amplitude(a, WS.STEADY) == -p.Y / 5 and WS.amplitude(a, WS.TWO) == p.T3
        assert WS.beat(a) == -12 * p.Y * p.T3
    for a, b in HP.joined_pairs("leptons"):
        pa, pb = P.particle(a), P.particle(b)
        v = TP.fused(a, b)
        assert WS.beat(v) == -12 * (pa.Y + pb.Y) * (pa.T3 + pb.T3)


def test_the_side_sum_is_not_a_charge() -> None:
    """Sums of two roots with the same (Y, T3) have different B: u_s = -12 Y T3 / B is a charge over a power, and the
    power reads the colour and the ring (the carriers of three and five) too."""
    by: dict = {}
    for v in _sums():
        by.setdefault(WS.charges(v), set()).add(sum(TP.sides(v)))
    assert any(len(s) > 1 for s in by.values())


def test_the_leptons_split_and_power() -> None:
    """The leptons' fused Yukawa pair (L + e): Y = -3/2, T3 = -1/2; c_1 = 3/10, c_2 = -1/2; split -9, power 27 =
    DAY (b_1/30 + b_2/2 + b_5/5) with b = (27/10, 1/2, 0, 14/5); u_s = -1/3, sigma_e sigma_o = 2/9."""
    for a, b in HP.joined_pairs("leptons"):
        v = TP.fused(a, b)
        assert WS.charges(v) == (Fraction(-3, 2), Fraction(-1, 2))
        assert (WS.amplitude(v, WS.STEADY), WS.amplitude(v, WS.TWO)) == (Fraction(3, 10), Fraction(-1, 2))
        assert WS.beat(v) == -9 and sum(TP.sides(v)) == 27
        assert {d: WS.brightness(v, d) for d in M.CARRIERS} == {1: Fraction(27, 10), 2: Fraction(1, 2), 3: 0,
                                                              5: Fraction(14, 5)}
        assert WS.side_u_from_the_carriers(v) == TP.side_u(v) == Fraction(-1, 3)
        assert math.prod(TP.side_shares(v)) == TWO_NINTHS


def test_the_meeting_writes_two_thirds_of_the_leptons_split() -> None:
    """Sides of a sum: (E_e, E_o)(a + b) = sides(a) + sides(b) + 2 (<g_a, g_b>_even, <g_a, g_b>_odd), and the split's
    cross term is -12 (Y_a T3_b + Y_b T3_a). On the leptons' pair: split -3 (L) + 0 (e) + -6 (the meeting) = -9;
    power 15 + 6 + 6 = 27."""
    for a, b in HP.joined_pairs("leptons"):
        pa, pb = P.particle(a), P.particle(b)
        ie, io = WS.interference(a, b)
        sa, sb, sv = TP.sides(a), TP.sides(b), TP.sides(TP.fused(a, b))
        assert sv == (sa[0] + sb[0] + ie, sa[1] + sb[1] + io)
        assert ie - io == -12 * (pa.Y * pb.T3 + pb.Y * pa.T3) == -6
        assert (sa[0] - sa[1], sb[0] - sb[1]) == (-3, 0) and (sum(sa), sum(sb), ie + io) == (15, 6, 6)


# ---- M3: the same 2/9 -------------------------------------------------------------------------------------------------

def test_the_gluons_tick_two_ninths_is_the_clock_of_three() -> None:
    """The six gluons light the carrier of three only (b_3 = 2 = |a|^2, period 3); their day is a permutation of
    (1, -1, 0) repeated: one tick in three empty, alpha = 1/3, omega = 2/3, alpha omega = 2/9."""
    gl = [a for a in ROOTS if dictionary.name(P.particle(a)) == "gluon"]
    assert len(gl) == 6
    for a in gl:
        assert WS.lit(a) == {WS.THREE} and M.period(a) == WS.THREE
        g = readout.bits(a)
        assert sorted(g[:WS.THREE]) == [-1, 0, 1] and all(g[t] == g[t % WS.THREE] for t in range(tick.DAY))
        assert math.prod(TP.tick_shares(a)) == TWO_NINTHS


def test_the_two_root_two_ninths_are_one_fact_on_each_half_day() -> None:
    """Half days: Q_e, Q_o the ticks with a bit among the even and among the odd ticks (DAY/2 each). The product
    (Q_h/(DAY/2))(1 - Q_h/(DAY/2)) is 2/9 on both halves exactly on the 6 gluons and the 12 X roots, which are exactly
    the roots lighting the carrier of three and not of five. Gluons: halves (10, 10), the day's alpha omega = 2/9,
    sides equal. X: halves (5, 10) or (10, 5), every bit +-1 and Q = DAY/2, so sigma_e, sigma_o ARE the half-day
    shares: sigma_e sigma_o = 2/9, ticks (15, 15)."""
    both = {a for a in ROOTS if WS.half_day_products(a) == (TWO_NINTHS, TWO_NINTHS)}
    assert Counter(dictionary.name(P.particle(a)) for a in both) == {"gluon": 6, "X": 12}
    assert both == {a for a in ROOTS if WS.THREE in WS.lit(a) and WS.FIVE not in WS.lit(a)}
    for a in both:
        if dictionary.name(P.particle(a)) == "gluon":
            assert WS.half_day_ticks(a) == (10, 10) and math.prod(TP.tick_shares(a)) == TWO_NINTHS
        else:
            assert set(WS.half_day_ticks(a)) == {5, 10} and TP.ticks(a)[1] == tick.DAY // 2 == sum(TP.sides(a))
            assert tuple(Fraction(x, tick.DAY // 2) for x in WS.half_day_ticks(a)) == TP.side_shares(a)
            assert math.prod(TP.side_shares(a)) == TWO_NINTHS


def test_no_weyl_element_carries_the_gluons_into_the_x_roots() -> None:
    """The gluons hold a root sum (a, b, a + b all gluons: an A2); no two X roots sum to an X root. A Weyl element is
    linear and keeps the roots, so none carries the gluons into the X roots (and every automorphism of E8's roots is a
    Weyl element). The tick keeps both sets: the gluons go to gluons, the X roots to X roots with their sides swapped."""
    gl = {a for a in ROOTS if dictionary.name(P.particle(a)) == "gluon"}
    xs = {a for a in ROOTS if dictionary.name(P.particle(a)) == "X"}
    assert WS.holds_a_root_sum(gl) and not WS.holds_a_root_sum(xs)
    for a in gl | xs:
        b = WS.ticked(a)
        assert dictionary.name(P.particle(b)) == dictionary.name(P.particle(a))
        if a in xs:
            assert TP.sides(b) == TP.sides(a)[::-1]


def test_the_leptons_two_ninths_is_not_the_clock_of_three() -> None:
    """The leptons' fused pair lights the carriers 1, 2, 5 and not three (period 10); its half days have 9 and 9 ticks
    with a bit (product 6/25 on each), its ticks 6/25: its 2/9 is the steady-two beat at a third of the mean power, a
    second fact beside the clock of three's."""
    for a, b in HP.joined_pairs("leptons"):
        v = TP.fused(a, b)
        assert WS.lit(v) == {WS.STEADY, WS.TWO, WS.FIVE}
        assert all(readout.bits(v)[t] == readout.bits(v)[t % (WS.TWO * WS.FIVE)] for t in range(tick.DAY))
        assert WS.half_day_ticks(v) == (9, 9) and WS.half_day_products(v) == (Fraction(6, 25), Fraction(6, 25))


# ---- M4: the modem's two readings -------------------------------------------------------------------------------------

def test_the_carriers_fix_the_sides_but_not_the_ticks() -> None:
    """On the 240 roots the brightness (b_1, b_2, b_3, b_5) fixes both pairs. On the 9120 sums of two roots it fixes
    the sides' (B, |E_e - E_o|) always and the ticks not: 8 brightness classes carry two tick pairs or more."""
    assert WS.fixed_by_the_carriers(ROOTS, WS.side_reading) and WS.fixed_by_the_carriers(ROOTS, TP.ticks)
    assert WS.fixed_by_the_carriers(_sums(), WS.side_reading)
    assert WS.classes_not_fixed(_sums(), TP.ticks) == 8


def test_the_projection_reads_the_beat_over_the_mean_power() -> None:
    """The projection of the sides (from_counts(E_o, E_e), two_pairs.reading) has u = u_s = 2 c_1 c_2/(B/DAY) on every
    root and sum of two roots: the projection's u of the sides is the modulation's beat over its mean power."""
    for v in _vectors():
        if any(TP.sides(v)):
            assert TP.reading(v, "sides").u == WS.side_u_from_the_carriers(v)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
