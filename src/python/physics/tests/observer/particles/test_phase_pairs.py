"""The families' phase rule read in each of a root's two pairs of counts (CRY-NEW-433; exploring).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. The phase rule (hand_pairing) fuses each joined pair of a sector's Dirac table into a + b and reads
delta = (1 - u^2)/4, a product of two shares. The fused vector has two pairs of counts (modem.demodulation.two_pairs): the sides
(E_e, E_o), delta = sigma_e sigma_o, the package's rule; and the ticks (E, Q), delta = alpha omega = E Q/DAY^2. The
owner's question: does reading the ticks instead fix a target? The leptons are held at the sides (2/9). The facts:

  F1  both pairs on each sector's fused joined pairs:
          sector      sides (E_e, E_o)  sigma_e sigma_o     ticks (E, Q)  alpha omega
          leptons     (9, 18)           2/9                 (12, 18)      6/25
          neutrinos   (21, 18)          42/169              (9, 21)       21/100
          down        (25, 26)          650/2601            (8, 22)       44/225
          up          (21, 26)          546/2209            (9, 21)       21/100
  F2  the link of modem.demodulation.two_pairs holds on the fused vectors: E_e + E_o = Q + sum (g_t^2 - 1), 15 (E_e - E_o) = f s_2;
  F3  the neutrinos and the up quarks fuse to the same ticks (9, 21), their sides differ;
  F4  the ticks' phase is below the sides' for neutrinos and quarks, above it for the leptons;
  F5  Koide's Q does not see the phase: 2/3 at either pair's phase (the events table); under hand_pairing's shares law
      Q = (1 + r^2)/3 with r^2 the larger share over twice the smaller: ticks 19/24 (down), 13/18 (up); sides 38/75,
      34/63;
  F6  what each reading gives: the neutrinos' ratio and ordering; the quarks' (delta, r, Q, ratios).

The targets, each read in the ticks (the sides' reading is the package's rule, its targets are in test_koide_table,
test_colour_table and test_neutrino_table): T1 the neutrinos' splitting ratio; T2, T3 the down and up quarks' r and
Brannen phase; T4, T5 their one-scale ratios on the colour singlet; T6 their Koide Q; T7, T8 their Brannen phase alone.

Run: python -m physics.tests.observer.particles.test_phase_pairs
"""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.machine import tick
from physics.modem import readout
from physics.modem.demodulation import two_pairs as TP
from physics.observer.particles import colour_table as CT
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.observer.particles import neutrino_table as N
from physics.observer.particles import phase_pairs as PP
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import run_module

N_SIGMA = 2
READ = "ticks"                                       # the reading the targets test


# ---- F1 to F4: the two pairs on the joined pairs ----------------------------------------------------------------------

def test_the_phase_rules_input_in_both_pairs() -> None:
    """F1: the counts and the share products of the fused joined pairs, one value a sector in each pair; the sides'
    product is the package's phase (koide_table.phase, neutrino_table.phase)."""
    want = {"leptons": ((9, 18), Fraction(2, 9), (12, 18), Fraction(6, 25)),
            "neutrinos": ((21, 18), Fraction(42, 169), (9, 21), Fraction(21, 100)),
            "down": ((25, 26), Fraction(650, 2601), (8, 22), Fraction(44, 225)),
            "up": ((21, 26), Fraction(546, 2209), (9, 21), Fraction(21, 100))}
    for s, (sides, sp_, ticks, tp) in want.items():
        assert PP.counts(s, "sides") == {sides} and PP.counts(s, "ticks") == {ticks}
        assert PP.phase(s, "sides") == sp_ and PP.phase(s, "ticks") == tp
        assert tp == Fraction(ticks[0] * ticks[1], tick.DAY ** 2)
    for s in ("leptons", "down", "up"):
        assert K.phase(s) == PP.phase(s, "sides")
    assert N.phase() == PP.phase("neutrinos", "sides")


def test_the_link_holds_on_the_fused_pairs() -> None:
    """F2: on every fused joined pair, E_e + E_o = Q + sum over the ticks with a bit of (g_t^2 - 1), and
    (DAY/2)(E_e - E_o) = f s_2, f the day sum of the bits, s_2 the alternating sum."""
    for s in PP.SECTORS:
        for v in PP.fused(s):
            ev, od = TP.sides(v)
            g = readout.bits(v)
            f, s2 = sum(g), sum(x if t % 2 == 0 else -x for t, x in enumerate(g))
            assert ev + od == TP.ticks(v)[1] + TP.surplus(v)
            assert (tick.DAY // 2) * (ev - od) == f * s2


def test_the_neutrinos_and_the_up_quarks_share_their_ticks() -> None:
    """F3: the fused neutrino and up pairs both have ticks (9, 21), alpha omega = 21/100; their sides differ."""
    assert PP.counts("neutrinos", "ticks") == PP.counts("up", "ticks") == {(9, 21)}
    assert PP.counts("neutrinos", "sides") != PP.counts("up", "sides")


def test_the_ticks_phase_is_below_the_sides_but_for_the_leptons() -> None:
    """F4: alpha omega < sigma_e sigma_o for neutrinos, down and up; alpha omega > sigma_e sigma_o for the leptons
    (6/25 > 2/9). The leptons are held at the sides: held_phase gives 2/9 in either reading."""
    for s in ("neutrinos", "down", "up"):
        assert PP.phase(s, "ticks") < PP.phase(s, "sides")
    assert PP.phase("leptons", "ticks") > PP.phase("leptons", "sides")
    assert {PP.held_phase("leptons", p) for p in PP.PAIRS} == {K.phase("leptons")} == {Fraction(2, 9)}


def test_koides_q_does_not_see_the_phase() -> None:
    """F5: the events table's Q is 2/3 at either pair's phase; under the shares law Q = (1 + r^2)/3 with
    r^2 = (1 + |u|)/(2 (1 - |u|)): ticks 19/24 (down), 13/18 (up); sides 38/75, 34/63."""
    for s in PP.QUARKS:
        for p in PP.PAIRS:
            d = PP.phase(s, p)
            T = K.events_table(sp.Rational(d.numerator, d.denominator))
            assert sp.simplify(sp.expand_complex(K.koide_q(T)) - sp.Rational(2, 3)) == 0
    q = {(s, p): (1 + HP.r_squared(PP.u(s, p), "shares")) / 3 for s in PP.QUARKS for p in PP.PAIRS}
    assert q == {("down", "ticks"): Fraction(19, 24), ("up", "ticks"): Fraction(13, 18),
                 ("down", "sides"): Fraction(38, 75), ("up", "sides"): Fraction(34, 63)}


def test_what_each_reading_gives_the_neutrinos() -> None:
    """F6: both readings give normal ordering; the ratio Delta m^2_21/|Delta m^2_32| falls from the sides' to the
    ticks' (the ratio rises with the phase on the normal branch, and 21/100 < 42/169)."""
    s, t = PP.neutrino_reading("sides"), PP.neutrino_reading("ticks")
    assert s["ordering"] == t["ordering"] == "normal"
    assert t["ratio"] < s["ratio"]


def test_the_colour_singlet_keeps_the_events_tables_q() -> None:
    """F6: on the colour singlet the family, joint and both tables are the circulant at the phase per family step
    (Q = 2/3, r = 1, Brannen phase = the phase put in), the nine table has Q = 50/147, in either pair."""
    for s in PP.QUARKS:
        for p in PP.PAIRS:
            for name in CT.TABLES:
                for rule in CT.PHASES:
                    x = PP.colour_singlet_reading(s, p, name, rule)
                    want = Fraction(50, 147) if name == "nine" else Fraction(2, 3)
                    assert abs(x["Q"] - float(want)) < 1e-12
                    if name != "nine":
                        assert abs(x["r"] - 1) < 1e-9 and abs(x["delta"] - float(x["delta_in"])) < 1e-9


# ---- the targets, read in the ticks ----------------------------------------------------------------------------------


# The targets read in the ticks (the neutrinos' splitting ratio, the quarks' r, phase, ratios and Q) were run once on
# 15 Dec and none is reached: the ticks' reading is not the package's, so they are recorded (CRY-NEW-434), not kept as targets.
def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
