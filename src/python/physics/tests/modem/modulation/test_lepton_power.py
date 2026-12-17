"""Why the leptons' power is three times their split: the side sum B as charges plus the norm (CRY-NEW-433/434/436's lead).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. A fused Yukawa pair v = a + b has the sides (E_e, E_o) (modem.demodulation.two_pairs); its split is the steady-two beat
E_e - E_o = -12 Y T3 and its power B = E_e + E_o = DAY sum_d w_d b_d(v), with b_d(v) = |P_d v|^2 the carriers'
brightness and w_d = b_d(theta)/rank_d theta's weight (modem.modulation.why_sides). The leptons' pair has u_s = -9/27 = -1/3, and
B reads the carrier of five, the ring, which is not a charge. The facts tested here, all about the package's own
numbers (the published target this feeds, the lepton mass ratios from the phase 2/9, is in test_koide_table):

  L1  the carriers are the labels.  b_1 = DAY c_1^2 and b_2 = c_2^2/b_2(theta) with c_1 = -Y/5, c_2 = T3 (so
      b_1 = 6Y^2/5, b_2 = 2 T3^2); b_3 is the traceless norm of the colour slots of the force weight (Particle.colour),
      b_5 the traceless norm of the ring weight (Particle.ring): the tick's carriers 1, 2, 3 are the force SU(5)'s
      Cartan (hypercharge, isospin, colour), the carrier of five the ring SU(5)'s. They are complete: sum_d b_d = |v|^2.
  L2  theta's weights.  w = (1/DAY, 1/2, 1/3, 1/5): B = b_1 + 15 b_2 + 10 b_3 + 6 b_5.
  L3  the five is the norm's remainder.  With b_5 = |v|^2 - b_1 - b_2 - b_3,
          B = DAY [w_5 |v|^2 + (w_1 - w_5) b_1 + (w_2 - w_5) b_2 + (w_3 - w_5) b_3] = 6|v|^2 - 6Y^2 + 18 T3^2 + 4 b_3
      on every root and sum of two roots: B is fixed by the charges, the colour and the norm, the ring adds nothing.
  L4  the joined pairs are Yukawa vertices.  In the four sectors (charged leptons, neutrinos, down, up) every joined
      pair has b - a a root (the standing Higgs, L or Lbar), so <a, b> = 1 and |a + b|^2 = 2|a|^2 + 2|b|^2 - |h|^2 = 6;
      a and b carry one electric charge q.
  L5  the table.  (split, B, u_s; DAY w_d b_d):
          leptons    L + e     -9  27  -1/3     (27/10, 15/2,  0,    84/5)
          neutrinos  L + ring   3  39   1/13    ( 3/10, 15/2,  0,   156/5)
          down       Q + d     -1  51  -1/51    ( 1/30, 15/2, 80/3,  84/5)
          up         Q + u     -5  47  -5/47    (  5/6, 15/2, 80/3,  12  )
  L6  the charge law.  On every joined pair u_s = -12 Y T3 / (36 - 6Y^2 + 18 T3^2 + 4 b_3); with Y = 2q - T3 and
      s = 2 T3: split = 3 - 12 s q, B = 39 - 24 q^2 + 12 s q + 4 b_3, and the even side E_e = 21 - 12 q^2 + 2 b_3 is
      blind to the sign of T3.
  L7  the third.  On a colourless vertex pair with T3 = +-1/2, Y = 3 T3 gives split -36 T3^2 and B = 36(1 - T3^2):
      u_s = -T3^2/(1 - T3^2) = -(1/4)/(3/4) = -1/3. The leptons' pair is that case (Y_L = T3 for the doublet's lower
      root and Y_e = 2 Y_L); the neutrinos' has Y = -T3 and u_s = +1/13. Among colourless pairs with T3 = +-1/2 and a
      charge q in thirds, |u_s| = 1/3 needs s q = 1 (or -2, no fermion): the charged lepton. The leptons' ring
      brightness 14/5 is 6 - 6Y^2/5 - 2 T3^2, the ring weight's own count 3 - 1/5.

Run: python -m physics.tests.modem.modulation.test_lepton_power
"""
from __future__ import annotations

import sys
from fractions import Fraction
from functools import lru_cache

from physics.math import kind as P
from physics.math.e8 import ROOTS, Root, inner
from physics.machine import tick
from physics.modem.modulation import lepton_power as LP
from physics.modem import modulation as M
from physics.modem.demodulation import two_pairs as TP
from physics.modem.modulation import why_sides as WS
from physics.observer.particles import phase_pairs as PP
from physics.tests.targets import run_module
from physics.observer import dictionary

ROOTS = [Root(r) for r in ROOTS]
SECTORS = PP.SECTORS                                  # leptons, neutrinos, down, up


@lru_cache(maxsize=None)
def _sums() -> tuple[tuple[int, ...], ...]:
    out = {TP.fused(a, b) for i, a in enumerate(ROOTS) for b in ROOTS[i + 1:]}
    return tuple(sorted(v for v in out if any(v)))


def _vectors() -> list:
    return list(ROOTS) + list(_sums())


# ---- L1: the carriers are the labels ----------------------------------------------------------------------------------

def test_the_carriers_are_hypercharge_isospin_colour_and_the_ring() -> None:
    """b_1 = 6Y^2/5, b_2 = 2 T3^2, b_3 = the colour weight's traceless norm, b_5 = the ring weight's traceless norm, on
    every root and every sum of two roots; on a root they are read from the particle's own labels."""
    for v in _vectors():
        Y, T3 = WS.charges(v)
        assert WS.brightness(v, WS.STEADY) == LP.steady_brightness(Y) == Fraction(6, 5) * Y ** 2
        assert WS.brightness(v, WS.TWO) == LP.two_brightness(T3) == 2 * T3 ** 2
        assert WS.brightness(v, WS.THREE) == LP.colour_brightness(v)
        assert WS.brightness(v, WS.FIVE) == LP.ring_brightness(v)
    for a in ROOTS:
        p = P.particle(a)
        c, r = p.colour, p.ring
        assert LP.colour_brightness(a) == sum(x * x for x in c) - Fraction(sum(c) ** 2, len(c))
        assert LP.ring_brightness(a) == sum(x * x for x in r) - Fraction(sum(r) ** 2, len(r))


def test_the_carriers_are_complete() -> None:
    """sum_d b_d(v) = |v|^2: the ranks 1 + 1 + 2 + 4 fill the eight directions."""
    assert sum(M.rank(d) for d in M.CARRIERS) == len(ROOTS[0])
    for v in _vectors():
        assert sum(WS.brightnesses(v)) == inner(v, v)


# ---- L2, L3: the power without the five -------------------------------------------------------------------------------

def test_thetas_weights() -> None:
    """w_d = b_d(theta)/rank_d = (1/DAY, 1/2, 1/3, 1/5): B = b_1 + 15 b_2 + 10 b_3 + 6 b_5."""
    assert tuple(LP.weight(d) for d in M.CARRIERS) == (Fraction(1, tick.DAY), Fraction(1, 2), Fraction(1, 3),
                                                       Fraction(1, 5))
    for v in _vectors():
        b1, b2, b3, b5 = WS.brightnesses(v)
        assert sum(LP.power_terms(v)) == sum(TP.sides(v)) == b1 + 15 * b2 + 10 * b3 + 6 * b5


def test_the_power_is_charges_colour_and_norm() -> None:
    """B = 6|v|^2 - 6Y^2 + 18 T3^2 + 4 b_3 on every root and sum of two roots: the ring's brightness is the norm's
    remainder, so B is fixed by (Y, T3, colour, |v|^2)."""
    for v in _vectors():
        Y, T3 = WS.charges(v)
        b3, n = LP.colour_brightness(v), inner(v, v)
        assert sum(TP.sides(v)) == LP.power_from_charges(Y, T3, b3, n) == 6 * n - 6 * Y ** 2 + 18 * T3 ** 2 + 4 * b3


# ---- L4: the joined pairs are Yukawa vertices -------------------------------------------------------------------------

def test_the_joined_pairs_are_yukawa_vertices() -> None:
    """In every sector each joined pair (a, b) has h = b - a a root, an L or Lbar with no charge (the standing Higgs),
    so <a, b> = 1 and |a + b|^2 = 6; a and b carry the same electric charge."""
    assert LP.vertex_meeting() == 1 and LP.vertex_norm() == 6
    for s in SECTORS:
        for a, b in PP.joined_pairs(s):
            h = Root(tuple(y - x for x, y in zip(a, b)))
            assert dictionary.name(P.particle(h)) in ("L", "Lbar") and P.particle(h).charge == 0
            assert inner(a, b) == LP.vertex_meeting() and inner(TP.fused(a, b), TP.fused(a, b)) == LP.vertex_norm()
            assert P.particle(a).charge == P.particle(b).charge


# ---- L5: the table ----------------------------------------------------------------------------------------------------

TABLE = {
    "leptons":   ("L", "e", -9, 27, Fraction(-1, 3), (Fraction(27, 10), Fraction(15, 2), 0, Fraction(84, 5))),
    "neutrinos": ("L", "ring", 3, 39, Fraction(1, 13), (Fraction(3, 10), Fraction(15, 2), 0, Fraction(156, 5))),
    "down":      ("Q", "d", -1, 51, Fraction(-1, 51), (Fraction(1, 30), Fraction(15, 2), Fraction(80, 3),
                                                       Fraction(84, 5))),
    "up":        ("Q", "u", -5, 47, Fraction(-5, 47), (Fraction(5, 6), Fraction(15, 2), Fraction(80, 3), 12)),
}


def test_the_table_of_the_four_sectors() -> None:
    """Each sector's joined pairs have one (split, B, u_s) and one set of power terms DAY w_d b_d."""
    for s in SECTORS:
        rows = LP.table(PP.joined_pairs(s))
        assert len(rows) == 1
        r = next(iter(rows))
        assert (r.doublet, r.singlet, r.split, r.power, r.u, r.terms) == TABLE[s]


def test_the_leptons_brightness_and_ring() -> None:
    """L + e: b = (27/10, 1/2, 0, 14/5); the ring's 14/5 = 6 - 6Y^2/5 - 2 T3^2 = the ring weight's count 3 - 1/5."""
    for a, b in PP.joined_pairs("leptons"):
        v = TP.fused(a, b)
        Y, T3 = WS.charges(v)
        assert WS.brightnesses(v) == (Fraction(27, 10), Fraction(1, 2), 0, Fraction(14, 5))
        assert WS.brightness(v, WS.FIVE) == LP.vertex_norm() - Fraction(6, 5) * Y ** 2 - 2 * T3 ** 2
        r = tuple(x + y for x, y in zip(P.particle(a).ring, P.particle(b).ring))
        assert sum(x * x for x in r) == 3 and abs(sum(r)) == 1


# ---- L6: the charge law -----------------------------------------------------------------------------------------------

def test_the_families_phase_is_a_charge_reading_on_every_joined_pair() -> None:
    """u_s = -12 Y T3/(36 - 6Y^2 + 18 T3^2 + 4 b_3) on every joined pair of the four sectors; in the pair's electric
    charge q and s = 2 T3: split = 3 - 12 s q, B = 39 - 24 q^2 + 12 s q + 4 b_3, E_e = 21 - 12 q^2 + 2 b_3."""
    for s_ in SECTORS:
        for a, b in PP.joined_pairs(s_):
            v = TP.fused(a, b)
            Y, T3 = WS.charges(v)
            b3 = LP.colour_brightness(v)
            assert TP.side_u(v) == LP.side_u_from_charges(Y, T3, b3) == Fraction(-12 * Y * T3) / (36 - 6 * Y ** 2
                                                                                                   + 18 * T3 ** 2
                                                                                                   + 4 * b3)
            q, s = P.particle(a).charge, 2 * T3
            assert (Y, T3) == LP.fused_charges(q, T3)
            ev, od = TP.sides(v)
            assert ev - od == 3 - 12 * s * q and ev + od == 39 - 24 * q ** 2 + 12 * s * q + 4 * b3
            assert ev == 21 - 12 * q ** 2 + 2 * b3


# ---- L7: the third ----------------------------------------------------------------------------------------------------

def test_the_third_is_isospin_squared_over_its_complement() -> None:
    """Colourless vertex pair, T3 = +-1/2, Y = 3 T3: split -36 T3^2, B = 36(1 - T3^2), u_s = -T3^2/(1 - T3^2) = -1/3,
    sigma_e sigma_o = 2/9. The leptons' pair is that case; the neutrinos' has Y = -T3."""
    for T3 in (Fraction(-1, 2), Fraction(1, 2)):
        assert LP.side_u_from_charges(3 * T3, T3, 0) == -T3 ** 2 / (1 - T3 ** 2) == Fraction(-1, 3)
    for a, b in PP.joined_pairs("leptons"):
        Y, T3 = WS.charges(TP.fused(a, b))
        assert Y == 3 * T3 and P.particle(a).Y == T3 and P.particle(b).Y == 2 * P.particle(a).Y
        assert LP.colour_brightness(TP.fused(a, b)) == 0
    for a, b in PP.joined_pairs("neutrinos"):
        Y, T3 = WS.charges(TP.fused(a, b))
        assert Y == -T3


def test_only_the_charged_lepton_gives_a_third() -> None:
    """Colourless vertex pairs with s = 2 T3 = +-1 and charge q in thirds from -2 to 2: |u_s| = 1/3 only at s q = 1
    (and s q = -2 would give it too, |q| = 2, no fermion; u_s = +1/3 needs s q = -1/2 or 5/2, not in thirds); the
    leptons' charge q = -1 with s = -1."""
    hits = {(s, q) for s in (-1, 1) for q in (Fraction(k, 3) for k in range(-6, 7))
            if abs(LP.side_u_from_charges(*LP.fused_charges(q, Fraction(s, 2)), 0)) == Fraction(1, 3)}
    assert {s * q for s, q in hits} == {1, -2}
    for a, b in PP.joined_pairs("leptons"):
        assert P.particle(a).charge * 2 * P.particle(a).T3 == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
