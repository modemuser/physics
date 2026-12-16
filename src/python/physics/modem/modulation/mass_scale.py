"""The mass scale: from the chronon's rate to the body's (run 2778).

Run 2777 read a body's mass as its chronons' flips per tick (hand_flip: m = (pi/2) flips a tick, Planck masses when the
tick is the Planck time) and put in the day's counts (the electron's root carries a bit on 15 ticks of 30: nu = 1/2): a
mass of the Planck scale, 10^22 too heavy. The step it skipped is gravity's coupling. With G fixing the tick,

    alpha_G = G m_p^2/(hbar c) = (m_p/m_P)^2,        so   m_p/m_P = sqrt(alpha_G),
    nu_p = (2/pi) m_p/m_P = (2/pi) sqrt(alpha_G)                  (the proton's flips per tick),

and the package's alpha_G = alpha_em(u) 2^-gravity_halvings (tick_laws.gravitational_coupling; an ansatz) is 2^-127 at the
hinge u = -1/4, where 1/alpha_em = 128 = 2^7: m_p/m_P = 2^-(120 + 7)/2 = 2^-63.5, the year of halvings and alpha_em's 7,
halved by the square root. The hierarchy between the Planck mass and the proton IS the halvings: one number, the same
count match on CODATA's alpha_G (run 2530), seen in kilograms.

The electron on the same seesaw (run 2779): the proton's function (screening.gravitational_coupling_read_by_the_proton)
takes from its reader only the charge squared q^2 and the reading point u, through 1 - u^2; the seesaw's other end -r has
the same q^2, the same sides (E_e, E_o) and so the same m^2 = 4 E_e E_o and the same own swing. Every reading here is
even under r -> -r, so each gives the electron the proton's alpha_G:

    coupling_read_by(root, u, ...)   alpha_G read by a root (its q^2) at u
    own_swing(root)                  u = (E_e - E_o)/(E_e + E_o), the root's own swing (CRY-NEW-285, CRY-NEW-342)
    seesaw_mass_squared(root)        m^2 = 4 E_e E_o (CRY-NEW-285)
    pivot_exponent(a, b)             n with a b = 2^-n (masses in Planck masses): the pivot P^2 = m_a m_b
    reading_for_coupling(alpha_G)    the u >= 0 where the bare alpha_em(u) 2^-gravity_halvings equals alpha_G
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.math import alphabet
from physics.math.cube import MARGOLUS_LEVITIN_FACTOR


def body_over_planck(alpha_G: float | Fraction) -> float:
    """m/m_P = sqrt(alpha_G): the body's mass in Planck masses from its gravitational coupling G m^2/(hbar c)"""
    return math.sqrt(float(alpha_G))


def flips_per_tick(m_over_planck: float) -> float:
    """nu = m/m_P / (pi/2): the body's flips per tick at the Margolus-Levitin time (hand_flip, m = (pi/2) nu)"""
    return m_over_planck / (float(MARGOLUS_LEVITIN_FACTOR) * alphabet.turn())


def flip_exponent(m_over_planck: float) -> float:
    """n with nu = 2^-n: -log2 of the body's flips per tick"""
    return -math.log2(flips_per_tick(m_over_planck))


def halvings_exponent(u: Fraction) -> Fraction:
    """n with sqrt(alpha_G(u)) = 2^-n exactly: (gravity_halvings + log2(1/alpha_em(u)))/2, for a u where 1/alpha_em is a
    power of two (u = +-1/4: 2^7; u = +-7/8: 2^9, run 2766); 127/2 at the hinge.
    ansatz: gravity_halvings"""
    from physics import config
    from physics.modem.modulation import tick_laws
    inverse = 1 / tick_laws.fine_structure(u)
    if inverse.denominator != 1 or inverse.numerator & (inverse.numerator - 1):
        raise ValueError(f"1/alpha_em = {inverse} at u = {u} is not a power of two")
    return Fraction(int(config.get("gravity_halvings")) + inverse.numerator.bit_length() - 1, 2)


def coupling_read_by(root, u, mu: float, pairs, w_mass: float) -> float:
    """alpha_G read by a root at u: the proton's function (screening.gravitational_coupling_read_by_the_proton) given the
    root's charge squared from the labels; the rest (u, the scale mu, the pairs, the W) is the same for every reader"""
    from physics.math import kind
    from physics.modem.translation import screening
    q = kind.particle(root).charge
    return screening.gravitational_coupling_read_by_the_proton(u, mu, pairs, w_mass, q * q)


def own_swing(root) -> Fraction:
    """u = (E_e - E_o)/(E_e + E_o): the root's own swing from its two sides (CRY-NEW-342; |u| = 1/5 on the doublets L)"""
    from physics.modem.screen import reflect
    ev, od = reflect.sides(root)
    return Fraction(ev - od, ev + od)


def seesaw_mass_squared(root) -> Fraction:
    """m^2 = 4 E_e E_o = E^2 - p^2 with E = E_e + E_o, p = E_e - E_o (CRY-NEW-285): the root's seesaw mass squared"""
    from physics.modem.screen import reflect
    ev, od = reflect.sides(root)
    return Fraction(4 * ev * od)


def pivot_exponent(a_over_planck: float, b_over_planck: float) -> float:
    """n with m_a m_b/m_P^2 = 2^-n: the pivot P of a seesaw with m_a m_b = P^2, in halvings of the Planck mass squared"""
    return -math.log2(a_over_planck * b_over_planck)


def reading_for_coupling(alpha_G: float) -> float:
    """the u >= 0 where the bare alpha_G(u) = (1 - u^2)/ℶ 2^-gravity_halvings equals alpha_G:
    u = sqrt(1 - ℶ 2^gravity_halvings alpha_G); on the Mercator 1 - u^2 = 1/cosh^2 phi.
    ansatz: gravity_halvings"""
    from physics import config
    from physics.modem.modulation import tick_laws
    edge = tick_laws.year() * 2.0 ** int(config.get("gravity_halvings")) * float(alpha_G)
    if not 0 <= edge <= 1:
        raise ValueError(f"no u in [0, 1] reads alpha_G = {alpha_G}")
    return math.sqrt(1 - edge)
