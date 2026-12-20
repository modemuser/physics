"""Where the three couplings meet: one-loop coefficients counted on E8's roots, run from the hinge (run 2543).

The light fields are roots: the gluon and W roots (spin 1), three families of left-handed roots (Weyl, spin 1/2) and one
L-shaped pair on two ring places other than k0 as the Higgs doublet (a complex scalar). One spin law (run 2539,
config "spin_screening_law") gives each coupling's slope on the modem's Mercator:

    b_i = sum_fields c(s) Tr G_i^2,   c(1) = -11/3, c(1/2) = 2/3, c(0) = 1/3,   d(1/alpha_i)/d ln mu = -b_i/(2 pi),

G_1 = sqrt(k) Y with k = sum T3^2 / sum Y^2 over the 240 roots (a coupling is its length in E8's one form), G_2 = T3,
G_3 = T3c. On the modem ln mu is the Mercator distance: each 1/alpha_i is a straight line, and two lines meet after
t turns, ln(M/M_Z) = 2 pi t, t = (1/alpha_i - 1/alpha_j)/(b_i - b_j), an exact fraction.

The hinge's couplings are the machine's (modem.modulation.tick_laws): alpha_2 = alpha_W = 1/30, alpha_em = 1/128, alpha_3 = 1/10,
read at M_Z (config "alpha_reading"), so 1/alpha_1 = k (1/alpha_em - 1/alpha_2) and sin^2 theta_W = alpha_em/alpha_2.

The proton: tau ~ M_X^4/(alpha_X^2 m_p^5), the dimension-six estimate of an X root's exchange (order of magnitude).
Masses and hbar are arguments; nothing measured is held here.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

from physics.math import alphabet
from physics.modem import kind as particles
from physics.math.units import JULIAN_YEAR_S     # the year as a unit of time (365.25 days of 86 400 s), a definition
from physics.modem.translation import screening as SC
from physics.modem.modulation import tick_laws
from physics.modem.projection.reading_point import reading_point

BORROWED_LAWS: tuple[str, ...] = ("one_loop_running", "proton_lifetime_dim6")

LIGHT_GAUGE = (particles.KIND_GAUGE_COLOUR, particles.KIND_GAUGE_WEAK)   # the X roots are heavy: they sit at the meeting


def hypercharge_normalisation() -> Fraction:
    """k = sum T3^2 / sum Y^2 over E8's 240 roots: 30/50 = 3/5"""
    ps = particles.all_particles()
    return sum((p.T3 ** 2 for p in ps), Fraction(0)) / sum((p.Y ** 2 for p in ps), Fraction(0))


def generators():
    """the three generators squared on a root: k Y^2, T3^2, T3c^2"""
    k = hypercharge_normalisation()
    return (lambda p: k * p.Y ** 2, lambda p: p.T3 ** 2, lambda p: SC.colour_t3(p) ** 2)


def family(j: int, k0: int = 0) -> list:
    """the left-handed roots of family j (ten at place j, five-bar on {k0, j}): 15 Weyl roots"""
    return [p for p in particles.all_particles() if particles.in_family(p, k0) and p.hand == 1
            and (p.places == (j,) or set(p.places) == {k0, j})]


def higgs_doublet(places: tuple[int, int] = (3, 4)) -> list:
    """the Higgs as the two L-shaped roots on a pair of ring places (both other than k0): one complex doublet"""
    return particles.with_kind(particles.KIND_5B_WEAK, places)


def coefficients(families: tuple[int, ...] = (1, 2, 3), higgs_places: tuple[int, int] = (3, 4),
                 k0: int = 0) -> tuple[Fraction, Fraction, Fraction]:
    """(b_1, b_2, b_3) = sum c(s) Tr G_i^2 over the light gauge roots, the families' Weyl roots and the Higgs pair"""
    gauge = [p for k in LIGHT_GAUGE for p in particles.with_kind(k)]
    weyl = [p for j in families for p in family(j, k0)]
    scalar = higgs_doublet(higgs_places)
    out = []
    for g in generators():
        tr = lambda roots: sum((g(p) for p in roots), Fraction(0))
        out.append(SC.spin_weight(2) * tr(gauge) + SC.spin_weight(1) * tr(weyl) + SC.spin_weight(0) * tr(scalar))
    return tuple(out)


def hinge_inverse_couplings(u: Fraction | None = None) -> tuple[Fraction, Fraction, Fraction]:
    """(1/alpha_1, 1/alpha_2, 1/alpha_3) at the reading point u (modem.projection.reading_point when None):
    (k (1/alpha_em - 1/alpha_W), 1/alpha_W, 1/alpha_s)"""
    u = reading_point() if u is None else u
    a_em, a_w, a_s = tick_laws.fine_structure(u), tick_laws.weak_coupling(), tick_laws.strong_coupling()
    return hypercharge_normalisation() * (1 / a_em - 1 / a_w), 1 / a_w, 1 / a_s


def hinge_weak_angle(u: Fraction | None = None) -> Fraction:
    """sin^2 theta_W = alpha_em/alpha_2 at the reading point u (modem.projection.reading_point when None): 30/128 = 15/64"""
    return tick_laws.fine_structure(reading_point() if u is None else u) / tick_laws.weak_coupling()


@dataclass(frozen=True)
class Meeting:
    i: int
    j: int
    turns: Fraction             # ln(M/M_Z)/(2 pi)
    inverse_coupling: Fraction  # 1/alpha_i = 1/alpha_j there
    b: tuple[Fraction, Fraction, Fraction]
    start: tuple[Fraction, Fraction, Fraction]


def meeting(i: int, j: int, families: tuple[int, ...] = (1, 2, 3), higgs_places: tuple[int, int] = (3, 4),
            start: tuple[Fraction, Fraction, Fraction] | None = None) -> Meeting:
    """where 1/alpha_i and 1/alpha_j (1-based) meet on the Mercator, run from start (the hinge by default) at M_Z"""
    b = coefficients(families, higgs_places)
    a = hinge_inverse_couplings() if start is None else start
    t = (a[i - 1] - a[j - 1]) / (b[i - 1] - b[j - 1])
    return Meeting(i, j, t, a[i - 1] - b[i - 1] * t, b, a)


def predicted_inverse_coupling(m: Meeting, n: int) -> Fraction:
    """1/alpha_n at M_Z if it met the other two at m: 1/alpha_X + b_n t"""
    return m.inverse_coupling + m.b[n - 1] * m.turns


def miss_at(m: Meeting, n: int) -> Fraction:
    """1/alpha_n run to the meeting minus 1/alpha_X there"""
    return m.start[n - 1] - m.b[n - 1] * m.turns - m.inverse_coupling


def weak_angle_from_three_meeting(families: tuple[int, ...] = (1, 2, 3),
                                  higgs_places: tuple[int, int] = (3, 4)) -> tuple[Fraction, Fraction]:
    """(t, sin^2 theta_W) with all three meeting, from the hinge's alpha_em and alpha_s:
    t = (k/alpha_em - (1 + k)/alpha_3)/(b_1 + k b_2 - (1 + k) b_3), 1/alpha_2 = 1/alpha_3 + (b_2 - b_3) t"""
    k = hypercharge_normalisation()
    b1, b2, b3 = coefficients(families, higgs_places)
    inv_em, inv_s = 1 / tick_laws.fine_structure(reading_point()), 1 / tick_laws.strong_coupling()
    t = (k * inv_em - (1 + k) * inv_s) / (b1 + k * b2 - (1 + k) * b3)
    return t, (inv_s + (b2 - b3) * t) / inv_em


def weak_angle_from_three_meeting_at(inverse_alpha_em: float, inverse_alpha_s: float,
                                     families: tuple[int, ...] = (1, 2, 3),
                                     higgs_places: tuple[int, int] = (3, 4)) -> tuple[float, float]:
    """(t, sin^2 theta_W at M_Z) when the three couplings meet at one scale, where sin^2 = 3/8 (the trace form), from
    the caller's 1/alpha_em and 1/alpha_s at M_Z (run 2742): the formula of weak_angle_from_three_meeting with the
    two couplings as arguments; nothing measured is held here"""
    k = float(hypercharge_normalisation())
    b1, b2, b3 = (float(b) for b in coefficients(families, higgs_places))
    t = (k * inverse_alpha_em - (1 + k) * inverse_alpha_s) / (b1 + k * b2 - (1 + k) * b3)
    return t, (inverse_alpha_s + (b2 - b3) * t) / inverse_alpha_em


def mass_at(m: Meeting, m_z: float) -> float:
    """the meeting's scale: M = M_Z e^(2 pi t), in M_Z's unit"""
    return m_z * math.exp(alphabet.turn() * float(m.turns))


def proton_lifetime_years(m_x_gev: float, inverse_alpha_x: float, m_p_gev: float, hbar_gev_s: float) -> float:
    """tau ~ M_X^4/(alpha_X^2 m_p^5) in natural units, times hbar (the caller's, in GeV s), in years"""
    tau_per_gev = m_x_gev ** 4 * float(inverse_alpha_x) ** 2 / m_p_gev ** 5
    return tau_per_gev * hbar_gev_s / JULIAN_YEAR_S
