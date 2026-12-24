"""How a count becomes an arc (run 2810).

A radian is a length: the arc over the radius. On Mercator's map of a sphere of radius one (the modem's projection,
u = sin theta = tanh phi) the horizontal coordinate is the longitude, so a length laid along a circle of latitude is a
longitude with no factor but the circle's radius. A count dealt as straight pushes across the radius becomes an arc
from below.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics.math import alphabet


def longitude_of_a_length(length: Fraction | float, u: Fraction | float) -> float:
    """the longitude, in radians, covered by a length laid along the circle of latitude at u = sin(latitude) on a
    sphere of radius one: length / sqrt(1 - u^2); exactly the length on the equator"""
    if u == 0:
        return float(length)
    return float(length) / math.sqrt(1 - float(u) ** 2)


def straight_pushes(x: float, n: int) -> float:
    """the angle turned by n equal pushes of x/n across a pointer of length one, each from where the last left it
    and scaled to the pointer: n atan(x/n)"""
    return n * math.atan(x / n)


def measured_phase() -> tuple[float, float]:
    """Brannen's phase of the charged leptons from the three measured masses alone (modem.translation.family_wheel,
    data.pdg), and its error from the tau's mass (the electron's and muon's are far smaller)"""
    from physics.data import pdg
    from physics.modem.translation import family_wheel as FW
    ids = FW.SECTORS["charged leptons"]
    m = [pdg.mass(i) for i in ids]

    def phase(tau: float) -> float:
        return FW.folded_phase(FW.wheel([math.sqrt(m[0].value), math.sqrt(m[1].value), math.sqrt(tau)]))

    delta = phase(m[2].value)
    error = max(abs(phase(m[2].value + m[2].error_positive) - delta),
                abs(phase(m[2].value - m[2].error_negative) - delta))
    return delta, error


# -- Koide's phase and modulus from the shares at one point (run 2811) -----------------------------------------------

def a_day_of_the_coupling(u: Fraction) -> Fraction:
    """thirty ticks of the electric coupling at the point u: the day times tick_laws.fine_structure(u), which is the
    product of the shares alpha omega = (1 - u^2)/4"""
    from physics.math.alphabet import DALETH
    from physics.modem.modulation import tick_laws
    return DALETH * tick_laws.fine_structure(Fraction(u))


def clock(u: Fraction) -> Fraction:
    """N = alpha/omega at the point u = omega - alpha: (1 - u)/(1 + u)"""
    u = Fraction(u)
    return (1 - u) / (1 + u)


def measured_modulus_squared() -> tuple[float, float]:
    """|c/d|^2 = r^2/4 of the charged leptons' wheel from the three measured masses (family_wheel, data.pdg), and its
    error from the tau's mass"""
    from physics.data import pdg
    from physics.modem.translation import family_wheel as FW
    m = [pdg.mass(i) for i in FW.SECTORS["charged leptons"]]

    def modulus2(tau: float) -> float:
        return float(FW.wheel([math.sqrt(m[0].value), math.sqrt(m[1].value), math.sqrt(tau)]).r2) / 4

    got = modulus2(m[2].value)
    return got, max(abs(modulus2(m[2].value + m[2].error_positive) - got),
                    abs(modulus2(m[2].value - m[2].error_negative) - got))


def ratios_of(modulus_squared: Fraction | float, phase: Fraction | float) -> tuple[float, float]:
    """(second/first, third/second) of the masses (1 + 2 |c/d| cos(phase + k turn/3))^2, lightest first"""
    r = 2 * math.sqrt(float(modulus_squared))
    m = sorted((1 + r * math.cos(float(phase) + alphabet.turn() * k / 3)) ** 2 for k in range(3))
    return m[1] / m[0], m[2] / m[1]
