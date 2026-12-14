"""The cosmos as a count (runs 2531, 2532): a flat universe's Hubble sphere is a hole, its mass N proton masses,
N = c^3/(2 G H m_p); Dirac's count (1/alpha_G)^2 is the machine's; the universe is 1920 combinations of it.

PUT IN (run 2532, config "universe_combinations"): N alpha_G^2 = 1920. Read from Planck 2018's H0 (N alpha_G^2 = 1919.8 +- 11.9), so
H0 from it is a fit, not a prediction. Several machine counts give 1920 (8 x 240, 16 x 120, |W(D5)|); which one is
open. Constants (G, m_p, hbar, c) are arguments: nothing measured is held here.
"""
from __future__ import annotations

from fractions import Fraction

from physics import config


def count(alpha_G: float | Fraction) -> float:
    """N = universe_combinations / alpha_G^2: the universe's mass in proton masses"""
    return config.get("universe_combinations") / float(alpha_G) ** 2


def hubble(alpha_G: float | Fraction, G: float, m_p: float, c: float) -> float:
    """H (1/s) of the flat universe whose Hubble sphere holds count(alpha_G) proton masses: c^3/(2 G m_p N)"""
    return c ** 3 / (2 * G * m_p * count(alpha_G))
