"""The cosmos as a count (runs 2531, 2532): a flat universe's Hubble sphere is a hole, its mass N proton masses,
N = c^3/(2 G H m_p); Dirac's count (1/alpha_G)^2 is the machine's; the universe is 1920 combinations of it.

The count N alpha_G^2 = 1920 = 16 beth is a put-in (run 2532, config "universe_combinations", read in
modem.modulation.tick_laws.universe_count). Read from Planck 2018's H0 (N alpha_G^2 = 1919.8 +- 11.9), so
H0 from it is a fit, not a prediction. Several machine counts give 1920 (8 x 240, 16 x 120, |W(D5)|); which one is
open. Constants (G, m_p, hbar, c) are arguments: nothing measured is held here.
"""
from __future__ import annotations

from fractions import Fraction

from physics.math import alphabet
from physics import config

BORROWED_LAWS: tuple[str, ...] = ("law_baryon_to_photon",)

from physics.modem.modulation import tick_laws


def count(alpha_G: float | Fraction) -> float:
    """N = universe_combinations / alpha_G^2: the universe's mass in proton masses (modem.modulation.tick_laws.universe_count)"""
    return tick_laws.universe_count(alpha_G)


def hubble(alpha_G: float | Fraction, G: float, m_p: float, c: float) -> float:
    """H (1/s) of the flat universe whose Hubble sphere holds count(alpha_G) proton masses: c^3/(2 G m_p N)"""
    return c ** 3 / (2 * G * m_p * count(alpha_G))


def baryon_to_photon(omega_b_h2: float, G: float, m_p: float, k: float, T0: float, hbar: float, c: float,
                     h100: float, zeta3: float) -> float:
    """eta_B = n_b/n_gamma from Omega_b h^2 (run 2721), the borrowed law config "law_baryon_to_photon":
        n_b = Omega_b h^2 * 3 H100^2/(8 pi G m_p),   n_gamma = (2 zeta(3)/pi^2) (k T0/(hbar c))^3,
    the mass per baryon taken as the proton's. Every constant is an argument: nothing measured is held here."""
    config.get("law_baryon_to_photon")
    pi = alphabet.half_turn()
    n_gamma = 2 * zeta3 / pi ** 2 * (k * T0 / (hbar * c)) ** 3
    return omega_b_h2 * 3 * h100 ** 2 / (8 * pi * G * m_p) / n_gamma
