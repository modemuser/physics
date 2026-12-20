"""The cosmos as a count (runs 2531, 2532): a flat universe's Hubble sphere is a hole, its mass N proton masses,
N = c^3/(2 G H m_p); Dirac's count (1/alpha_G)^2 is the machine's; the universe is 1920 combinations of it.

The count N alpha_G^2 = 1920 = 16 beth is an ansatz (16 Dec; a put-in from run 2532 until then): config
"universe_combinations", built from E8 as |W(E5)| = 16 x beth (the units hypercube's corners times a year) and read
in modem.modulation.tick_laws.universe_count. The count was chosen because Planck 2018's H0 gives
N alpha_G^2 = 1919.8 +- 11.9, so H0 from it is reached, not independently predicted. Why the Hubble sphere counts
|W(E5)| is open (run 2762). Constants (G, m_p, hbar, c) are arguments: nothing measured is held here.
"""
from __future__ import annotations

from fractions import Fraction

from physics.math import alphabet
from physics import config

BORROWED_LAWS: tuple[str, ...] = ("law_baryon_to_photon",)

from physics.modem.modulation import tick_laws


def count(alpha_G: float | Fraction) -> float:
    """N = universe_combinations / alpha_G^2: the universe's mass in proton masses (modem.modulation.tick_laws.universe_count)

    ansatz: universe_combinations"""
    return tick_laws.universe_count(alpha_G)


def hubble(alpha_G: float | Fraction, G: float, m_p: float, c: float) -> float:
    """H (1/s) of the flat universe whose Hubble sphere holds count(alpha_G) proton masses: c^3/(2 G m_p N)

    ansatz: universe_combinations"""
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
