"""Thermodynamics with the bit as the base unit (run 2769, 16 Dec: "If we can use a bit as a base unit, it's much
better than temperature. Temperature feels like a macroscopic thing. And our machine is a bit machine").

Entropy is counted in bits, and temperature is derived: an energy per bit,

    eps = k_B T ln 2                    (Landauer's energy of one bit; config "eps" is the same eps),

so k_B and the kelvin appear only here, where the observer names a temperature (kelvin and energy_per_bit translate).
The textbook laws keep their published forms, each with k_B gone (physics.math.cube.in_bits: k_B^n -> (ln 2)^-n):

    Boltzmann            S = log2 W                                     (S = k_B ln W)
    Landauer             Q >= eps per bit erased                        (Q >= k_B T ln 2)
    Stefan-Boltzmann     j = pi^2 eps^4 / (60 hbar^3 c^2 (ln 2)^4)      (j = sigma T^4)
    Bekenstein-Hawking   S = A / (4 l_P^2 ln 2) = 4 pi G M^2 / (hbar c ln 2)
    Hawking              eps_H = hbar c^3 ln 2 / (8 pi G M)             (T_H = hbar c^3 / (8 pi G M k_B))
    ideal gas            p V = N eps / ln 2                             (p V = N k_B T)

and Smarr's eps_H S = M c^2 / 2 has no ln 2 left. The constants are CODATA's through physics.observer.si.
"""
from __future__ import annotations

import math

from physics.math import alphabet
from physics.observer import si

BORROWED_LAWS: tuple[str, ...] = ("law_landauer_heat",)

LN2 = math.log(2.0)


def energy_per_bit(kelvin_temperature: float) -> float:
    """eps = k_B T ln 2 in J per bit: the observer's temperature read as an energy per bit"""
    return si.value("k_B") * kelvin_temperature * LN2


def kelvin(eps: float) -> float:
    """T = eps / (k_B ln 2): the energy per bit named as a temperature in kelvin"""
    return eps / (si.value("k_B") * LN2)


def boltzmann_entropy(ways: float) -> float:
    """S = log2 W bits"""
    return math.log2(ways)


def landauer_heat(bits: float, eps: float) -> float:
    """the least heat of erasing n bits at eps per bit: n eps"""
    return bits * eps


def stefan_boltzmann_flux(eps: float) -> float:
    """j = pi^2 eps^4 / (60 hbar^3 c^2 (ln 2)^4) in W m^-2, pi the half turn"""
    pi = alphabet.half_turn()
    return pi ** 2 * eps ** 4 / (60 * si.value("hbar") ** 3 * si.value("c") ** 2 * LN2 ** 4)  # number: Stefan-Boltzmann's published 60 (Planck's integral, 3! zeta(4) = pi^4/15)


def bekenstein_hawking_entropy(mass: float) -> float:
    """S = A / (4 l_P^2 ln 2) bits for a hole of mass M (kg): A = 4 pi r_s^2, r_s = 2 G M / c^2, l_P^2 = hbar G / c^3"""
    pi = alphabet.half_turn()
    hbar, g, c = si.value("hbar"), si.value("G"), si.value("c")
    r_s = 2 * g * mass / c ** 2
    return 4 * pi * r_s ** 2 / (4 * hbar * g / c ** 3 * LN2)


def hawking_energy_per_bit(mass: float) -> float:
    """eps_H = hbar c^3 ln 2 / (8 pi G M) in J per bit"""
    pi = alphabet.half_turn()
    return si.value("hbar") * si.value("c") ** 3 * LN2 / (8 * pi * si.value("G") * mass)


def ideal_gas_pressure(particles: float, volume: float, eps: float) -> float:
    """p = N eps / (V ln 2) in Pa"""
    return particles * eps / (volume * LN2)
