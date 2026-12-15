"""Hydrogen's and deuterium's transition frequencies from the package (run 2708).

A level (n, l, j) of the atom is Dirac's level through the lens less its rest mass, plus what the lens leaves out:

    E(n, l, j) = -mu u^2/(1 + sqrt(1 - u^2)) + level_shift(n, l, j),       u = tanh y = modem.lens.level_speed(n, j),

the binding mu (1 - sech y) written as mu u^2/(1 + sqrt(1 - u^2)) (the same law; the form mu (1 - sech y) loses
mu x 1e-16 = 5e-11 eV, 12 kHz, to the rounding of two numbers near one, more than the finest measured interval's 10 Hz),
level_shift the recoil, the Lamb shift to two loops and alpha (Z alpha)^6, Salpeter's recoil and the nucleus's size
(atoms.lamb.level_shift). A transition's frequency is nu = [E(upper) - E(lower)]/h times the scale (config
hydrogen_scale; atoms.lamb.rydberg_scale): 1 for alpha^2 m_e/2 from the measured alpha and m_e, CODATA's R_inf over it
for 'Rydberg constant'.

The nucleus: the proton (the PDG's mass) for 'H', the deuteron (CODATA's mass) for 'D'. Its size: atoms.lamb.finite_size
reads the proton's rms charge radius whatever the nucleus, so deuterium's levels carry the proton's size (a limit,
stated in tests/atoms/test_transitions.py, the deuterium target).
"""
from __future__ import annotations

import math
import re
from fractions import Fraction

from physics import config, si

LETTERS = "SPDFGHIK"


def alpha() -> float:
    return float(config.get("alpha_em"))


def electron_mass() -> float:
    """m_e in eV (the PDG)"""
    from physics.particles import measured as PM
    return si.convert(PM.mass("S003").value, "MeV", "eV")


def nucleus_mass(isotope: str) -> float:
    """the nucleus's mass in eV: the proton's (the PDG) for 'H', the deuteron's (CODATA 2022) for 'D'"""
    if isotope == "H":
        from physics.particles import measured as PM
        return si.convert(PM.mass("S016").value, "MeV", "eV")
    if isotope == "D":
        from physics import codata
        return si.convert(codata.value("deuteron mass energy equivalent in MeV")[0], "MeV", "eV")
    raise ValueError(f"no nucleus for {isotope!r}")


def reduced_mass(isotope: str) -> float:
    m, big = electron_mass(), nucleus_mass(isotope)
    return m * big / (m + big)


def binding(n: int, j: float, isotope: str) -> float:
    """mu (1 - sech y) = mu u^2/(1 + sqrt(1 - u^2)), eV: the lens's binding of the level (n, j)"""
    from physics.modem import lens
    u = lens.level_speed(n, j, alpha())
    return reduced_mass(isotope) * u * u / (1 + math.sqrt(1 - u * u))


def energy(n: int, l: int, j: float, isotope: str) -> float:
    """the level's energy less the rest masses, eV: minus the lens's binding plus what the lens leaves out"""
    from physics.atoms import lamb
    return -binding(n, j, isotope) + lamb.level_shift(n, l, j, 1, alpha(), electron_mass(), reduced_mass(isotope))


def parse(level: str) -> tuple[tuple[Fraction, int, int, float], ...]:
    """'2S1/2' -> ((1, 2, 0, 0.5),): (weight, n, l, j); a level without j ('4P') is the centroid of its j levels,
    weighted by 2j + 1"""
    m = re.fullmatch(r"(\d+)([A-Z])(?:(\d+)/2)?", level)
    if not m:
        raise ValueError(f"no level {level!r}")
    n, l = int(m.group(1)), LETTERS.index(m.group(2))
    if m.group(3):
        return ((Fraction(1), n, l, int(m.group(3)) / 2),)
    js = [Fraction(2 * l + s, 2) for s in (-1, 1) if 2 * l + s > 0]
    total = sum(2 * j + 1 for j in js)
    return tuple((Fraction(2 * j + 1) / total, n, l, float(j)) for j in js)


def level_energy(level: str, isotope: str, part=energy) -> float:
    """the level's energy, eV (a centroid's weighted over its j levels); part another energy of (n, l, j, isotope),
    e.g. one term of it"""
    return sum(float(w) * part(n, l, j, isotope) for w, n, l, j in parse(level))


def frequency(isotope: str, lower: str, upper: str, part=energy) -> float:
    """nu = [E(upper) - E(lower)]/h on the scale (config hydrogen_scale), kHz; part as in level_energy"""
    from physics import codata
    from physics.atoms import lamb
    de = level_energy(upper, isotope, part) - level_energy(lower, isotope, part)
    per_khz = codata.value("Planck constant")[0] * 1e3                       # J per kHz, h exact
    return si.to_si(de, "eV") / per_khz * lamb.rydberg_scale(alpha(), electron_mass())


def observed(t, part=energy) -> float:
    """CODATA's observational equation for a measured row t (physics.data.codata_transitions.Transition), kHz: the
    interval [E(upper) - E(lower)]/h of t's isotope, less t.less's factor times its interval when it has one; part as
    in level_energy"""
    nu = frequency(t.isotope, t.lower, t.upper, part)
    if t.less:
        factor, iso, lo, up = t.less
        nu -= float(factor) * frequency(iso, lo, up, part)
    return nu
