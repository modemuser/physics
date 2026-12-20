"""The axes read in the standard view: CODATA's values and the named units (runs 2547, 2548).

The pure part, the four axes (time, length, mass, the bit), the constants over them, the SI's frame with its D4 and
triality, the derived units and the exact definitions,
is physics.math.units (the math side, which every side may read); everything of it is importable from here too. What is
here reads CODATA: the constants' values (hbar = h / TURN from the exact h, TURN = 2 pi the shared full turn), the axes in SI (the Planck units), and
the named units the textbooks use (eV to TeV, Hartree, Rydberg, cm^-1, fm, angstrom, Bohr radius, u, m_e, the Julian
year, the astronomical unit, the parsec), each a value in SI and a vector over the axes. Every unit of the package
enters through here; the tests rotate machine quantities into SI here.
"""
from __future__ import annotations

import math
from functools import lru_cache
from math import prod

from physics.math import alphabet
from physics.data import codata
from physics.math.units import *  # noqa: F401,F403  (the pure part, importable from here)

from physics.math.units import (_JOULE, _LENGTH, _MASS, _TIME, _apply, _det, _in_span, _inverse, _mul, _rows, AU_M,
                                CODATA_NAME, JULIAN_YEAR_S, PREFIX, mpc_m, parsec_m, to_standard)  # noqa: F401


def value(name: str) -> float:
    """a constant's SI value from CODATA; hbar as h / TURN (alphabet.turn) from the exact h (CODATA prints hbar cut off at ten
    digits, 6e-10 short)"""
    if name == "hbar":
        return codata.value("Planck constant")[0] / alphabet.turn()
    return codata.value(CODATA_NAME[name])[0]


def in_si(axis: str) -> float:
    """the axis's size in SI units, from CODATA's constants; the bit is k_B ln 2 J/K (k_B itself is a nat), the SI's
    kelvin axis ("Theta") the Planck temperature"""
    size = prod(value(n) ** float(x) for n, x in to_standard(axis).items())
    return size * math.log(2.0) if axis == "bit" else size


# ---------------------------------------------------------------- named units
# The units the textbooks use, each a value in SI and a vector over the axes (T, L, M, bit). Every value is built
# from CODATA (physics.data.codata) and the SI's exact defining constants; a decimal prefix or the day's 86 400 s is a
# definition, not a measurement. Every unit of the package enters through here.



def tick_seconds() -> float:
    """How long a tick lasts, in seconds: the tick is one on the time axis (our own Planck units are the hypercube's,
    every axis one), so in the standard view it is the Planck time, sqrt(hbar G / c^5). Not a Setting."""
    return in_si("T")


def named_units() -> dict[str, tuple[float, tuple[int, int, int, int]]]:
    """{unit: (value in SI, vector over the axes (T, L, M, bit))}.

    Energies (over the joule's axes): J; eV = e x 1 V with e the elementary charge (exact in SI; e enters the axes
    through alpha, SI_DEFINING["e"]), and keV, MeV, GeV, TeV; E_h the Hartree energy; Ry the Rydberg energy (h c R_inf);
    cm^-1, a wavenumber read as the energy h c / lambda (h c x 100 J, from the exact h and c: CODATA prints its
    wavenumber relationships cut off). Lengths: m, fm, angstrom, a_0 the Bohr radius. Masses: kg, u the atomic mass
    constant, m_e the electron's mass. Time: s and the Julian year (365.25 days of 86 400 s, a definition)."""
    return dict(_named())


@lru_cache(maxsize=1)
def _named() -> tuple:
    q = lambda name: codata.value(name)[0]
    ev = q("elementary charge")                                   # J per eV: e x 1 V
    hc = q("Planck constant") * value("c")                        # J m
    return (
        ("J", (1.0, _JOULE)), ("eV", (ev, _JOULE)), ("keV", (PREFIX["k"] * ev, _JOULE)),
        ("MeV", (PREFIX["M"] * ev, _JOULE)), ("GeV", (PREFIX["G"] * ev, _JOULE)), ("TeV", (PREFIX["T"] * ev, _JOULE)),
        ("E_h", (q("Hartree energy"), _JOULE)), ("Ry", (q("Rydberg constant times hc in J"), _JOULE)),
        ("cm^-1", (hc * 1e2, _JOULE)),
        ("m", (1.0, _LENGTH)), ("fm", (1e-15, _LENGTH)), ("angstrom", (1e-10, _LENGTH)),
        ("a_0", (q("Bohr radius"), _LENGTH)),
        ("kg", (1.0, _MASS)), ("u", (q("atomic mass constant"), _MASS)), ("m_e", (q("electron mass"), _MASS)),
        ("s", (1.0, _TIME)), ("julian_year", (JULIAN_YEAR_S, _TIME)),
        ("AU", (AU_M, _LENGTH)), ("pc", (parsec_m(), _LENGTH)), ("Mpc", (mpc_m(), _LENGTH)),
    )


def _unit(unit: str) -> tuple[float, tuple[int, int, int, int]]:
    units = named_units()
    if unit not in units:
        raise KeyError(f"no named unit {unit!r}; known: {sorted(units)}")
    return units[unit]


def to_si(x: float, unit: str) -> float:
    """x in the named unit, in SI"""
    return x * _unit(unit)[0]


def from_si(x: float, unit: str) -> float:
    """x in SI, in the named unit"""
    return x / _unit(unit)[0]


def convert(x: float, from_unit: str, to_unit: str) -> float:
    """x from one named unit to another; refused (ValueError) when their vectors over the axes differ"""
    (a, va), (b, vb) = _unit(from_unit), _unit(to_unit)
    if va != vb:
        raise ValueError(f"{from_unit} is {va} over the axes, {to_unit} is {vb}: not the same quantity")
    return x * a / b


def hbar_c(unit_energy: str = "MeV", unit_length: str = "fm") -> float:
    """hbar c in an energy unit times a length unit (MeV fm unless named), hbar = h / 2 pi from the exact h"""
    (e, ve), (l, vl) = _unit(unit_energy), _unit(unit_length)
    if ve != _JOULE or vl != _LENGTH:
        raise ValueError(f"hbar c takes an energy and a length, not {unit_energy} and {unit_length}")
    return value("hbar") * value("c") / (e * l)
