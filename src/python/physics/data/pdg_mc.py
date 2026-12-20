"""The Particle Data Group's table of masses, widths and Monte Carlo particle numbers (2026 edition), as data.

Read from registry/data/pdg_mass_width_2026.txt (fetched by registry/data/fetch_pdg_mc.py, byte for byte, from
https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt). Its lines are read as the file's header says (Fortran
FORMAT (BN, 4I8, 2(1X,E18.0, 1X,E8.0, 1X,E8.0), 1X,A21)): up to four Monte Carlo numbers, mass and width with errors
(GeV), and the name with its charge states, 'charge states appear, as appropriate, from left-to-right in the order -,
0, +, ++', one for each number (the quarks' as fractions, '+2/3', '-1/3').

    states()           every charge state: (MC number, name, charge, mass GeV or None where none is printed)
    quarks(mcid)       the quark content the PDG's numbering scheme gives a meson or baryon number (Review of Particle
                       Physics, 'Monte Carlo particle numbering scheme'): quark codes 1 d, 2 u, 3 s, 4 c, 5 b, 6 t, an
                       antiquark negative. A meson n_q2 n_q3 n_J: the quark of the heavier code is a quark if its code
                       is even (up-type) and an antiquark if odd (down-type), the other one the opposite; the
                       antiparticle (negative number) the conjugate. A baryon n_q1 n_q2 n_q3 n_J: three quarks.
    baryon_number(mcid)  +1 for a baryon number, -1 for an antibaryon, 0 for a meson (the scheme's four digits)
    ground_state(mcid) True for a number below 10 000, without the scheme's radial and orbital digits: the ground
                       states, and excited baryons that keep the pre-2012 numbers (the file's header)
"""
from __future__ import annotations

import os
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

MASS_WIDTH = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                          'pdg_mass_width_2026.txt')
CHARGES = {'--': -2, '-': -1, '0': 0, '+': 1, '++': 2}
SCHEME_GROUND = 10_000          # numbers below this have no n_r, n_L digits (the scheme's ground states)


@dataclass(frozen=True)
class State:
    mcid: int
    name: str
    charge: Fraction
    mass: float | None          # GeV; none printed for the neutrinos


@lru_cache(maxsize=1)
def states() -> tuple[State, ...]:
    out = []
    with open(MASS_WIDTH, encoding='latin-1') as f:
        for line in f:
            if line.startswith('*') or not line.strip():
                continue
            ids = [int(line[i:i + 8]) for i in range(0, 32, 8) if line[i:i + 8].strip()]
            mass = float(line[33:51]) if line[33:51].strip() else None
            field = line[107:128].rstrip('\n')
            name, charges = field.split()[0], field.split()[-1].split(',')
            if len(charges) != len(ids):
                raise ValueError(f'{len(ids)} numbers and {len(charges)} charges: {line!r}')
            out += [State(i, name, Fraction(CHARGES[c]) if c in CHARGES else Fraction(c), mass) for i, c in zip(ids, charges)]
    return tuple(out)


def _digits(mcid: int) -> tuple[int, int, int, int]:
    n = abs(mcid) % 10_000
    return n // 1000 % 10, n // 100 % 10, n // 10 % 10, n % 10


def ground_state(mcid: int) -> bool:
    return abs(mcid) < SCHEME_GROUND


def baryon_number(mcid: int) -> int:
    q1, q2, q3, _ = _digits(mcid)
    if not (q2 and q3):
        raise ValueError(f'{mcid} is not a hadron number')
    return (1 if mcid > 0 else -1) if q1 else 0


def quarks(mcid: int) -> tuple[int, ...]:
    """quark codes, an antiquark negative"""
    q1, q2, q3, _ = _digits(mcid)
    if not (q2 and q3):
        raise ValueError(f'{mcid} is not a hadron number')
    if q1:
        qs = (q1, q2, q3)
    else:
        heavy, light = (q2, q3) if q2 >= q3 else (q3, q2)
        qs = (heavy, -light) if heavy % 2 == 0 else (light, -heavy)
    return qs if mcid > 0 else tuple(-q for q in qs)
