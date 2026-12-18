"""Hydrogen's and deuterium's measured transition frequencies: CODATA 2022's input data for the Rydberg constant.

Read from registry/data/codata_transitions.csv: the 29 rows A1 to A29 of Table XI of Mohr, Newell, Taylor and
Tiesinga, "CODATA recommended values of the fundamental physical constants: 2022", Rev. Mod. Phys. 97, 025002 (2025),
doi:10.1103/RevModPhys.97.025002 (read from the arXiv copy, arXiv:2409.03787v1, with pdftotext; nothing changed in the
values). Each row is one measured frequency Delta E/h between hyperfine centroids, from a named experiment (lab, first
author, year, journal, DOI, each DOI checked at Crossref), with its standard uncertainty in kHz.

As CODATA's observational equations (Table XVII) read them: a row "lower - upper" is [E(upper) - E(lower)]/h, so the
Lamb-shift rows "2P1/2 - 2S1/2" are E(2S1/2) - E(2P1/2) > 0; a row with `less` is that interval less `factor` times a
second interval (1/4 of 1S-2S or 1S-3S in A1-A4, A20, A21, A24, A25; A5 is D's 1S-2S less H's); A8's upper level "4P"
is the centroid of 4P1/2 and 4P3/2 weighted by 2j + 1.

    rows()          every row, in the table's order, as Transition
    row(label)      one row by CODATA's label ('A7')
    edition()       the source, as one line
    expansion_factor()  CODATA's expansion factor on these rows' uncertainties (Sec. XV)
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                    'codata_transitions.csv')


@dataclass(frozen=True)
class Transition:
    label: str                      # CODATA's item label, A1 to A29
    isotope: str                    # 'H' or 'D'
    lower: str                      # e.g. '1S1/2'
    upper: str                      # e.g. '2S1/2'; '4P' the 2j + 1 centroid
    less: tuple[Fraction, str, str, str] | None    # (factor, isotope, lower, upper) of the interval taken off
    value: float                    # kHz
    uncertainty: float              # kHz, one standard uncertainty
    value_text: str                 # as printed
    rel_uncertainty: float          # as printed
    lab: str
    first_author: str
    year: int
    journal: str
    doi: str


@lru_cache(maxsize=None)
def _table() -> tuple[Mapping[str, str], ...]:
    with open(DATA) as f:
        return freeze(tuple(csv.DictReader(f)))


def _row(r: Mapping[str, str]) -> Transition:
    less = ((Fraction(r['less_factor']), r['less_isotope'], r['less_lower'], r['less_upper'])
            if r['less_factor'] else None)
    if r['unit'] != 'kHz':
        raise ValueError(f"{r['label']}: unit {r['unit']!r}, the table is in kHz")
    return Transition(r['label'], r['isotope'], r['lower'], r['upper'], less, float(r['value']),
                      float(r['uncertainty']), r['value_text'], float(r['rel_uncertainty']), r['lab'],
                      r['first_author'], int(r['year']), r['journal'], r['doi'])


@lru_cache(maxsize=None)
def rows() -> tuple[Transition, ...]:
    return tuple(_row(r) for r in _table())


def row(label: str) -> Transition:
    for t in rows():
        if t.label == label:
            return t
    raise KeyError(f"no row {label!r} in {edition()}")


def edition() -> str:
    return _table()[0]['edition']


def expansion_factor() -> float:
    """CODATA 2022's expansion factor on the uncertainties of all 29 rows A1-A29 (and of the 25 additive corrections to
    theory, Table XII, and the six muonic Lamb shifts, Table XIV): 1.7, chosen to bring every normalized residual of
    its whole adjustment (R_inf, r_p, r_d and the rest fitted) to 2 or less; the initial adjustment had
    chi^2 = 109.6 for 54 degrees of freedom (R_B = 1.42), the final 44.2 (R_B = 0.90). Read in Sec. XV of the paper
    (arXiv:2409.03787v1), not recalled (run 2709)."""
    return 1.7
