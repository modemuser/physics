"""The measured particles: the Particle Data Group's summary values, every particle and property the PDG API lists
(`registry/data/pdg_summaries.csv`, fetched by `registry/data/fetch_pdg.py`). The mirror of `atoms.measured` (NIST) and
`nuclei.measured` (IAEA): measured values are the screen's targets, never inputs to the machine.

    summaries()      every row as the PDG gives it (particle id, property id, description, value, errors, unit, limit)
    value(pdgid)     one property by its PDG id (e.g. 'S016M', the proton's mass), as a Measured
    mass(particle)   a particle's mass by its PDG particle id (e.g. 'S016'), in MeV whatever unit the PDG uses
"""
from __future__ import annotations

import csv
import os
from dataclasses import dataclass
from functools import lru_cache

from physics import units

BORROWED_LAWS: tuple[str, ...] = ()

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'registry', 'data', 'pdg_summaries.csv'))
MASS_PROPERTY = {'Q007': 'Q007TP'}    # the top quark: the PDG's mass from direct measurements (no plain 'M' property)
TO_MEV = {u + 'eV': units.PREFIX[u] / units.PREFIX['M'] for u in ('', 'k', 'M', 'G', 'T')}   # decimal prefixes (physics.units)


@dataclass(frozen=True)
class Measured:
    pdgid: str
    description: str
    value: float
    error_positive: float | None
    error_negative: float | None
    unit: str
    is_limit: bool
    text: str


def _num(x: str) -> float | None:
    return float(x) if x not in ('', 'None') else None


@lru_cache(maxsize=1)
def summaries() -> list[dict]:
    """Every row of the table; 'is_limit' as a bool."""
    with open(DATA, newline='') as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        r['is_limit'] = r['is_limit'] == 'True'
    return rows


@lru_cache(maxsize=None)
def value(pdgid: str) -> Measured:
    """One property by its PDG id."""
    for r in summaries():
        if r['pdgid'] == pdgid:
            return Measured(pdgid, r['description'], float(r['value']), _num(r['error_positive']),
                            _num(r['error_negative']), r['unit'], r['is_limit'], r['value_text'])
    raise KeyError(pdgid)


def mass(particle: str) -> Measured:
    """A particle's mass in MeV, by its PDG particle id ('S016' the proton). Uses the property '<id>M'."""
    m = value(MASS_PROPERTY.get(particle, particle + 'M'))
    k = TO_MEV[m.unit]
    scale = lambda e: None if e is None else e * k
    return Measured(m.pdgid, m.description, m.value * k, scale(m.error_positive), scale(m.error_negative), 'MeV',
                    m.is_limit, m.text)
