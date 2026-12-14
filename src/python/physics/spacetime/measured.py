"""Measured cosmological parameters: Planck 2018 (Paper VI, Table 2, TT,TE,EE+lowE+lensing+BAO), as data.

Read from registry/data/planck2018.csv (fetched by registry/data/fetch_cosmology.py; nothing changed in the values).
value(name) gives (value, unit). hubble() is H0 in 1/s, with the megaparsec from the exact au and the parsec's
definition (648000/pi au): unit conversions, not measurements.
"""
from __future__ import annotations

import csv
import math
import os
from functools import lru_cache

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'planck2018.csv')
AU = 149597870700.0                          # m, exact (IAU 2012)
MPC = 1e6 * 648000 / math.pi * AU            # m, from the parsec's definition


@lru_cache(maxsize=None)
def table() -> dict[str, tuple[str, str, str]]:
    with open(DATA) as f:
        return {r['parameter']: (r['value'], r['unit'], r['reference']) for r in csv.DictReader(f)}


def value(name: str) -> tuple[float, str]:
    v, unit, _ = table()[name]
    return float(v), unit


def reference() -> str:
    return next(iter(table().values()))[2]


def hubble() -> float:
    """H0 in 1/s"""
    h, unit = value('H0')
    assert unit == 'km / (Mpc s)'
    return h * 1000 / MPC
