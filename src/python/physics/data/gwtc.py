"""LIGO/Virgo, GWTC-1 (Phys. Rev. X 9, 031040, 2019): the gravitational-wave remnants, as data.

Read from registry/data/gw_remnants.csv (nothing changed in the values): GWTC-1's remnant masses, spins and redshifts
(Table III, 90 per cent intervals), with Abedi, Dykaar and Afshordi's echo delay (Phys. Rev. D 96, 082004, 2017) and
the IAU's nominal GM and radius of the sun beside them. gw(event, parameter) gives (value, upper error, lower error).
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

GW = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'gw_remnants.csv')


@lru_cache(maxsize=None)
def _gw() -> Mapping[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(GW) as f:
        return freeze({(r['event'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'],
                                                      r['reference']) for r in csv.DictReader(f)})


def gw(event: str, parameter: str) -> tuple[float, float, float]:
    """A published gravitational-wave number (registry/data/gw_remnants.csv): (value, upper error, lower error);
    GWTC-1 remnants (90 per cent intervals), Abedi et al.'s echo delay, the IAU nominal GM of the sun"""
    v, p, m, _, _ = _gw()[(event, parameter)]
    return v, p, m


def gw_reference(event: str, parameter: str) -> str:
    return _gw()[(event, parameter)][4]
