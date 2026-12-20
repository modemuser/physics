"""NANOGrav and CHIME radio timing of PSR J0740+6620 (Fonseca et al. 2021, ApJL 915, L12), as data.

Read from registry/data/nanograv.csv (nothing changed in the values): the pulsar's mass from the Shapiro delay, the
abstract's value and 68.3 per cent credible interval (page opened 15 Dec 2026).

    nanograv(pulsar, parameter)     (value, upper error, lower error); 'mass' in solar masses
    reference(pulsar, parameter)    the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

NANOGRAV = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                        'nanograv.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(NANOGRAV) as f:
        return freeze({(r['pulsar'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']),
                                                      r['unit'], r['reference']) for r in csv.DictReader(f)})


def nanograv(pulsar: str, parameter: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[(pulsar, parameter)]
    return v, p, m


def reference(pulsar: str, parameter: str) -> str:
    return _rows()[(pulsar, parameter)][4]
