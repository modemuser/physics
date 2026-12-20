"""The Hubble Space Telescope's Sirius B (Bond et al. 2017, ApJ 840, 70), as data.

Read from registry/data/hst.csv (nothing changed in the values; each row's source and DOI in its reference column):
Sirius B's dynamical mass (the abstract), its radius and effective temperature from the STIS spectra (section 6; the
radius's error is the model fit's internal error only, the paper says the systematic one is modestly larger). Pages
opened 15 Dec 2026.

    hst(object, parameter)        (value, upper error, lower error); 'mass' (solar masses), 'radius' (solar radii),
                                  'effective_temperature' (K)
    reference(object, parameter)  the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

HST = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'hst.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(HST) as f:
        return freeze({(r['object'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']),
                                                       r['unit'], r['reference']) for r in csv.DictReader(f)})


def hst(obj: str, parameter: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[(obj, parameter)]
    return v, p, m


def reference(obj: str, parameter: str) -> str:
    return _rows()[(obj, parameter)][4]
