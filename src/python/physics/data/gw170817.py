"""LIGO and Virgo's GW170817: the neutron stars' tidal deformability (Abbott et al. 2018, PRL 121, 161101), as data.

Read from registry/data/gw170817.csv (nothing changed in the values): Lambda_1.4, the dimensionless tidal
deformability of a 1.4 solar-mass star with a common equation of state for both stars, section III of the paper, its
90 per cent symmetric credible interval (read 15 Dec 2026).

    gw170817(parameter)     (value, upper error, lower error); 'Lambda_1.4'
    reference(parameter)    the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

GW170817 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                        'gw170817.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, tuple[float, float, float, str, str]]:
    with open(GW170817) as f:
        return freeze({r['parameter']: (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'],
                                        r['reference']) for r in csv.DictReader(f)})


def gw170817(parameter: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[parameter]
    return v, p, m


def reference(parameter: str) -> str:
    return _rows()[parameter][4]
