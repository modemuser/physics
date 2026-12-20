"""NICER (the Neutron star Interior Composition Explorer): a pulsar's mass and radius from its X-ray pulse, as data.

Read from registry/data/nicer.csv (nothing changed in the values; each row's source and DOI in its reference column):
PSR J0030+0451 by two independent analyses, Miller et al. 2019 (ApJL 887, L24) and Riley et al. 2019 (ApJL 887, L21),
and PSR J0740+6620 by Riley et al. 2021 (ApJL 918, L27) and Miller et al. 2021 (ApJL 918, L28),
the values and credible intervals of their abstracts (pages opened 15 Dec 2026).

    nicer(analysis, parameter)       (value, upper error, lower error); parameter 'mass' (solar masses) or
                                     'equatorial_radius' (km)
    analyses()                       the analyses in the file
    reference(analysis, parameter)   the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

NICER = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'nicer.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(NICER) as f:
        return freeze({(r['analysis'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']),
                                                        r['unit'], r['reference']) for r in csv.DictReader(f)})


def nicer(analysis: str, parameter: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[(analysis, parameter)]
    return v, p, m


def analyses() -> list[str]:
    return sorted({a for a, _p in _rows()})


def reference(analysis: str, parameter: str) -> str:
    return _rows()[(analysis, parameter)][4]
