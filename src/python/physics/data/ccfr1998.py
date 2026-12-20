"""CCFR 1998, the Gross-Llewellyn Smith integral (J. H. Kim et al., Phys. Rev. Lett. 81, 3595; doi:10.1103/
PhysRevLett.81.3595; arXiv:hep-ex/9808015), as data: int_0^1 F3(x, Q^2) dx in six bins of Q^2, neutrino
deep-inelastic scattering on iron with other experiments' xF3 data (Table III).

Read from registry/data/ccfr1998_gls.csv (nothing changed in the values):

    gls()           ((<Q^2> GeV^2, GLS, stat, syst), ...) in the paper's order; the systematic errors are correlated
                    in Q^2 (the table's caption)
    reference()     the source
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

CCFR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                    'ccfr1998_gls.csv')


@lru_cache(maxsize=1)
def _rows() -> tuple[Mapping[str, str], ...]:
    with open(CCFR, newline='') as f:
        return freeze(tuple(csv.DictReader(f)))


def gls() -> tuple[tuple[float, float, float, float], ...]:
    return tuple((float(r['Q2']), float(r['GLS']), float(r['stat']), float(r['syst'])) for r in _rows())


def reference() -> str:
    return _rows()[0]['reference']
