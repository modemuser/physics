"""Barnes, Godfrey and Swanson 2005, Higher charmonia (Phys. Rev. D 72, 054026; doi:10.1103/PhysRevD.72.054026;
arXiv:hep-ph/0505002), as data: the string tension of the quark-antiquark potential as two models fit charmonium.

Read from registry/data/bgs2005.csv (nothing changed in the values; each row carries the sentence it is printed in):

    string_tension_nr    b = 0.1425 GeV^2, the nonrelativistic potential model fitted to the 11 established c-cbar
                         masses (section II.A)
    string_tension_gi    b = 0.18 GeV^2, the Godfrey-Isgur relativized model (section II.B)

    value(parameter)     (value, unit)
    reference(parameter) the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

BGS2005 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                       'bgs2005.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, tuple[float, str, str]]:
    with open(BGS2005, newline='') as f:
        return freeze({r['parameter']: (float(r['value']), r['unit'], r['reference']) for r in csv.DictReader(f)})


def value(parameter: str) -> tuple[float, str]:
    v, unit, _ = _rows()[parameter]
    return v, unit


def reference(parameter: str) -> str:
    return _rows()[parameter][2]
