"""Optical clocks: the 27Al+ quantum-logic clock of Brewer et al. (Phys. Rev. Lett. 123, 033201, 2019), as data.

Read from registry/data/clocks.csv (nothing changed in the values): the clock's total fractional systematic
uncertainty, its frequency stability at one second of averaging, and the clock line's wavelength as the paper prints
it (about 267 nm). value(parameter) gives the number in the unit of the file; reference(parameter) its source.
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

CLOCKS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                      'clocks.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, tuple[float, str, str]]:
    with open(CLOCKS) as f:
        return freeze({r['parameter']: (float(r['value']), r['unit'], r['reference']) for r in csv.DictReader(f)})


def value(parameter: str) -> float:
    """a number of the clock (registry/data/clocks.csv): al27_systematic, al27_stability_1s, al27_wavelength"""
    return _rows()[parameter][0]


def unit(parameter: str) -> str:
    return _rows()[parameter][1]


def reference(parameter: str) -> str:
    return _rows()[parameter][2]
