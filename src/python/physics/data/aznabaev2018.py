"""Helium's nonrelativistic energy levels (Aznabaev, Bekbaev and Korobov 2018, arXiv:1810.11288), as data.

Read from registry/data/aznabaev2018_helium.csv (the values as Table II prints them, the largest basis given; nothing
changed): the eigenvalues of H = sum_i (-(1/2) nabla_i^2 - 2/r_i) + 1/r_12, an infinitely heavy nucleus, no relativity,
in Hartree units. Published, computed; not measured. The ground state agrees with Drake et al. 2002, Korobov 2002,
Schwartz 2006 and Nakashima and Nakatsuji 2007 to every digit those give (the paper's Table III); Pekeris 1959 was the
first to -2.90372. Pages opened 16 Dec 2026.

    energy(state)       the eigenvalue in E_h: '1 1S' (the ground), '2 1S', '2 3S', '2 1P', '2 3P'
    reference(state)    the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

CSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                   'aznabaev2018_helium.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, tuple[float, str]]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({r['state']: (float(r['energy_hartree']), r['reference']) for r in csv.DictReader(f)})


def energy(state: str) -> float:
    return _rows()[state][0]


def reference(state: str) -> str:
    return _rows()[state][1]
