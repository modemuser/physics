"""Baym, Pethick and Sutherland 1971 (ApJ 170, 299): the ground state of matter at high densities, as data.

Read from registry/data/bps1971.csv (nothing changed in the values): what the abstract and first page state (the
later pages are behind a human check at ADS; their table, recomputed with the same masses, is data.ruester2006's
Table II); page opened 16 Dec 2026.

    value(quantity)       the number (neutron drip density, first takeover density, in g/cm^3)
    text(quantity)        the text value (first nucleus, second nucleus: 'Fe-56', 'Ni-62')
    reference(quantity)   where it is read
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

BPS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                   'bps1971.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, Mapping[str, str]]:
    with open(BPS) as f:
        return freeze({r["quantity"]: r for r in csv.DictReader(f)})


def value(quantity: str) -> float:
    return float(_rows()[quantity]["value"])


def text(quantity: str) -> str:
    return _rows()[quantity]["value"]


def reference(quantity: str) -> str:
    return _rows()[quantity]["reference"]
