"""Fields, Olive, Yeh, Young (JCAP 03 (2020) 010, arXiv:1912.01132, doi:10.1088/1475-7516/2020/03/010): BBN constraints.

Read from registry/data/fields2020_bbn.csv (nothing changed in the values; source and DOI in reference column).
    bbn(quantity)        (value, upper error, lower error)
    reference(quantity)  the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

BBN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'fields2020_bbn.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, tuple[float, float, float, str, str]]:
    with open(BBN) as f:
        return freeze({r['quantity']: (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'], r['reference'])
                       for r in csv.DictReader(f)})


def bbn(quantity: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[quantity]
    return v, p, m


def reference(quantity: str) -> str:
    return _rows()[quantity][4]
