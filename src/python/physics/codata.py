"""CODATA's recommended values of the fundamental constants (NIST, the 2022 adjustment), as measured data.

Read from registry/data/codata_constants.csv (fetched by registry/data/fetch_codata.py; nothing changed in the
values). value(quantity) gives (value, standard uncertainty, unit) under NIST's own name of the quantity.
"""
from __future__ import annotations

import csv
import os
from functools import lru_cache

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'registry', 'data', 'codata_constants.csv')


@lru_cache(maxsize=None)
def table() -> dict[str, dict[str, str]]:
    with open(DATA) as f:
        return {r['quantity']: r for r in csv.DictReader(f)}


def value(quantity: str) -> tuple[float, float, str]:
    """(value, standard uncertainty, unit) of a CODATA quantity, by NIST's name; an exact value has uncertainty 0"""
    r = table()[quantity]
    return float(r['value']), float(r['uncertainty']), r['unit']


def edition() -> str:
    return next(iter(table().values()))['edition']
