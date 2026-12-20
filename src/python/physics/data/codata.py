"""CODATA (NIST), the 2022 adjustment: the recommended values of the fundamental physical constants, as data.

Read from registry/data/codata_constants.csv (fetched by registry/data/fetch_codata.py; nothing changed in the
values). value(quantity) gives (value, standard uncertainty, unit) under NIST's own name of the quantity.
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'codata_constants.csv')


@lru_cache(maxsize=None)
def table() -> Mapping[str, Mapping[str, str]]:
    with open(DATA) as f:
        return freeze({r['quantity']: r for r in csv.DictReader(f)})


def value(quantity: str) -> tuple[float, float, str]:
    """(value, standard uncertainty, unit) of a CODATA quantity, by NIST's name; an exact value has uncertainty 0"""
    r = table()[quantity]
    return float(r['value']), float(r['uncertainty']), r['unit']


def edition() -> str:
    return next(iter(table().values()))['edition']


def cut_off(quantity: str) -> float:
    """one unit of the last printed digit of an exact value CODATA prints cut off ('5.670 374 419... e-8'), within
    which the printed value meets the exact one; 0 for a value printed whole"""
    text = table()[quantity]['value_text'].replace(' ', '')
    if '...' not in text:
        return 0.0
    mantissa, _, exponent = text.replace('...', '').partition('e')
    decimals = len(mantissa.split('.')[1]) if '.' in mantissa else 0
    return 10.0 ** (int(exponent or 0) - decimals)
