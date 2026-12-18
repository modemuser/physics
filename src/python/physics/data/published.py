"""Published results read at their source, one row each (run 2755, 16 Dec 2026): the targets of the Answers page's
low-hanging experiments (relativity, quantum foundations, cosmology, particles, nucleosynthesis), as data.

Read from registry/data/published.csv (nothing changed in the values). Each row: a value with its errors (or a limit),
its kind ('value', 'upper limit', 'lower limit'), the confidence level where the source states one, the unit, and the
reference: journal, where in the paper, doi, arXiv id, the date read, and where memory had a different number.

    row(key)        Row(value, err_plus, err_minus, kind, cl, unit, reference)
    value(key)      the number
    limit(key)      the number of a row that is a limit (raises if the row is a value)
    keys()          every key
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache
from typing import NamedTuple

from physics.frozen import freeze

PUBLISHED = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                         'published.csv')


class Row(NamedTuple):
    value: float
    err_plus: float | None
    err_minus: float | None
    kind: str
    cl: float | None
    unit: str
    reference: str


def _num(s: str) -> float | None:
    return float(s) if s.strip() else None


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, Row]:
    with open(PUBLISHED) as f:
        return freeze({r['key']: Row(float(r['value']), _num(r['err_plus']), _num(r['err_minus']), r['kind'],
                                     _num(r['cl']), r['unit'], r['reference']) for r in csv.DictReader(f)})


def row(key: str) -> Row:
    return _rows()[key]


def value(key: str) -> float:
    return _rows()[key].value


def limit(key: str) -> float:
    r = _rows()[key]
    if not r.kind.endswith("limit"):
        raise ValueError(f"{key} is a {r.kind}, not a limit")
    return r.value


def keys() -> tuple[str, ...]:
    return tuple(_rows())
