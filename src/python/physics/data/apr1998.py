"""Akmal, Pandharipande and Ravenhall 1998 (PRC 58, 1804): nucleon matter, as data.

Read from registry/data/apr1998.csv (nothing changed in the values): the saturation density (section I), the energy a
nucleon of symmetric matter (Table VI, the corrected A18+dv+UIX* column) and of pure neutron matter (Table VII,
A18+dv+UIX*), and the proton fractions of beta-stable matter stated in section IV A; pages opened 16 Dec 2026.

    value(quantity, n_b)   the number at baryon density n_b (fm^-3)
    densities(quantity)    the densities (fm^-3) at which the file has the quantity
    reference(quantity)    where it is read
"""
from __future__ import annotations

import csv
import os
from functools import lru_cache

APR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                   'apr1998.csv')


@lru_cache(maxsize=None)
def _rows() -> tuple[tuple[str, float, float, str], ...]:
    with open(APR) as f:
        return tuple((r["quantity"], float(r["n_b_fm3"]), float(r["value"]), r["reference"]) for r in csv.DictReader(f))


def value(quantity: str, n_b: float) -> float:
    return next(v for q, n, v, _r in _rows() if q == quantity and abs(n - n_b) < 1e-9)


def densities(quantity: str) -> list[float]:
    return sorted(n for q, n, _v, _r in _rows() if q == quantity)


def reference(quantity: str) -> str:
    return next(r for q, _n, _v, r in _rows() if q == quantity)
