"""Published quark masses at one scale, and their ratios from the lattice, as data.

Read from registry/data/quark_masses_one_scale.csv (values and errors as printed):
  - Huang & Zhou, Precise values of running quark and lepton masses in the Standard Model, Phys. Rev. D 103, 016010 (2021),
    arXiv:2009.04851, Table 2: the six at the Z's mass in the full Standard Model.
  - Bazavov et al. (Fermilab Lattice, MILC, TUMQCD), Phys. Rev. D 98, 054517 (2018), arXiv:1802.04248, abstract: u, d, s at
    2 GeV and the ratios c/s, b/s, b/c.
Sources opened 23 Dec 2026.

    entry(key)          Entry(value, error, unit, reference)
    ratio(name)         (value, error) of "s/d", "b/s", "c/u" or "t/c", like with like
    keys()              every key
"""
from __future__ import annotations

import csv
import math
import os
from collections.abc import Mapping
from functools import lru_cache
from typing import NamedTuple

from physics.frozen import freeze

CSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "registry", "data",
                   "quark_masses_one_scale.csv")


class Entry(NamedTuple):
    value: float
    error: float
    unit: str
    reference: str


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, Entry]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({r["key"]: Entry(float(r["value"]), float(r["error"]), r["unit"], r["reference"])
                       for r in csv.DictReader(f)})


def keys() -> tuple[str, ...]:
    return tuple(_rows())


def entry(key: str) -> Entry:
    return _rows()[key]


# over, under: the light quarks at 2 GeV and the lattice's own ratios; the top through the bottom, both at the Z's mass
PARTS = {"s/d": (("s at 2 GeV",), ("d at 2 GeV",)), "b/s": (("b/s",), ()),
         "c/u": (("c/s", "s at 2 GeV"), ("u at 2 GeV",)), "t/c": (("t", "b/c"), ("b",))}


def ratio(name: str) -> tuple[float, float]:
    """value and error, the parts' errors in quadrature"""
    over, under = PARTS[name]
    value = math.prod(entry(k).value for k in over) / math.prod(entry(k).value for k in under)
    return value, value * math.hypot(*(entry(k).error / entry(k).value for k in (*over, *under)))
