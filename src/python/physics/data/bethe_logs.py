"""Published nonrelativistic hydrogenic Bethe logarithms ln k_0(n, l), as data.

Read from registry/data/bethe_logs.csv (values kept as printed):
  - Jentschura & Mohr, Phys. Rev. A 72, 012110 (2005), arXiv:quant-ph/0504002 (tex.full.num, 9 sig figs).
  - CODATA 2022, Rev. Mod. Phys. 97, 025002 (2025), arXiv:2409.03787, Table V (for s levels and 2p).
Pages opened 19 Dec 2026.

    entry(n, l)      Entry(value, unit, reference)
    value(n, l)      ln k_0(n, l)
    reference(n, l)  the source citation string
    keys()           every (n, l) key
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache
from typing import NamedTuple

from physics.frozen import freeze

CSV = os.path.join(
    os.path.dirname(os.path.abspath(__file__)),
    "..", "..", "..", "..",
    "registry", "data", "bethe_logs.csv",
)


class Entry(NamedTuple):
    value: float
    unit: str
    reference: str


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[int, int], Entry]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({
            (int(r["n"]), int(r["l"])): Entry(
                float(r["value"]),
                r["unit"],
                r["reference"],
            )
            for r in csv.DictReader(f)
        })


def entry(n: int, l: int) -> Entry:
    return _rows()[(n, l)]


def value(n: int, l: int) -> float:
    return _rows()[(n, l)].value


def reference(n: int, l: int) -> str:
    return _rows()[(n, l)].reference


def keys() -> tuple[tuple[int, int], ...]:
    return tuple(_rows())
