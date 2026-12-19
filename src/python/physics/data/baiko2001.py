"""Published Madelung constants of Coulomb crystals (bcc, fcc, hcp), as data.

Read from registry/data/baiko2001_coulomb_crystal.csv (values kept as printed):
  - Baiko, Potekhin & Yakovlev, Thermodynamic functions of harmonic Coulomb crystals,
    Phys. Rev. E 64, 057402 (2001), arXiv:physics/0109018, Table I.
Source opened 19 Dec 2026.

    entry(lattice)      Entry(value, unit, reference)
    madelung(lattice)   K_M in units of Z^2 e^2 / a
    reference(lattice)  the source citation string
    keys()              every lattice key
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
    "registry", "data", "baiko2001_coulomb_crystal.csv",
)


class Entry(NamedTuple):
    value: float
    unit: str
    reference: str


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, Entry]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({
            r["lattice"]: Entry(
                float(r["madelung_km"]),
                r["unit"],
                r["reference"],
            )
            for r in csv.DictReader(f)
        })


def entry(lattice: str) -> Entry:
    return _rows()[lattice]


def madelung(lattice: str) -> float:
    return _rows()[lattice].value


def reference(lattice: str) -> str:
    return _rows()[lattice].reference


def keys() -> tuple[str, ...]:
    return tuple(_rows())
