"""Published nonrelativistic atomic Hartree-Fock total energy limits, as data.

Read from registry/data/hf_limits.csv (values kept as printed):
  - Lehtola, Fully numerical Hartree-Fock and density functional calculations, I. Atoms,
    Int. J. Quantum Chem. 119, e25945 (2019), arXiv:1810.11651, Table 3 (finite-element column).
Source opened 19 Dec 2026.

    entry(atom)      Entry(state, value, uncertainty, unit, reference)
    value(atom)      the total Hartree-Fock energy limit in Ha
    reference(atom)  the source citation string
    keys()           every atom key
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
    "registry", "data", "hf_limits.csv",
)


class Entry(NamedTuple):
    state: str
    value: float
    uncertainty: float | None
    unit: str
    reference: str


def _opt_float(s: str) -> float | None:
    return float(s) if s.strip() else None


@lru_cache(maxsize=None)
def _rows() -> Mapping[str, Entry]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({
            r["atom"]: Entry(
                r["state"],
                float(r["value"]),
                _opt_float(r["uncertainty"]),
                r["unit"],
                r["reference"],
            )
            for r in csv.DictReader(f)
        })


def entry(atom: str) -> Entry:
    return _rows()[atom]


def value(atom: str) -> float:
    return _rows()[atom].value


def reference(atom: str) -> str:
    return _rows()[atom].reference


def keys() -> tuple[str, ...]:
    return tuple(_rows())
