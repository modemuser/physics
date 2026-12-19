"""Measured and benchmark spectroscopic constants for H2 and H2+, as data.

Read from registry/data/hydrogen_molecule.csv (values kept as printed):
  - Dissociation energies D_0: Hölsch, Beyer, Salumbides, Eikema, Ubachs, Jungen and Merkt,
    Phys. Rev. Lett. 122, 103002 (2019), arXiv:1902.09471, Table II (and footnote a).
  - Equilibrium bond lengths R_e, harmonic vibrational constants omega_e and anharmonicities
    omega_e_x_e: NIST Chemistry WebBook (ID=C1333740 for H2, ID=C12184906 for H2+), Constants of
    Diatomic Molecules (Huber & Herzberg 1979).
Pages opened 19 Dec 2026.

    entry(species, quantity)        Entry(value, uncertainty, unit, reference)
    value(species, quantity)        the value
    uncertainty(species, quantity)  the uncertainty (or None where the source prints none)
    reference(species, quantity)    the source citation string
    keys()                          every (species, quantity) key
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
    "registry", "data", "hydrogen_molecule.csv",
)


class Entry(NamedTuple):
    value: float
    uncertainty: float | None
    unit: str
    reference: str


def _opt_float(s: str) -> float | None:
    return float(s) if s.strip() else None


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[str, str], Entry]:
    with open(CSV, encoding="utf-8") as f:
        return freeze({
            (r["species"], r["quantity"]): Entry(
                float(r["value"]),
                _opt_float(r["uncertainty"]),
                r["unit"],
                r["reference"],
            )
            for r in csv.DictReader(f)
        })


def entry(species: str, quantity: str) -> Entry:
    return _rows()[(species, quantity)]


def value(species: str, quantity: str) -> float:
    return _rows()[(species, quantity)].value


def uncertainty(species: str, quantity: str) -> float | None:
    return _rows()[(species, quantity)].uncertainty


def reference(species: str, quantity: str) -> str:
    return _rows()[(species, quantity)].reference


def keys() -> tuple[tuple[str, str], ...]:
    return tuple(_rows())
