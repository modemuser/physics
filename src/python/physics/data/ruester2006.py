"""The outer crust of cold non-accreting neutron stars: the published sequences of equilibrium nuclei, as data.

Read from registry/data/ruester2006.csv and ruester2006_lattice.csv (nothing changed in the values): Ruester, Hempel and
Schaffner-Bielich 2006 (PRC 73, 035804; arXiv:astro-ph/0509325), Table II (Baym, Pethick and Sutherland 1971
recomputed with the Myers-Swiatecki masses BPS used) and Table VII (the measured masses of the atomic mass table 2003
first, the Skyrme model BSk8 beyond), and eq. (4), the bcc lattice's energy coefficient; pages opened 16 Dec 2026.
Each row's mu_e, rho, P and n_b are at the top of its layer (where the next nucleus takes over); the last row is at
the neutron drip.

    sequence(table)          [(Z, N)] in order of rising pressure ('II' or 'VII')
    rows(table)              [dict] with Z, N, element, mu (MeV), mu_e (MeV), rho_max (g/cm^3), P (dyn/cm^2),
                             n_b (cm^-3), measured (True, False or None where the table does not say)
    lattice_coefficient()    the bcc lattice energy coefficient of eq. (4), in units of Z^2 e^2 / (4 pi eps0 a),
                             a the cubic lattice constant (n_N a^3 = 2)
    reference(table)         the source of a table
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache
from typing import Any

from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data')


@lru_cache(maxsize=None)
def _rows() -> tuple[Mapping[str, Any], ...]:
    out = []
    with open(os.path.join(DATA, 'ruester2006.csv')) as f:
        for r in csv.DictReader(f):
            out.append({"table": r["table"], "order": int(r["order"]), "element": r["element"], "Z": int(r["Z"]),
                        "N": int(r["N"]), "mu": float(r["mu_MeV"]), "mu_e": float(r["mu_e_MeV"]),
                        "rho_max": float(r["rho_max_g_cm3"]), "P": float(r["P_dyn_cm2"]), "n_b": float(r["n_b_cm3"]),
                        "measured": {"Y": True, "N": False}.get(r["measured_mass"].strip()),
                        "reference": r["reference"]})
    return freeze(out)


def rows(table: str) -> list[Mapping[str, Any]]:
    return sorted((r for r in _rows() if r["table"] == table), key=lambda r: r["order"])


def sequence(table: str) -> list[tuple[int, int]]:
    return [(r["Z"], r["N"]) for r in rows(table)]


def reference(table: str) -> str:
    return rows(table)[0]["reference"]


@lru_cache(maxsize=1)
def lattice_coefficient() -> float:
    with open(os.path.join(DATA, 'ruester2006_lattice.csv')) as f:
        return float(next(csv.DictReader(f))["value"])
