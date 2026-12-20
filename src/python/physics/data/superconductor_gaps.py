"""The measured energy gaps of superconducting elements (Kittel, Introduction to Solid State Physics, 8th ed., Wiley
2005, ch. 10, Table 3: "Energy gaps in superconductors, at T = 0"), as data.

Read from registry/data/superconductor_gaps.csv (nothing changed in the values; each kept as printed): the gap
E_g(0) = 2 Delta(0) in 1e-4 eV and the ratio E_g(0)/k_B T_c, fourteen elements. The table gives no uncertainties: a
value's precision is its printed digits, so ratio(symbol) gives (ratio, half a unit of its last printed digit).
critical_temperature(symbol) is the T_c the row implies, E_g/(ratio k_B), the eV and k_B through physics.observer.si.
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                    'superconductor_gaps.csv')
GAP_UNIT_EV = 1e-4          # the table's unit of E_g(0), in eV


@lru_cache(maxsize=None)
def table() -> Mapping[str, Mapping[str, str]]:
    with open(DATA) as f:
        return freeze({r['symbol']: r for r in csv.DictReader(f)})


def symbols() -> tuple[str, ...]:
    """the table's elements, in its order"""
    return tuple(table())


def _half_digit(text: str) -> float:
    """half a unit of the last printed digit ('3.80' -> 0.005, '16.' -> 0.5)"""
    decimals = len(text.partition('.')[2])
    return 0.5 * 10.0 ** (-decimals)


def ratio(symbol: str) -> tuple[float, float]:
    """(E_g(0)/k_B T_c, half a unit of its last printed digit)"""
    text = table()[symbol]['ratio_text']
    return float(text), _half_digit(text)


def gap(symbol: str) -> tuple[float, float]:
    """(E_g(0) = 2 Delta(0) in eV, half a unit of its last printed digit in eV)"""
    text = table()[symbol]['gap_text']
    return float(text) * GAP_UNIT_EV, _half_digit(text) * GAP_UNIT_EV


def critical_temperature(symbol: str) -> float:
    """the T_c in kelvin the row implies: E_g(0)/(ratio k_B), the eV and k_B through physics.observer.si (CODATA 2022)"""
    from physics.observer import si
    return si.to_si(gap(symbol)[0], "eV") / (ratio(symbol)[0] * si.value("k_B"))
