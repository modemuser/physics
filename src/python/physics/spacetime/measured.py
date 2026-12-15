"""Measured cosmological parameters: Planck 2018 (Paper VI, Table 2, TT,TE,EE+lowE+lensing+BAO), as data.

Read from registry/data/planck2018.csv (fetched by registry/data/fetch_cosmology.py; nothing changed in the values).
value(name) gives (value, unit). hubble() is H0 in 1/s, with the megaparsec from the exact au and the parsec's
definition (648000/pi au): unit conversions, not measurements.
"""
from __future__ import annotations

import csv
import os
from functools import lru_cache

from physics import units

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'planck2018.csv')
AU = units.AU_M                              # m, exact (IAU 2012; physics.units)


@lru_cache(maxsize=None)
def table() -> dict[str, tuple[str, str, str]]:
    with open(DATA) as f:
        return {r['parameter']: (r['value'], r['unit'], r['reference']) for r in csv.DictReader(f)}


def value(name: str) -> tuple[float, str]:
    v, unit, _ = table()[name]
    return float(v), unit


def mpc() -> float:
    """the megaparsec in m, from the parsec's definition (physics.units; its pi the half turn)"""
    return units.mpc_m()


def reference() -> str:
    return next(iter(table().values()))[2]


def hubble() -> float:
    """H0 in 1/s"""
    h, unit = value('H0')
    assert unit == 'km / (Mpc s)'
    return h * 1000 / mpc()


TABLE2 = os.path.join(os.path.dirname(DATA), 'planck2018_table2.csv')
BEST = 'TT,TE,EE+lowE+lensing+BAO'


@lru_cache(maxsize=None)
def _table2() -> dict[tuple[str, str], tuple[float, float, float]]:
    with open(TABLE2) as f:
        return {(r['parameter'], r['data']): (float(r['value']), float(r['err_plus']), float(r['err_minus']))
                for r in csv.DictReader(f)}


def table2(parameter: str, data: str = BEST) -> tuple[float, float, float]:
    """Planck 2018 VI, Table 2: (value, upper 68 per cent error, lower 68 per cent error) of a base-LCDM parameter
    for one data combination (fetch_planck_table2.py; 27 parameters x 6 combinations)"""
    return _table2()[(parameter, data)]


def table2_parameters(data: str = BEST) -> list[str]:
    """the parameters Table 2 gives for one data combination, in the file's order (27 for each)"""
    return [p for p, d in _table2() if d == data]


def table2_data() -> list[str]:
    return sorted({d for _, d in _table2()})


GW = os.path.join(os.path.dirname(DATA), 'gw_remnants.csv')


@lru_cache(maxsize=None)
def _gw() -> dict[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(GW) as f:
        return {(r['event'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'],
                                               r['reference']) for r in csv.DictReader(f)}


def gw(event: str, parameter: str) -> tuple[float, float, float]:
    """A published gravitational-wave number (registry/data/gw_remnants.csv): (value, upper error, lower error);
    GWTC-1 remnants (90 per cent intervals), Abedi et al.'s echo delay, the IAU nominal GM of the sun"""
    v, p, m, _, _ = _gw()[(event, parameter)]
    return v, p, m


def gw_reference(event: str, parameter: str) -> str:
    return _gw()[(event, parameter)][4]


FRAME_DRAGGING = os.path.join(os.path.dirname(DATA), 'frame_dragging.csv')


@lru_cache(maxsize=None)
def _fd() -> dict[str, tuple[float, float, float, str, str]]:
    with open(FRAME_DRAGGING) as f:
        return {r['parameter']: (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'],
                                 r['reference']) for r in csv.DictReader(f)}


def frame_dragging(parameter: str) -> tuple[float, float, float]:
    """A number for the frame-dragging target (registry/data/frame_dragging.csv): Gravity Probe B's drift and orbit,
    the Earth's spin; (value, upper error, lower error)"""
    v, p, m, _, _ = _fd()[parameter]
    return v, p, m
