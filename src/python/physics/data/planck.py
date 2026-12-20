"""Planck Collaboration, Planck 2018 results VI (A&A 641, A6, 2020): the cosmological parameters, as data.

The base-LCDM parameters of Table 2 (TT,TE,EE+lowE+lensing+BAO by default, and all six data combinations).

Read from registry/data/planck2018.csv (fetched by registry/data/fetch_cosmology.py; nothing changed in the values).
value(name) gives (value, unit). hubble() is H0 in 1/s, with the megaparsec from the exact au and the parsec's
definition (648000/pi au): unit conversions, not measurements.

The microwave sky's dipole, read from registry/data/cmb_dipole.csv (typed from the papers, run 2711): Planck 2018 I
(A&A 641, A1, Table 2 and Table 3: the dipole amplitude, its direction, the Sun's beta and speed), Planck 2013 XXVII
(A&A 571, A27: the speed from aberration and modulation) and the monopole T0 that Planck uses, from FIRAS (Fixsen 2009,
ApJ 707, 916), each row with its own reference. cmb(name) gives (value, uncertainty, systematic uncertainty, unit).
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.math import units
from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'planck2018.csv')
AU = units.AU_M                              # m, exact (IAU 2012; physics.math.units)


@lru_cache(maxsize=None)
def table() -> Mapping[str, tuple[str, str, str]]:
    with open(DATA) as f:
        return freeze({r['parameter']: (r['value'], r['unit'], r['reference']) for r in csv.DictReader(f)})


def value(name: str) -> tuple[float, str]:
    v, unit, _ = table()[name]
    return float(v), unit


def mpc() -> float:
    """the megaparsec in m, from the parsec's definition (physics.math.units; its pi the half turn)"""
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
def _table2() -> Mapping[tuple[str, str], tuple[float, float, float]]:
    with open(TABLE2) as f:
        return freeze({(r['parameter'], r['data']): (float(r['value']), float(r['err_plus']), float(r['err_minus']))
                       for r in csv.DictReader(f)})


def table2(parameter: str, data: str = BEST) -> tuple[float, float, float]:
    """Planck 2018 VI, Table 2: (value, upper 68 per cent error, lower 68 per cent error) of a base-LCDM parameter
    for one data combination (fetch_planck_table2.py; 27 parameters x 6 combinations)"""
    return _table2()[(parameter, data)]


def table2_parameters(data: str = BEST) -> list[str]:
    """the parameters Table 2 gives for one data combination, in the file's order (27 for each)"""
    return [p for p, d in _table2() if d == data]


def table2_data() -> list[str]:
    return sorted({d for _, d in _table2()})


DIPOLE = os.path.join(os.path.dirname(DATA), 'cmb_dipole.csv')


@lru_cache(maxsize=None)
def _dipole() -> Mapping[str, Mapping[str, str]]:
    with open(DIPOLE) as f:
        return freeze({r['parameter']: r for r in csv.DictReader(f)})


def cmb(name: str) -> tuple[float, float, float, str]:
    """the microwave sky's dipole and monopole (cmb_dipole.csv): (value, uncertainty, systematic uncertainty (0 where
    the source adds it into the first), unit); names: dipole_amplitude, dipole_l, dipole_b, beta_sun, v_sun,
    v_aberration, T0"""
    r = _dipole()[name]
    return float(r['value']), float(r['uncertainty']), float(r['uncertainty_syst'] or 0), r['unit']


def cmb_reference(name: str) -> str:
    return _dipole()[name]['reference']
