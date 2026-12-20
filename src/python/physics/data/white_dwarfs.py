"""Three nearby white dwarfs in visual binaries, as data (run 2748): Sirius B's luminosity, cooling age and atmosphere
(its mass, radius and temperature are in data.hst), 40 Eridani B and Procyon B.

Read from registry/data/white_dwarfs.csv (nothing changed in the values; each row's source and DOI in its reference
column): Bond et al. 2017 (ApJ 840, 70; Sirius B), Bond et al. 2017 (ApJ 848, 16; 40 Eri B, the mass from Mason,
Hartkopf and Miles 2017), Bond et al. 2015 (ApJ 813, 106; Procyon B, the temperature from Provencal et al. 2002).
Pages opened 16 Dec 2026. A cooling age is a model's reading of the measured luminosity (the Montreal tracks), not a
measurement; hydrogen_atmosphere is 1 for a DA spectrum (Balmer lines), 0 for a helium-dominated one.

    white_dwarf(object, parameter)   (value, upper error, lower error); 'mass' (suns), 'radius' (solar radii),
                                     'effective_temperature' (K), 'luminosity' (suns), 'cooling_age' (Myr),
                                     'hydrogen_atmosphere' (1 or 0)
    reference(object, parameter)     the source of a row
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

CSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                   'white_dwarfs.csv')


@lru_cache(maxsize=None)
def _rows() -> Mapping[tuple[str, str], tuple[float, float, float, str, str]]:
    with open(CSV) as f:
        return freeze({(r['object'], r['parameter']): (float(r['value']), float(r['err_plus']), float(r['err_minus']),
                                                       r['unit'], r['reference']) for r in csv.DictReader(f)})


def white_dwarf(obj: str, parameter: str) -> tuple[float, float, float]:
    v, p, m, _, _ = _rows()[(obj, parameter)]
    return v, p, m


def reference(obj: str, parameter: str) -> str:
    return _rows()[(obj, parameter)][4]
