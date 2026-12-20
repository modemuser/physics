"""The Particle Data Group's compilation of R = sigma(e+e- -> hadrons) / sigma(e+e- -> mu+mu-), as data.

Read from registry/data/pdg_r_ratio.csv (fetched by registry/data/fetch_r_ratio.py from the PDG's
rpp2022-hadronicrpp_page1001.dat, 1400 points, served on the 2024 edition's page; Workman et al., PTEP 2022, 083C01,
doi:10.1093/ptep/ptac097). Nothing is changed in the values.

    points()           every point as printed: (ecm GeV, R, stat +, stat -, normalisation per cent, code, reference,
                       the point-to-point systematics as printed, the comment)
    inclusive()        the points measured inclusively: all but the PDG's own sum of exclusive channels ('EXCLSUM')
    errors(point)      (statistical, systematic) of a point, both absolute: the statistical the mean of + and -, the
                       systematic the normalisation and every point-to-point systematic added in quadrature

How the systematic columns are read. The file's header names them 'sys(ptp,%)': per cent of R. For the KEDR rows
(code 'ANASHIN 18A') the printed numbers are absolute: at 1841 MeV the file prints 0.16 where KEDR's own Table 13 gives
R = 2.226 +- 0.139 +- 0.158 (arXiv:1610.02827v2, Phys. Lett. B 770, 174 (2017); the reprocessing, Phys. Lett. B 788,
42 (2019)), and their abstract gives a systematic below 2.4 per cent, which as per cent would be a hundred times
smaller. errors() reads them as KEDR prints them (read 15 Dec 2026).
"""
from __future__ import annotations

import csv
import math
import os
from dataclasses import dataclass
from functools import lru_cache

R_RATIO = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                       'pdg_r_ratio.csv')
SUMMED_EXCLUSIVE = 'EXCLSUM'                  # the PDG's sum of exclusive channels, not an inclusive measurement
ABSOLUTE_SYSTEMATICS = ('ANASHIN 18A',)        # codes whose 'sys(ptp,%)' numbers are printed absolute (see above)


@dataclass(frozen=True)
class Point:
    ecm: float                    # centre-of-mass energy, GeV
    R: float
    stat_plus: float
    stat_minus: float
    norm_percent: float
    code: str
    reference: str
    sys_plus: tuple[float, ...]
    sys_minus: tuple[float, ...]
    comment: str


@lru_cache(maxsize=1)
def points() -> tuple[Point, ...]:
    with open(R_RATIO, newline='') as f:
        return tuple(Point(float(r['ecm']), float(r['R']), float(r['stat_plus']), float(r['stat_minus']),
                           float(r['norm_percent']), r['code'], r['reference'],
                           tuple(float(x) for x in r['sys_plus'].split(';')),
                           tuple(float(x) for x in r['sys_minus'].split(';')), r['comment'])
                     for r in csv.DictReader(f))


def inclusive() -> tuple[Point, ...]:
    return tuple(p for p in points() if not p.code.startswith(SUMMED_EXCLUSIVE))


def errors(p: Point) -> tuple[float, float]:
    """(statistical, systematic), absolute"""
    stat = (abs(p.stat_plus) + abs(p.stat_minus)) / 2
    ptp = [max(abs(a), abs(b)) for a, b in zip(p.sys_plus, p.sys_minus)]
    if p.code in ABSOLUTE_SYSTEMATICS:
        sys_abs = math.sqrt(sum(x * x for x in ptp) + (p.norm_percent / 100 * p.R) ** 2)
    else:
        sys_abs = math.sqrt(sum(x * x for x in ptp) + p.norm_percent ** 2) / 100 * p.R
    return stat, sys_abs
