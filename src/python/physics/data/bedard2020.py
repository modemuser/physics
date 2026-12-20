"""The Montreal white-dwarf cooling sequences (Bedard, Bergeron, Brassard and Fontaine 2020, ApJ 901, 93;
doi:10.3847/1538-4357/abafbe), as data (run 2748).

Read from registry/data/bedard2020/seq_<mass>_<layer>.txt, the files of
www.astro.umontreal.ca/~bergeron/CoolingModels (fetched 16 Dec 2026, nothing changed): carbon-oxygen cores (half
and half by mass, log C/* = log O/* = -0.305), a helium layer q_He = 1e-2 and a hydrogen layer q_H = 1e-4 ('thick',
the pure-hydrogen atmospheres) or 1e-10 ('thin', the pure-helium atmospheres). A published theory table: its numbers
are the state of the art's models, targets for the package's white dwarfs, not measurements.

    sequence(mass, layer)   a mapping of arrays along the cooling (hot to cold): 'Teff' (K), 'logg' (cgs), 'R' (m),
                            'age' (yr), 'L' (W), 'Tc' (K), 'Pc' (Pa), 'rhoc' (kg/m^3), 'crystallized' (mass share),
                            'L_nu' (W)
    masses(layer)           the masses (suns) whose sequences are on file
    at_teff(mass, layer, Teff, key)   the column interpolated (log-linear in Teff) at one effective temperature
"""
from __future__ import annotations

import glob
import math
import os
from collections.abc import Mapping
from functools import lru_cache

import numpy as np

from physics.frozen import freeze

DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'bedard2020')
REFERENCE = ("Bedard, Bergeron, Brassard and Fontaine, ApJ 901, 93 (2020), doi:10.3847/1538-4357/abafbe; the cooling "
             "sequences of www.astro.umontreal.ca/~bergeron/CoolingModels")


def _path(mass: float, layer: str) -> str:
    return os.path.join(DIR, f"seq_{round(mass * 100):03d}_{layer}.txt")


@lru_cache(maxsize=None)
def sequence(mass: float, layer: str = "thick") -> Mapping[str, np.ndarray]:
    with open(_path(mass, layer)) as f:
        lines = [x for x in f.read().splitlines() if x.strip() and not x.lstrip().startswith(("=", "#", "Log", "Lnu"))]
    nums = [[float(v) for v in x.split()] for x in lines]
    rows = [nums[i] + nums[i + 1] + nums[i + 2] for i in range(0, len(nums) - 2, 3)]
    a = np.array(rows)
    cgs = {"R": 1e-2, "L": 1e-7, "L_nu": 1e-7}
    out = {"Teff": a[:, 1], "logg": a[:, 2], "R": a[:, 3] * cgs["R"], "age": a[:, 4], "L": a[:, 5] * cgs["L"],
           "Tc": 10 ** a[:, 6], "Pc": 10 ** a[:, 7] * 0.1, "rhoc": 10 ** a[:, 8] * 1e3, "crystallized": a[:, 9],
           "L_nu": a[:, 11] * cgs["L_nu"], "logH": a[:, 12], "logHe": a[:, 13]}
    return freeze(out)


def masses(layer: str = "thick") -> tuple[float, ...]:
    files = glob.glob(os.path.join(DIR, f"seq_*_{layer}.txt"))
    return tuple(sorted(int(os.path.basename(f).split("_")[1]) / 100 for f in files))


def at_teff(mass: float, layer: str, Teff: float, key: str) -> float:
    s = sequence(mass, layer)
    lt = np.log(s["Teff"][::-1])                    # rising
    y = s[key][::-1]
    if not lt[0] <= math.log(Teff) <= lt[-1]:
        raise ValueError(f"Teff {Teff} outside the sequence")
    return float(np.interp(math.log(Teff), lt, y))
