"""The measured nuclei: the binding of every nuclide's ground state (IAEA, `registry/data/iaea_ground_states.csv`).

    ground_states()   {(Z, N): measured binding in MeV}; the file gives keV a nucleon, taken to 1 keV a nucleon. Only
                      measured bindings: the evaluators' estimates (column me_systematics) are left out, and so are Z or
                      N below 2.
"""
from __future__ import annotations

import csv
import os
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'registry', 'data'))


@lru_cache(maxsize=1)
def ground_states() -> dict[tuple[int, int], float]:
    """{(Z, N): measured binding in MeV}."""
    out: dict[tuple[int, int], float] = {}
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            try:
                Z, N = int(r['z']), int(r['n'])
            except ValueError:
                continue
            if Z < 2 or N < 2 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
                continue
            out[(Z, N)] = round(float(r['binding']) / 1000, 3) * (Z + N)
    return out


@lru_cache(maxsize=None)
def binding(Z: int, N: int) -> float:
    """The measured binding of nuclide (Z, N) in MeV, unrounded, for every nuclide the IAEA gives a measured value
    (the deuteron and the light ones included; ground_states() leaves Z or N below 2 out and rounds)."""
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            if r['z'] == str(Z) and r['n'] == str(N):
                if not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
                    break
                return float(r['binding']) / 1000 * (Z + N)
    raise KeyError((Z, N))
