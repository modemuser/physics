"""NIST Atomic Spectra Database: the measured electron shells, levels and ionization energies, as data.

The electron shells, measured (part 1 of three; parts 2 and 3 are atoms.on_the_net and atoms.targets): the mirror of `nucleus`. Measured tables (NIST), the atom the package can build today, and the targets.

Three parts, kept apart so that nothing measured leaks into what is computed:

1. The measured shells (NIST Atomic Spectra Database, `registry/data/nist_*.csv`, fetched by `registry/data/fetch_nist_atoms.py`):
   the levels of hydrogen, deuterium and hydrogen-like helium, and every ionization energy of every element and ion, each with
   NIST's uncertainty. A value NIST marks as theoretical or derived (in brackets or parentheses) has `measured=False`.
2. The atom on the net (run 1933, CRY-1569): a light walker with the walk's own dispersion, cos(omega) = cos(m) cos(phi), bound to
   a fixed heavy site by -g K(r), K the net's own Green function (-> 1/(pi r), CRY-1204). PUT IN: the attraction and its strength
   g (it stands for alpha), the heavy site, the mass angle m. What the net gives: the shells' multiplicities and the ladder's shape.
3. The targets: dimensionless measured numbers, each with its error bar, that the structure must reach (`TARGETS`). Today none is
   reached: no target has a prediction, and the tests say so.

The modem's way back (`screen.split`, `screen.lift`: a machine point is its spacetime point m, its phase s on the screen and its
class c) is where the attraction and g must come from; until they do, part 2 is a put-in.
"""
from __future__ import annotations

import csv
import functools
import math
import os
import types
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any


from physics import config

BORROWED_LAWS: tuple[str, ...] = ()

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'registry', 'data'))



# ---------------------------------------------------------------------------------------------------- 1. the measured shells

@dataclass(frozen=True)
class Value:
    x: float          # the value
    s: float          # its standard uncertainty (NaN where NIST gives none)
    measured: bool    # False where NIST brackets it as theoretical or derived

    def pull(self, y: float) -> float:
        """(y - x) / s: how many standard deviations y lies from the measurement."""
        return (y - self.x) / self.s


def _f(t: str) -> float:
    try:
        return float(t)
    except ValueError:
        return float('nan')


def nist_levels(spectrum: str = 'H I') -> list[dict[str, Any]]:
    """Rows of nist_levels_<spectrum>.csv: config, term, J, level (cm^-1, a Value); the ionization limit has config 'Limit'."""
    path = os.path.join(DATA, 'nist_levels_' + spectrum.replace(' ', '_') + '.csv')
    out: list[dict[str, Any]] = []
    with open(path, encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            conf = 'Limit' if r['Term'] == 'Limit' else r['Configuration']  # many-electron spectra name the limit by the ion left behind
            v = Value(_f(r['Level (cm-1)']), _f(r['Uncertainty (cm-1)']), r['Prefix'] == '' and r['Suffix'] == '')
            out.append(dict(config=conf, term=r['Term'], J=r['J'], level=v))
    return out


def limit(spectrum: str = 'H I') -> Value:
    """The ionization limit above the ground level, cm^-1."""
    return next(r['level'] for r in nist_levels(spectrum) if r['config'] == 'Limit')


def shell(spectrum: str, n: int) -> Value:
    """The level of shell n as NIST gives it (its row with configuration 'n', over all l and J), cm^-1. n = 1: the ground."""
    if n == 1:
        return Value(0.0, 0.0, True)
    return next(r['level'] for r in nist_levels(spectrum) if r['config'] == str(n))


def binding(spectrum: str, n: int) -> Value:
    """B_n = limit - level of shell n, cm^-1, errors added in quadrature."""
    a, b = limit(spectrum), shell(spectrum, n)
    return Value(a.x - b.x, math.hypot(a.s, b.s), a.measured and b.measured)


def level(spectrum: str, config: str, J: str) -> Value:
    val: Value = next(r['level'] for r in nist_levels(spectrum) if r['config'] == config and r['J'] == J)
    return val


@functools.lru_cache(maxsize=None)
def ionization_energies(charge: int = 0) -> Mapping[int, tuple[str, Value]]:
    """{Z: (symbol, ionization energy in eV as a Value)} for the ions of the given charge (0: the neutral atoms)."""
    out: dict[int, tuple[str, Value]] = {}
    with open(os.path.join(DATA, 'nist_ionization_energies.csv'), encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            if not r['Sp. Name'] or not r['At. num'].isdigit() or int(r['Ion Charge'].replace('+', '') or 0) != charge:
                continue
            v = Value(_f(r['Ionization Energy (b) (eV)']), _f(r['Uncertainty (c) (eV)']), r['Prefix'] == '' and r['Suffix'] == '')
            out[int(r['At. num'])] = (r['Sp. Name'].split()[0], v)
    return types.MappingProxyType(out)


def closed_shells(drop: float | None = None) -> list[int]:
    """The Z after which the first ionization energy falls by more than `drop` of itself: where a shell closes, read from data."""
    if drop is None:
        drop = float(config.get("shell_drop"))
    ie = ionization_energies(0)
    return [z for z in sorted(ie) if z + 1 in ie and ie[z + 1][1].x < (1 - drop) * ie[z][1].x]


def ground_level(z: int) -> tuple[str, str]:
    """(term 2S+1 L, J) of the neutral atom's ground level as NIST's Ground Level column gives it: '3P0' -> ('3P', '0'),
    '4S*<3/2>' -> ('4S', '3/2') (the odd parity's '*' dropped)."""
    import re
    with open(os.path.join(DATA, 'nist_ionization_energies.csv'), encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            if r['At. num'] == str(z) and r['Ion Charge'].strip() in ('0', ''):
                m = re.match(r"(\d+)([A-Z])\*?(?:<(.+)>|(\d+))$", r['Ground Level'].strip())
                if not m:
                    raise ValueError(f"Z = {z}: ground level {r['Ground Level']!r} is not in LS coupling")
                return m.group(1) + m.group(2), m.group(3) or m.group(4)
    raise KeyError(z)
