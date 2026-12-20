"""NIST Atomic Spectra Database: the measured electron shells, levels and ionization energies, as data.

The electron shells, measured (part 1 of three; parts 2 and 3 are observer.atoms.on_the_net and observer.atoms.targets): the mirror of `nucleus`. Measured tables (NIST), the atom the package can build today, and the targets.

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


# ---------------------------------------------------------------------------------------------------- levels Z = 1 to 36 (run 2746)

# NIST's term in LS coupling: an optional letter that orders terms of one name ('a 5D', "z 7P*"), the multiplicity 2S+1,
# L's letter, a '*' for odd parity. A term in jK or jj coupling ('2[3/2]*', '(3/2,1/2)*') has no LS name and is skipped.
_LS = r"^(?:[a-z]'?\s+)?(\d+)([SPDFGHIKLMNOQ])\*?$"


def ls_term(term: str) -> str | None:
    """'a 5D' -> '5D', '3P*' -> '3P' (the parity's '*' and the ordering letter dropped); None outside LS coupling."""
    import re
    m = re.match(_LS, term.strip())
    return m.group(1) + m.group(2) if m else None


def spectra_z36() -> tuple[str, ...]:
    """The spectra fetched for run 2746: every neutral atom ('Fe I') and singly charged ion ('Fe II'), Z = 1 to 36."""
    sym = {z: s for z, (s, _) in ionization_energies(0).items()}
    return tuple(f"{sym[z]} {r}" for z in range(1, 37) for r in ("I", "II") if not (z == 1 and r == "II"))


def spectrum(z: int, charge: int = 0) -> str:
    """'Fe I' for (26, 0), 'Fe II' for (26, 1)."""
    return f"{ionization_energies(0)[z][0]} {'I' * (charge + 1) if charge < 3 else 'IV'}"


@functools.lru_cache(maxsize=None)
def table(spectrum: str) -> tuple[tuple[str, str, str, Value], ...]:
    """(config, term, J, level cm^-1) of every level below the (first) ionization limit with a level NIST gives, lowest first."""
    top = limit(spectrum).x
    rows = [(r['config'], r['term'], r['J'], r['level']) for r in nist_levels(spectrum)
            if r['config'] != 'Limit' and not math.isnan(r['level'].x) and r['level'].x < top]
    return tuple(sorted(rows, key=lambda r: r[3].x))


def ground(spectrum: str) -> tuple[str, str, str]:
    """(configuration, 2S+1 L, J) of the ground level, as the level table gives it (the term without order letter or parity)."""
    c, t, j, _ = table(spectrum)[0]
    return c, ls_term(t) or t, j


def ground_multiplet(spectrum: str) -> Mapping[str, Value]:
    """{J: level cm^-1} of the ground term's levels (same configuration and term as the ground level), lowest first."""
    c0, t0, _, _ = table(spectrum)[0]
    return types.MappingProxyType({j: v for c, t, j, v in table(spectrum) if c == c0 and t == t0})


def first_excited_by_multiplicity(spectrum: str) -> Mapping[int, tuple[str, str, str, Value]]:
    """{2S+1: (configuration, 2S+1 L, J, level cm^-1)}: for each multiplicity the lowest level below the limit that is not of
    the ground term (the ground term's other J are its fine structure, read by ground_multiplet). LS terms only: a
    multiplicity the electrons' count cannot have is a pair-coupled label and is skipped."""
    c0, t0, _, _ = table(spectrum)[0]
    sym, roman = spectrum.split()
    z = next(z for z, (s, _) in ionization_energies(0).items() if s == sym)
    odd = (z - len(roman) + 1) % 2 if set(roman) == {"I"} else None      # the electrons' count's parity (I, II, III)
    out: dict[int, tuple[str, str, str, Value]] = {}
    for c, t, j, v in table(spectrum):
        name = ls_term(t)
        if name is None or (c == c0 and t == t0):
            continue
        if odd is not None and int(name[:-1]) % 2 == odd:              # 2S+1 even needs an odd count: a pair-coupled
            continue                                                   # label (Se I 4p3(4S*)6f '4F') is no LS term
        out.setdefault(int(name[:-1]), (c, name, j, v))
    return types.MappingProxyType(dict(sorted(out.items())))


def sources() -> Mapping[str, Mapping[str, str]]:
    """{file: {Source URL, Query date, Citation}} of every NIST table in registry/data (nist_sources.csv)."""
    with open(os.path.join(DATA, 'nist_sources.csv'), encoding="utf-8") as fh:
        return types.MappingProxyType({r['File']: types.MappingProxyType(dict(r)) for r in csv.DictReader(fh)})
