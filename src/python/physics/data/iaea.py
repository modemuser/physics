"""IAEA Nuclear Data Section, LiveChart (ENSDF, AME/NUBASE): the measured nuclei, ground states and levels, as data.

The binding of every nuclide's ground state (`registry/data/iaea_ground_states.csv`).

    ground_states()   {(Z, N): measured binding in MeV}; the file gives keV a nucleon, taken to 1 keV a nucleon. Only
                      measured bindings: the evaluators' estimates (column me_systematics) are left out, and so are Z or
                      N below 2.
    binding(Z, N)     the measured binding in MeV, unrounded, the light nuclides included.
    bindings()        {(Z, N): (binding, its uncertainty)} in MeV for every measured nuclide of two nucleons or more.
    ground_spins()    {(Z, N): (J-pi text, J, parity, firm)} of every ground state the file gives a J-pi for.
    alpha_energies()  {(Z, N): (Q_alpha, its uncertainty)} in MeV, the file's qa column, every nuclide it gives one for.
    beta_energies()   {(Z, N): (Q_beta-, its uncertainty)} in MeV, the file's qbm column.
    capture_energies() {(Z, N): (Q_EC, its uncertainty)} in MeV, the file's qec column (capture and beta-plus).
    half_lives()      {(Z, N): (half-life in s, first decay mode, its branch)} of every ground state not stable.
    symbols()         {Z: the element's symbol}.
    element_z(symbol) Z of the element with that symbol in the file ('Po' -> its Z).
    charge_radii()    {(Z, N): (rms charge radius, its uncertainty)} in fm, the file's radius column.
    observed()        {(Z, N): (first decay mode, year of discovery)} for every nuclide the file gives a discovery
                      year: the nuclides seen. The first decay mode is the file's decay_1 ('STABLE' for a stable one);
                      N, 2N, P, 2P mean the ground state is unbound and goes by emitting nucleons.
    PARTICLE_EMISSION the decay modes of an unbound ground state.

The measured levels (IAEA adopted levels, `registry/data/iaea_levels.csv`; run 2572):

    levels(Z, N)                      [Level(energy MeV, J, parity, order, firm, jp)] in rising energy
    first_level(Z, N, J, parity)      the lowest level whose J-pi is that one candidate (tentative ones count unless
                                      firm=True); None if there is none
    parse_jp(text)                    (J, parity, firm) from the file's J-pi text

How the file's J-pi is read: "2+" is firm; "(2+)" and "(2)+" are tentative and keep J = 2 and parity +; a list of
candidates ("2+ 3+", "(1 2)+", "3/2- (9/2-)", "2-&4-") has J = None and keeps the parity only when every candidate
has the same one; "+" alone has J = None; "1" alone has parity None; "GE 9/2", "(3/2 TO 7/2)" and blanks have neither.
Levels with an energy_shift (energies above an unknown level, "+X") are left out: theirs is not an excitation energy.
"""
from __future__ import annotations

import csv
import os
import re
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple

from physics.frozen import freeze

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'registry', 'data'))


@lru_cache(maxsize=1)
def ground_states() -> Mapping[tuple[int, int], float]:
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
    return freeze(out)


@lru_cache(maxsize=1)
def _first_rows() -> Mapping[tuple[str, str], Mapping[str, str]]:
    """the file read once: the first row for each (z, n) as the file writes them (a miss in binding used to read the
    whole file again, since lru_cache keeps no KeyError)"""
    out: dict[tuple[str, str], dict[str, str]] = {}
    with open(os.path.join(DATA, 'iaea_ground_states.csv')) as f_in:
        for r in csv.DictReader(f_in):
            out.setdefault((r['z'], r['n']), r)
    return freeze(out)


@lru_cache(maxsize=None)
def binding(Z: int, N: int) -> float:
    """The measured binding of nuclide (Z, N) in MeV, unrounded, for every nuclide the IAEA gives a measured value
    (the deuteron and the light ones included; ground_states() leaves Z or N below 2 out and rounds)."""
    r = _first_rows().get((str(Z), str(N)))
    if r is None or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
        raise KeyError((Z, N))
    return float(r['binding']) / 1000 * (Z + N)


@lru_cache(maxsize=1)
def bindings() -> Mapping[tuple[int, int], tuple[float, float]]:
    """{(Z, N): (binding, its standard uncertainty) in MeV} for every nuclide of two nucleons or more that the IAEA
    gives a measured binding: binding(Z, N) unrounded (the light ones with Z or N below 2 included), and the file's
    unc_ba (keV a nucleon) times A. The evaluators' estimates (me_systematics) are left out, as in ground_states(),
    which is the part with Z and N of two or more, rounded."""
    out: dict[tuple[int, int], tuple[float, float]] = {}
    for (z, n), r in _first_rows().items():
        try:
            Z, N = int(z), int(n)
        except ValueError:
            continue
        if Z + N < 2 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
            continue
        out[(Z, N)] = (binding(Z, N), float(r['unc_ba']) / 1000 * (Z + N))
    return freeze(out)


@lru_cache(maxsize=1)
def ground_spins() -> Mapping[tuple[int, int], tuple[str, Fraction | None, int | None, bool]]:
    """{(Z, N): (the file's J-pi text, J, parity, firm)} of the ground state of every nuclide whose J-pi the IAEA's
    ground-state file gives (column jp), read by parse_jp; nuclides with or without a measured binding."""
    out: dict[tuple[int, int], tuple[str, Fraction | None, int | None, bool]] = {}
    for (z, n), r in _first_rows().items():
        try:
            Z, N = int(z), int(n)
        except ValueError:
            continue
        if r['jp'].strip():
            out[(Z, N)] = (r['jp'].strip(), *parse_jp(r['jp']))
    return freeze(out)


PARTICLE_EMISSION: frozenset[str] = frozenset({'N', '2N', 'P', '2P'})


def _nuclides() -> list[tuple[int, int, Mapping[str, str]]]:
    out = []
    for (z, n), r in _first_rows().items():
        try:
            out.append((int(z), int(n), r))
        except ValueError:
            continue
    return out


@lru_cache(maxsize=1)
def alpha_energies() -> Mapping[tuple[int, int], tuple[float, float]]:
    """{(Z, N): (Q_alpha, its uncertainty)} in MeV: the file's qa and unc_qa (keV), every nuclide with a qa."""
    return freeze({(Z, N): (float(r['qa']) / 1000, float(r['unc_qa'] or 'nan') / 1000)
                   for Z, N, r in _nuclides() if r['qa'].strip()})


@lru_cache(maxsize=1)
def beta_energies() -> Mapping[tuple[int, int], tuple[float, float]]:
    """{(Z, N): (Q_beta-, its uncertainty)} in MeV: the file's qbm and unc_qb (keV), every nuclide with a qbm."""
    return freeze({(Z, N): (float(r['qbm']) / 1000, float(r['unc_qb'] or 'nan') / 1000)
                   for Z, N, r in _nuclides() if r['qbm'].strip()})


@lru_cache(maxsize=1)
def capture_energies() -> Mapping[tuple[int, int], tuple[float, float]]:
    """{(Z, N): (Q_EC, its uncertainty)} in MeV: the file's qec and unc_qec (keV), every nuclide with a qec (electron
    capture and beta-plus share it: beta-plus is open above 2 m_e)."""
    return freeze({(Z, N): (float(r['qec']) / 1000, float(r['unc_qec'] or 'nan') / 1000)
                   for Z, N, r in _nuclides() if r['qec'].strip()})


@lru_cache(maxsize=1)
def half_lives() -> Mapping[tuple[int, int], tuple[float, str, float]]:
    """{(Z, N): (half-life in s, first decay mode, its branch as a share)} of every ground state the file gives a
    half-life in seconds (column half_life_sec; a stable one is left out). A branch the file leaves blank, or gives as
    a bound, is read as one."""
    out = {}
    for Z, N, r in _nuclides():
        t = r['half_life_sec'].strip()
        if not t or r['half_life'].strip().upper() == 'STABLE':
            continue
        try:
            sec = float(t)
            share = float(r['decay_1_%']) / 100
        except ValueError:
            share = 1.0
            try:
                sec = float(t)
            except ValueError:
                continue
        out[(Z, N)] = (sec, r['decay_1'].strip(), share if 0 < share <= 1 else 1.0)
    return freeze(out)


@lru_cache(maxsize=1)
def symbols() -> Mapping[int, str]:
    """{Z: the element's symbol} as the file writes it."""
    return freeze({Z: r['symbol'].strip() for Z, _N, r in _nuclides() if r['symbol'].strip()})


def element_z(symbol: str) -> int:
    """Z of the element whose symbol the file gives."""
    return next(Z for Z, _N, r in _nuclides() if r['symbol'].strip() == symbol)


@lru_cache(maxsize=1)
def charge_radii() -> Mapping[tuple[int, int], tuple[float, float]]:
    """{(Z, N): (rms charge radius, its uncertainty)} in fm: the file's radius and unc_r."""
    return freeze({(Z, N): (float(r['radius']), float(r['unc_r'] or 'nan')) for Z, N, r in _nuclides() if r['radius'].strip()})


@lru_cache(maxsize=1)
def observed() -> Mapping[tuple[int, int], tuple[str, int]]:
    """{(Z, N): (first decay mode, year of discovery)} for every nuclide the file gives a discovery year; a stable
    one has the mode 'STABLE', one whose mode the file leaves blank ''."""
    out = {}
    for Z, N, r in _nuclides():
        year = r['discovery'].strip()
        if not year.isdigit():
            continue
        mode = 'STABLE' if r['half_life'].strip().upper() == 'STABLE' else r['decay_1'].strip()
        out[(Z, N)] = (mode, int(year))
    return freeze(out)


# ---------------------------------------------------------------- the measured levels

class Level(NamedTuple):
    energy: float                 # MeV above the ground state
    J: Fraction | None            # None when the file gives no single J
    parity: int | None            # +1, -1, or None
    order: int | None             # the evaluators' count among levels of the same J-pi (jp_order)
    firm: bool                    # a single candidate with no brackets
    jp: str                       # the file's text


_TOKEN = re.compile(r'^(\d+(?:/2)?)?([+-])?$')


def parse_jp(text: str) -> tuple[Fraction | None, int | None, bool]:
    """(J, parity, firm) from the file's J-pi text, as the module's docstring says."""
    s = text.strip()
    if not s or any(w in s.upper() for w in ('GE', 'TO', 'LE', '<', '>')):
        return None, None, False
    tentative = any(c in s for c in '()[]')
    s = re.sub(r'\(([+-])\)', r'\1', s)                        # "1/2(+)": a tentative parity on a firm J
    group = re.fullmatch(r'\(([^()]*)\)([+-])', s)            # "(2)+", "(1 2)+": the parity is outside the bracket
    if group:
        tokens = [t if t.endswith(('+', '-')) else t + group.group(2) for t in re.split(r'[\s,&]+', group.group(1)) if t]
    else:
        tokens = [t for t in re.split(r'[\s,&]+', re.sub(r'[()\[\]]', ' ', s)) if t]
    cands = []
    for t in tokens:
        m = _TOKEN.match(t)
        if not m or not (m.group(1) or m.group(2)):
            return None, None, False
        J = Fraction(m.group(1)) if m.group(1) else None
        par = {'+': 1, '-': -1}.get(m.group(2) or '')
        cands.append((J, par))
    pars = {p for _, p in cands}
    parity = pars.pop() if len(pars) == 1 else None
    if len(cands) == 1:
        J = cands[0][0]
        return J, parity, (not tentative and J is not None)
    return None, parity, False


@lru_cache(maxsize=1)
def _all_levels() -> Mapping[tuple[int, int], tuple[Level, ...]]:
    out: dict[tuple[int, int], list[Level]] = {}
    with open(os.path.join(DATA, 'iaea_levels.csv')) as f_in:
        for r in csv.DictReader(f_in):
            if r['energy_shift'].strip():
                continue
            try:
                Z, N, e = int(r['z']), int(r['n']), float(r['energy'])
            except ValueError:
                continue
            J, par, firm = parse_jp(r['jp'])
            order = int(r['jp_order']) if r['jp_order'].strip().isdigit() else None
            out.setdefault((Z, N), []).append(Level(e / 1000, J, par, order, firm, r['jp'].strip()))
    return freeze({k: tuple(sorted(v, key=lambda lv: lv.energy)) for k, v in out.items()})


def levels(Z: int, N: int) -> list[Level]:
    """The measured levels of nuclide (Z, N) in rising energy (MeV); empty if the file has none."""
    return list(_all_levels().get((Z, N), ()))


def nuclides_with_levels() -> list[tuple[int, int]]:
    """Every (Z, N) the levels file holds a level for."""
    return sorted(_all_levels())


def first_level(Z: int, N: int, J, parity: int, firm: bool = False) -> Level | None:
    """The lowest level of (Z, N) whose J-pi is the single candidate (J, parity); tentative ones count unless firm."""
    J = Fraction(J)
    for lv in _all_levels().get((Z, N), ()):
        if lv.J == J and lv.parity == parity and (lv.firm or not firm):
            return lv
    return None
