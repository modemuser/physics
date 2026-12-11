"""The electron shells: the mirror of `nucleus`. Measured tables (NIST), the atom the package can build today, and the targets.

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
import math
import os
from dataclasses import dataclass
from typing import Callable, Optional

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'registry', 'data'))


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


def nist_levels(spectrum: str = 'H I') -> list[dict]:
    """Rows of nist_levels_<spectrum>.csv: config, term, J, level (cm^-1, a Value); the ionization limit has config 'Limit'."""
    path = os.path.join(DATA, 'nist_levels_' + spectrum.replace(' ', '_') + '.csv')
    out = []
    for r in csv.DictReader(open(path)):
        conf = r['Configuration'] or (r['Term'] if r['Term'] == 'Limit' else '')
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
    return next(r['level'] for r in nist_levels(spectrum) if r['config'] == config and r['J'] == J)


def ionization_energies(charge: int = 0) -> dict[int, tuple[str, Value]]:
    """{Z: (symbol, ionization energy in eV as a Value)} for the ions of the given charge (0: the neutral atoms)."""
    out = {}
    for r in csv.DictReader(open(os.path.join(DATA, 'nist_ionization_energies.csv'))):
        if not r['Sp. Name'] or not r['At. num'].isdigit() or int(r['Ion Charge'].replace('+', '') or 0) != charge:
            continue
        v = Value(_f(r['Ionization Energy (b) (eV)']), _f(r['Uncertainty (c) (eV)']), r['Prefix'] == '' and r['Suffix'] == '')
        out[int(r['At. num'])] = (r['Sp. Name'].split()[0], v)
    return out


def closed_shells(drop: float = 0.5) -> list[int]:
    """The Z after which the first ionization energy falls by more than `drop` of itself: where a shell closes, read from data."""
    ie = ionization_energies(0)
    return [z for z in sorted(ie) if z + 1 in ie and ie[z + 1][1].x < (1 - drop) * ie[z][1].x]


# ---------------------------------------------------------------------------------------------------- 2. the atom on the net

G0 = math.gamma(0.25) ** 4 / (4 * math.pi ** 3)     # the BCC net's Green function at the origin is G0/2 (Watson)
_K: dict = {}


def kernel_table(L2: int = 128, fit: tuple[float, float] = (10.0, 30.0)):
    """The infinite net's K(dx, dy, dz), 0 <= d < L2/2, on the BCC sublattice: the Green function of 2(1 - cx cy cz) on a
    periodic box of side L2, with the constant and r^2 term of the periodic images removed by a fit to 1/(pi r) on `fit`
    (run 1933 did the same on a box of 256)."""
    if L2 in _K:
        return _K[L2]
    q = 2 * np.pi * np.fft.fftfreq(L2)
    qh = 2 * np.pi * np.fft.rfftfreq(L2)
    lam = 1 - np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    inv = np.zeros_like(lam)
    m = lam > 1e-12
    inv[m] = 1 / (2 * lam[m])
    K = np.fft.irfftn(inv, s=(L2,) * 3, axes=(0, 1, 2))
    n = L2 // 2
    Ks = K[:n, :n, :n].copy()
    X, Y, Z = np.indices((n, n, n))
    R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
    sel = (X % 2 == Y % 2) & (Y % 2 == Z % 2) & (R >= fit[0]) & (R <= fit[1])
    A = np.stack([R[sel] ** 2, np.ones(sel.sum())], 1)
    (b, c), *_ = np.linalg.lstsq(A, 1 / (np.pi * R[sel]) - Ks[sel], rcond=None)
    _K[L2] = (Ks + c + b * R ** 2, n)
    return _K[L2]


def net_atom(L: int = 64, a_B: float = 4.0, m: float = math.pi / 4, k: int = 8) -> list[tuple[float, int]]:
    """The lowest levels of a walker of mass angle m bound to the origin by -g K(r), g = pi / (tan(m) a_B), on the BCC sites
    of a periodic box of side L. Returns [(E / E1c, multiplicity)] in order, E1c = -tan(m) (g/pi)^2 / 2 the continuum's
    ground level (hydrogen would give 1; 1/4 four times; 1/9 nine times). Run 1933 (CRY-1569) with a kernel box of 128."""
    from scipy.sparse.linalg import LinearOperator, eigsh
    Kinf, n = kernel_table()
    ii = np.indices((L, L, L)).reshape(3, -1)
    sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
    xs, ys, zs = ii[0][sel], ii[1][sel], ii[2][sel]
    d = lambda a: np.abs(np.where(a <= L // 2, a, a - L))
    dx, dy, dz = d(xs), d(ys), d(zs)
    r = np.sqrt(dx ** 2.0 + dy ** 2 + dz ** 2)
    inside = (dx < n) & (dy < n) & (dz < n)
    Kv = np.where(inside, Kinf[np.minimum(dx, n - 1), np.minimum(dy, n - 1), np.minimum(dz, n - 1)],
                  1 / (np.pi * np.maximum(r, 1)))
    g = math.pi / (math.tan(m) * a_B)
    V = -g * Kv
    q = 2 * np.pi * np.fft.fftfreq(L)
    qh = 2 * np.pi * np.fft.rfftfreq(L)
    cphi = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    Eq = np.arccos(np.clip(math.cos(m) * cphi, -1, 1)) - m

    def mv(p):
        grid = np.zeros((L, L, L))
        grid[xs, ys, zs] = p
        return np.fft.irfftn(Eq * np.fft.rfftn(grid), s=(L,) * 3, axes=(0, 1, 2))[xs, ys, zs] + V * p

    M = len(V)
    ev = eigsh(LinearOperator((M, M), matvec=mv, dtype=float), k=k, which='SA', tol=1e-10,
               v0=np.random.default_rng(1).normal(size=M), return_eigenvectors=False)
    E1c = -math.tan(m) * (g / math.pi) ** 2 / 2
    out: list[list] = []
    for e in sorted(ev):
        if out and abs(e - out[-1][0]) < 1e-7:
            out[-1][1] += 1
        else:
            out.append([e, 1])
    return [(float(e / E1c), c) for e, c in out]


# ---------------------------------------------------------------------------------------------------- 3. the targets

@dataclass
class Target:
    id: str
    name: str
    value: Callable[[], Value]                 # the measured number, dimensionless where possible, with its error bar
    reached_by: str                            # what in the package must produce it
    predict: Optional[Callable[[], float]] = None


def _ratio(a: Value, b: Value) -> Value:
    x = a.x / b.x
    return Value(x, abs(x) * math.hypot(a.s / a.x, b.s / b.x), a.measured and b.measured)


def _split(sp, c1, J1, c2, J2) -> Value:
    """(level c1 J1 - level c2 J2) over the ground's binding: a splitting in units of the atom's own Rydberg."""
    a, b = level(sp, c1, J1), level(sp, c2, J2)
    return _ratio(Value(a.x - b.x, math.hypot(a.s, b.s), a.measured and b.measured), limit(sp))


def _ie_hydrogen() -> Value:
    return ionization_energies(0)[1][1]


TARGETS: list[Target] = [
    Target('A-01', "hydrogen: shell 2 against shell 1, B_2/B_1 (Bohr: 1/4)",
           lambda: _ratio(binding('H I', 2), binding('H I', 1)), "the screen's attraction (the way back)"),
    Target('A-02', "hydrogen: shell 3 against shell 1, B_3/B_1 (Bohr: 1/9)",
           lambda: _ratio(binding('H I', 3), binding('H I', 1)), "the screen's attraction (the way back)"),
    Target('A-03', "hydrogen: fine structure, (2p 3/2 - 2p 1/2)/B_1 (Dirac: alpha^2/16)",
           lambda: _split('H I', '2p', '3/2', '2p', '1/2'), "alpha from the structure; the odd half D = W - W^-1 (the hand)"),
    Target('A-04', "hydrogen: Lamb shift, (2s 1/2 - 2p 1/2)/B_1",
           lambda: _split('H I', '2s', '1/2', '2p', '1/2'), "the screen's phases felt by a bound walker"),
    Target('A-05', "ionized helium against hydrogen, B_1(He+)/B_1(H) (Bohr: Z^2 = 4, with reduced masses)",
           lambda: _ratio(limit('He II'), limit('H I')), "charge 2 on the screen"),
    Target('A-06', "deuterium against hydrogen, B_1(D)/B_1(H) (the reduced mass: where the shell meets the nucleus)",
           lambda: _ratio(limit('D I'), limit('H I')), "the nucleus as connected E8s (nucleus.py) seen from the shell"),
    Target('A-07', "hydrogen's ionization energy, eV (the scale)", _ie_hydrogen, "the scale: powers of phi in links"),
]

MEASURED_CLOSURES = (2, 10, 18, 36, 54, 86)      # the noble gases; closed_shells() reads them from the data


def predicted_closures() -> list[int]:
    """The atomic numbers at which the structure closes a shell. Open."""
    raise NotImplementedError('A-08: the shells 2, 8, 8, 18, 18, 32 (closures 2, 10, 18, 36, 54, 86) from the screen')


def score() -> list[tuple]:
    """One row a target: (id, name, measured, sigma, predicted or None, pull or None)."""
    out = []
    for t in TARGETS:
        v = t.value()
        try:
            p = t.predict() if t.predict else None
        except NotImplementedError:
            p = None
        out.append((t.id, t.name, v.x, v.s, p, None if p is None else v.pull(p)))
    return out


if __name__ == '__main__':
    for row in score():
        i, nm, x, s, p, pl = row
        print(f"{i}  {x:.12g} +- {s:.2g}   {'open' if p is None else f'{p:.9g} ({pl:+.1f} sigma)'}   {nm}")
    print('closures in the data:', closed_shells())
    print('net atom, L = 64, a_B = 4:', [(round(e, 4), c) for e, c in net_atom()])
