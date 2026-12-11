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
from functools import lru_cache
from typing import Callable, Optional

import numpy as np

from . import config, info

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


def closed_shells(drop: float | None = None) -> list[int]:
    """The Z after which the first ionization energy falls by more than `drop` of itself: where a shell closes, read from data."""
    if drop is None:
        drop = float(config.get("shell_drop"))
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


@lru_cache(maxsize=32)
def _solve_net_atom(
    L: int,
    m: float,
    k: int,
    potential: str,
    g_val: float,
    eps: float,
    constraint: str,
    Z: int,
    source_strength: float = 0.2,
) -> tuple[tuple[tuple[float, int], ...], float]:
    """Cached raw eigensolver on the L x L x L BCC net; returns (grouped_levels, g_eff)."""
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
    if potential == "kernel":
        V = -g_val * Kv
        g_eff = g_val
    elif potential == "entropic":
        res = info.joint_phase_entropy(Kv, Z=Z, constraint=constraint, eps=eps)
        V = res["V_eff"]
        g_eff = float(res["leading_g_eff"])
    elif potential == "base_layer":
        res = info.base_layer_potential(
            K_val=Kv,
            particle="electron",
            eps=eps,
            profile="harmonic_bcc",
            source_strength=float(Z) * source_strength,
        )
        V = res["V_free"]
        g_eff = 2.0 * float(res["H_bits"]) * eps * float(Z) * source_strength
    else:
        raise ValueError(f"Unknown net_potential: {potential!r} (expected 'kernel', 'entropic', or 'base_layer')")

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
    out: list[list] = []
    for e in sorted(ev):
        if out and abs(e - out[-1][0]) < 1e-7:
            out[-1][1] += 1
        else:
            out.append([float(e), 1])
    return tuple((e, c) for e, c in out), g_eff


def _resolve_net_params(
    L: int | None,
    a_B: float | None,
    m: float | None,
    k: int | None,
    g: float | None,
    potential: str | None,
) -> tuple[int, float, int, str, float, float, str, float]:
    L_val = int(config.get("net_box_L")) if L is None else int(L)
    m_val = float(config.get("mass_angle")) if m is None else float(m)
    k_val = int(config.get("net_levels_k")) if k is None else int(k)
    pot = str(config.get("net_potential")) if potential is None else str(potential)
    eps = float(config.get("eps"))
    constraint = str(config.get("entropic_constraint"))
    src_strength = float(config.get("base_field").get("source_strength", 0.2))
    if g is not None:
        g_val = float(g)
    elif a_B is not None:
        g_val = math.pi / (math.tan(m_val) * float(a_B))
    elif abs(float(config.get("g")) - float(config.DEFAULTS["g"].value)) > 1e-15:
        g_val = float(config.get("g"))
    else:
        g_val = math.pi / (math.tan(m_val) * float(config.get("a_B")))
    return L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength


def net_atom_raw(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    k: int | None = None,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> list[tuple[float, int]]:
    """Unnormalized lowest energy levels [(E, multiplicity)] on the BCC net (reading defaults from config)."""
    L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, k, g, potential)
    levels, _ = _solve_net_atom(L_val, m_val, k_val, pot, g_val, eps, constraint, int(Z), src_strength)
    return list(levels)


def net_atom(
    L: int | None = None,
    a_B: float | None = None,
    m: float | None = None,
    k: int | None = None,
    g: float | None = None,
    potential: str | None = None,
    Z: int = 1,
) -> list[tuple[float, int]]:
    """The lowest levels of a walker of mass angle m bound to the origin on the BCC sites of a periodic box of side L.

    Potential switches via `config.get('net_potential')` (or `potential`): 'kernel' uses -g K(r) (run 1933, CRY-1569),
    'entropic' uses -eps H(r), 'base_layer' uses -H_e (eps_loc - eps) from `info.base_layer_potential`.
    Returns [(E / E1c, multiplicity)] in order, E1c = -tan(m) (g_eff / pi)^2 / 2.
    """
    L_val, m_val, k_val, pot, g_val, eps, constraint, src_strength = _resolve_net_params(L, a_B, m, k, g, potential)
    levels, g_eff = _solve_net_atom(L_val, m_val, k_val, pot, g_val, eps, constraint, int(Z), src_strength)
    E1c = -math.tan(m_val) * (g_eff / math.pi) ** 2 / 2.0 if g_eff > 0.0 else -1.0
    return [(float(e / E1c), c) for e, c in levels]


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


def _expand_levels(levels: list[tuple[float, int]]) -> list[float]:
    return [e for e, c in levels for _ in range(c)]


def _predict_A01() -> float:
    evs = _expand_levels(net_atom_raw(k=14, potential="entropic", Z=1))
    return float(-np.mean(evs[1:5]) / (-evs[0]))


def _predict_A02() -> float:
    evs = _expand_levels(net_atom_raw(k=14, potential="entropic", Z=1))
    return float(-np.mean(evs[5:14]) / (-evs[0]))


def _predict_A04() -> float:
    evs = _expand_levels(net_atom_raw(k=14, potential="entropic", Z=1))
    return float((evs[1] - np.mean(evs[2:5])) / (-evs[0]))


def _predict_A05() -> float:
    ev1 = _expand_levels(net_atom_raw(k=4, potential="entropic", Z=1))
    ev2 = _expand_levels(net_atom_raw(k=4, potential="entropic", Z=2))
    return float((-ev2[0]) / (-ev1[0]))


TARGETS: list[Target] = [
    Target('A-01', "hydrogen: shell 2 against shell 1, B_2/B_1 (Bohr: 1/4)",
           lambda: _ratio(binding('H I', 2), binding('H I', 1)), "the screen's attraction (the way back)",
           predict=_predict_A01),
    Target('A-02', "hydrogen: shell 3 against shell 1, B_3/B_1 (Bohr: 1/9)",
           lambda: _ratio(binding('H I', 3), binding('H I', 1)), "the screen's attraction (the way back)",
           predict=_predict_A02),
    Target('A-03', "hydrogen: fine structure, (2p 3/2 - 2p 1/2)/B_1 (Dirac: alpha^2/16)",
           lambda: _split('H I', '2p', '3/2', '2p', '1/2'), "alpha from the structure; the odd half D = W - W^-1 (the hand)"),
    Target('A-04', "hydrogen: Lamb shift, (2s 1/2 - 2p 1/2)/B_1",
           lambda: _split('H I', '2s', '1/2', '2p', '1/2'), "the screen's phases felt by a bound walker",
           predict=_predict_A04),
    Target('A-05', "ionized helium against hydrogen, B_1(He+)/B_1(H) (Bohr: Z^2 = 4, with reduced masses)",
           lambda: _ratio(limit('He II'), limit('H I')), "charge 2 on the screen",
           predict=_predict_A05),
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
