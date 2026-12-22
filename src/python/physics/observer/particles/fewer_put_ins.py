"""The central equation with fewer put-ins (run 2920).

THE COUNTS ADD. The twenty mirrors' generators k_S = E_h + E_-h close, so(5) + so(5). Of all sums w_S k_S^2 the symmetry
keeps one, equal weights: the sum of the counts n_S^2 is the group's invariant, -sum k_S^2. Nothing is chosen.

WHERE A MASS LANDS. One rule for every sector, the textbook's (masses.is_mass): a mass joins opposite hands. It runs over
the three observed generations: their roots, the opposites, and the steps from one generation to another. For an
electron or a quark that leaves its own other half; for a neutrino its antineutrino and the two steps. Over all five
ring places the two halves of an electron would weigh differently, 3 against 6.

NOT REMOVED. The turn by the charge is the one still direction beside the mirrors' and the gluons', but "whatever leaves
photon and gluons alone acts" is no replacement: with all 45 turns of D5 counted the W's mass squared to the Z's would
be 45/64 and not 5/8. So the mirrors act, and the turn by the charge stays a sentence of its own.
"""
from __future__ import annotations

import functools
from fractions import Fraction

import numpy as np

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("a mass joins opposite hands (Dirac 1928, Majorana 1937)",)
Vec = tuple[int, ...]
TOL = 1e-7


# ------------------------------------------------------------------------------------------------ the counts add

def _opp(r) -> Vec:
    return tuple(-x for x in r)


def _ad(r) -> np.ndarray:
    from physics.observer.particles import lifted_wheel as LW
    return np.asarray(LW._ad(tuple(r)), dtype=float)


@functools.lru_cache(maxsize=None)
def _generators() -> tuple[np.ndarray, ...]:
    from physics.observer.particles import all_mirrors as AM
    return tuple(_ad(h) + _ad(_opp(h)) for h in AM.allowed())


@functools.lru_cache(maxsize=None)
def _invariant() -> np.ndarray:
    return -sum(k @ k for k in _generators())


def dimension() -> int:
    return int(np.linalg.matrix_rank(np.array([k.ravel() for k in _generators()])))


def closes() -> bool:
    """every bracket of two generators is a sum of the twenty"""
    K = _generators()
    Q = np.linalg.qr(np.array([k.ravel() for k in K]).T)[0]
    brackets = ((a @ b - b @ a).ravel() for i, a in enumerate(K) for b in K[:i])
    return all(np.abs(c - Q @ (Q.T @ c)).max() < TOL for c in brackets)


def free_weights() -> int:
    """the dimension of the weights w_S for which sum w_S k_S^2 commutes with every k, read on sixty random rows of one
    random vector: at most this many"""
    K, rng = _generators(), np.random.default_rng(0)
    v, u = rng.normal(size=len(K[0])), rng.normal(size=(60, len(K[0])))     # number: rows, three a generator
    A = np.vstack([np.array([u @ (q @ (q @ (k @ v)) - k @ (q @ (q @ v))) for q in K]).T for k in K])
    s = np.linalg.svd(A, compute_uv=False)
    return int((s < TOL * s[0]).sum())


def equal_weights_are_kept() -> bool:
    c = _invariant()
    return all(np.abs(c @ k - k @ c).max() < TOL for k in _generators())


def count_is_the_invariant() -> float:
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    return float(np.abs(sum(HM._count(h) for h in AM.allowed()) - _invariant()).max())


def _tally(c: np.ndarray) -> dict[int, int]:
    x = np.linalg.eigvals(c)
    whole = np.round(x.real).astype(int)
    assert np.abs(x - whole).max() < 1e-4                                   # number: a repeated value's rounding
    return {int(k): int(n) for k, n in zip(*np.unique(whole, return_counts=True))}


def values() -> dict[int, int]:
    return _tally(_invariant())


# ------------------------------------------------------------------------------------------------ the turn by the charge

def _still_roots() -> list[Vec]:
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import massless as ML
    return [*AM.allowed(), *(tuple(int(x) for x in r) for r in ML._named("gluon"))]


def other_still_directions() -> int:
    from physics.math import counts
    return counts.RANK - int(np.linalg.matrix_rank(np.array(_still_roots())))


def the_other_is_the_charge() -> bool:
    from physics.modem import kind as P
    return all(P.particle(r).charge == 0 for r in _still_roots())


@functools.lru_cache(maxsize=None)
def _every_turn() -> np.ndarray:
    """the invariant of all of D5: root pairs, and its five still directions"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import lifted_wheel as LW
    from physics.math import e8
    out = np.zeros_like(_invariant())
    for h in AM.allowed():
        a, b = _ad(h), _ad(_opp(h))
        sign = np.sign(np.trace(a @ b))
        out += sign * (a @ b + b @ a)
    _, size, rows = np.linalg.svd(_cartesian(AM.allowed()))
    basis = rows[:len(size)][size > TOL].T
    for r in e8.ROOTS:
        i = LW._idx(r)
        out[i, i] += float(np.sum((_cartesian([r])[0] @ basis) ** 2))
    return out


def _cartesian(roots) -> np.ndarray:
    """roots in an orthonormal frame, from the simple roots' inner products"""
    from physics.math import counts
    from physics.observer.particles import shift_order as SO
    G = np.zeros((counts.RANK,) * 2)
    for (i, j), g in SO._gram().items():
        G[i, j] = g
    return np.array([tuple(int(x) for x in r) for r in roots], dtype=float) @ np.linalg.cholesky(G)


def every_turn_is_an_invariant() -> bool:
    c = _every_turn()
    return all(np.abs(c @ k - k @ c).max() < TOL for k in _generators())


def w_to_z(every_turn: bool = False) -> Fraction:
    """the W's mass squared to the heaviest neutral one, the Z's"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    c = _every_turn() if every_turn else _invariant()
    i = LW._idx(tuple(int(x) for x in next(iter(ML._named("W")))))
    top = float(np.max(np.linalg.eigvals(c).real))
    return Fraction(float(c[i, i]) / top).limit_denominator(100)            # number: small fractions


# ------------------------------------------------------------------------------------------------ opposite hands

@functools.lru_cache(maxsize=None)
def _steps() -> frozenset:
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import shift_order as SO
    one = {r for s in LW.SECTORS for half in (0, 1) for r in SO.steps(s, half)}
    return frozenset(one) | frozenset(map(_opp, one))


@functools.lru_cache(maxsize=None)
def _three_generations() -> frozenset:
    """the three generations' roots, the opposites, and the steps between generations"""
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import neutrino_mirror as N
    named = {HM._root(r) for pair in LW.SECTORS.values() for n in pair for g in LW.generation_roots(n) for r in g}
    named |= set(N.neutrinos())
    return frozenset(named) | frozenset(map(_opp, named)) | _steps()


def _matter() -> frozenset:
    """the same at all five ring places: every root whose name is a matter name"""
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import all_mirrors as AM
    names = {D.name(P.particle(r)) for r in _three_generations()}
    return frozenset(r for r in AM._roots() if D.name(P.particle(r)) in names)


def _joined(r: Vec, among: frozenset) -> list[Vec]:
    """what the mirrors that spare photon and gluons take r to, of the opposite hand"""
    from physics.modem import kind as P
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import masses as MS
    to = [AM._reflect(r, h) for h in AM.allowed()]
    return [t for t in to if t != r and t in among and MS.is_mass(P.particle(r), P.particle(t))]


def _halves(sector: str) -> tuple[list[Vec], list[Vec]]:
    from physics.observer.particles import higgs_mirror as HM
    return HM._generations(sector)


def strength(sector: str, half: int, places: str = "three") -> int:
    among = _three_generations() if places == "three" else _matter()
    (n,) = {len(_joined(r, among)) for r in _halves(sector)[half]}
    return n


def steps_are_the_partners() -> bool:
    from physics.observer.particles import neutrino_mirror as N
    return _steps() == N.partners()


def neutrino_lands() -> set[tuple[str, int]]:
    from physics.observer.particles import neutrino_mirror as N
    out = set()
    for n in N.neutrinos():
        to = _joined(n, _three_generations())
        kinds = ["antineutrino" if t == _opp(n) else "step" if t in _steps() else "other" for t in to]
        out |= {(k, kinds.count(k)) for k in kinds}
    return out


# ------------------------------------------------------------------------------------------------ the equation

def _table(roots: list[Vec], V: np.ndarray, delta: Fraction) -> tuple[float, ...]:
    """sum over every mirror that spares photon and gluons of |C S C x|^2 on the opposite hand"""
    from physics.modem import kind as P
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import masses as MS
    from physics.observer.particles import neutrino_mirror as N
    from physics.observer.particles import shift_order as SO
    own = N._columns(sorted(t for t in _three_generations()
                            if all(MS.is_mass(P.particle(r), P.particle(t)) for r in roots)))
    out = np.zeros((V.shape[1],) * 2, dtype=complex)
    for h in AM.allowed():
        C = SO.generations(h, delta)
        one = own.T @ (C @ (HM._lift(h) @ (C @ V)))
        out += one.conj().T @ one
    return tuple(np.sort(np.linalg.eigvalsh(out)))


@functools.lru_cache(maxsize=None)
def masses_squared(sector: str, half: int = 0) -> tuple[float, ...]:
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import shift_order as SO
    roots = _halves(sector)[half]
    return _table(roots, M._modes(roots), SO.step_angle(sector))


@functools.lru_cache(maxsize=None)
def neutrinos_squared(delta: Fraction) -> tuple[float, ...]:
    from physics.observer.particles import neutrino_mirror as N
    return _table(list(N.neutrinos()), N._columns(N.neutrinos()), delta)


def against_the_equation(sector: str) -> float:
    from physics.observer.particles import shift_order as SO
    return float(np.abs(np.subtract(masses_squared(sector), SO.masses_squared(sector))).max())


def neutrinos_against_the_equation(delta: Fraction) -> float:
    from physics.observer.particles import shift_order as SO
    return float(np.abs(np.subtract(neutrinos_squared(delta), SO.neutrinos_squared(delta))).max())
