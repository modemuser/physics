"""N: the mass a state has by itself (run 2909).

Not in the central equation since run 2914: the Higgs's mirrors turn the neutrino into its antiparticle and no partner
into its own (neutrino_mirror.py). Kept for its forms and as the record of ONE-645.

The Higgs factor asks whether a state's left half is joined to its right half. N asks whether the right half is joined
to itself. E8's invariant form joins a root only to its opposite, so a state with any charge has N = 0. The neutral
member of L is joined, by the up quarks' Higgs alone, to a state with no charge of any kind; that partner is made of
neutral roots, E = 12 and p = 0 each, and of still directions, E = 0. With the charges' own mass on the roots the join is

    4 on (kept, kept),  -4 on (omega, conj omega),  nought elsewhere,

one size for the three. The two halves and the two joins give one equation,

    m (m - N) = D^2,

D the mass of the central equation so far (one_formula, ONE-643). N = 0 leaves m = D up to its sign. Put in: a state
with no charge has the mass its charges give it, without a Higgs.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("a state with no charge has the mass its charges give it, without a Higgs",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
HIGGS = ("lepton", "lepton reversed", "up", "up reversed")


def _roots():
    from physics.math import e8
    return e8.ROOTS


@mass_cache()
def _forms() -> tuple[np.ndarray, np.ndarray]:
    """(E8's invariant form with a root and its opposite at size one, the positive form that measures a state's size)"""
    from physics.math import counts
    from physics.observer.particles import mode_apart as M
    A = M._ads()
    K = np.einsum("aij,bji->ab", A, A) / (2 * counts.DAY)
    n = len(_roots())
    C = np.eye(len(K))
    C[:n, :n] = np.round(K[:n, :n])                     # a root to its opposite, with the form's sign
    return K, K @ C


@mass_cache()
def _own_mass() -> np.ndarray:
    """the mass the charges alone give each root, nought on the still directions"""
    from physics.math import counts
    from physics.observer.particles import one_formula as F
    out = np.zeros(counts.DIMENSION)
    out[:len(_roots())] = [math.sqrt(F.energy(r) ** 2 - F.momentum(r) ** 2) for r in _roots()]
    return out


@mass_cache()
def _neutrinos() -> np.ndarray:
    """the neutral member of L on the three modes: the W's turn of the charged one"""
    from physics.observer.particles import mode_apart as M
    from physics.modem import kind as P
    V = M._modes(next(iter(M._by_colour("L").values())))
    for i, r in enumerate(_roots()):
        p = P.particle(r)
        if p.Y == 0 and p.T3 != 0 and not any(p.colour) and np.abs(M._ads()[i] @ V).max() > TOL:
            return M._ads()[i] @ V
    raise AssertionError("no W turns L")


def _reached() -> dict[str, np.ndarray]:
    from physics.observer.particles import massless as ML
    out = {n: H @ _neutrinos() for n, H in zip(HIGGS, ML._joins())}
    return {n: Y for n, Y in out.items() if np.abs(Y).max() > TOL}


def joins_that_reach() -> tuple[str, ...]:
    return tuple(_reached())


def _landing() -> np.ndarray:
    (Y,) = _reached().values()
    return Y


def _size2(Y: np.ndarray) -> np.ndarray:
    return np.einsum("ik,ij,jk->k", Y.conj(), _forms()[1], Y).real


def strengths_squared() -> tuple[int, ...]:
    from physics.observer.particles import one_formula as F
    return F._whole(_size2(_landing()) / _size2(_neutrinos()))


def partners_are_neutral() -> bool:
    """every root in them has Y = T3 = 0 and no colour"""
    from physics.modem import kind as P
    Y = _landing()[:len(_roots())]
    hit = [P.particle(_roots()[i]) for i in np.flatnonzero(np.abs(Y).max(axis=1) > TOL)]
    return bool(hit) and all(p.Y == 0 and p.T3 == 0 and not any(p.colour) for p in hit)


def neutral_root() -> tuple[int, int]:
    """(E, |p|) of the roots with no charge, one value"""
    from physics.modem import kind as P
    from physics.observer.particles import one_formula as F
    (one,) = {(F.energy(r), abs(F.momentum(r))) for r in _roots() for p in (P.particle(r),)
              if p.Y == 0 and p.T3 == 0 and not any(p.colour)}
    return one


def self_join(name: str) -> tuple[tuple[int, ...], ...]:
    """the invariant form between the three modes of a name (nu: the neutrinos' partners), the charges' mass on it"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import one_formula as F
    Y = _landing() if name == "nu" else M._modes(next(iter(M._by_colour(name).values())))
    Y = Y / np.sqrt(_size2(Y))
    N = Y.T @ _forms()[0] @ (_own_mass()[:, None] * Y)
    assert np.abs(N.imag).max() < TOL
    return tuple(F._whole(row) for row in N.real)


def size(N: tuple[tuple[int, ...], ...]) -> int:
    """the one size of the join's entries, nought if there is none"""
    (one,) = {abs(x) for row in N for x in row if x} or {0}
    return one


def photon_energy() -> int:
    from physics.observer.particles import one_formula as F
    return F.energy((0,) * len(_roots()[0]))


def roots(D: float, N: float) -> tuple[float, float]:
    """the two solutions of m (m - N) = D^2"""
    s = math.sqrt(N * N / 4 + D * D)                    # number: the square completed
    return N / 2 + s, N / 2 - s


def carrier(name: str) -> float:
    """a carrier's mass: the larger root with D there and back through the Higgs; N = 0, charged or without energy"""
    from physics.observer.particles import one_formula as F
    return roots(F.carrier_masses()[name], 0)[0]


def unchanged(sector: str) -> float:
    """how far the equation is from the earlier one on a sector's three masses, N read from its right half"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import one_formula as F
    N = size(self_join(LW.SECTORS[sector][1]))
    return max(abs(roots(D, N)[0] - D) for D in F.masses(sector))


@mass_cache()
def neutrino_phases() -> Mapping[str, Fraction]:
    """m^2 / (4 E^2) of a neutral member of L fused with each part of its partner: a neutral root, or a still direction,
    which adds nothing to the neutrino's own root"""
    from physics.modem import kind as P
    from physics.observer.particles import borrowed_phase as B
    hit = lambda Y: [B._root(_roots()[i]) for i in np.flatnonzero(np.abs(Y[:len(_roots())]).max(axis=1) > TOL)]
    nu, partner = hit(_neutrinos()), hit(_landing())
    higgs = {B._root(r) for r in _roots() for p in (P.particle(r),) if p.charge == 0 and p.T3 != 0 and not any(p.colour)}
    (root,) = {B._phase(B._add(a, b)) for a in nu for b in partner if B._add(b, a, -1) in higgs}
    (still,) = {B._phase(a) for a in nu}
    return {"root": root, "still": still}


def neutrino_d() -> list[float]:
    """D on the three neutrinos at A = 1, H the strengths there_and_back reads, at both phases"""
    from physics.observer.particles import extended_koide as EK
    H = [math.sqrt(x) for x in strengths_squared()]
    return sorted(h * x * x for d in neutrino_phases().values() for h, x in zip(H, EK.lam(float(d))))


def table_error() -> float:
    """the whole table of three neutrinos and three partners against the equation, for D = 1, 2, 3 on (kept, omega and
    its conjugate): the pair the self-join ties has one D"""
    N = np.array(self_join("nu"), float)
    worst = 0.0
    for a in range(1, 4):                               # number: three trial values of D
        for b in range(1, 4):                           # number: three trial values of D
            D = np.diag([a, b, b]).astype(float)
            M = np.block([[np.zeros_like(D), D], [D.T, N]])
            got = np.sort(np.linalg.svd(M, compute_uv=False))
            want = np.sort([abs(x) for d in np.diag(D) for x in roots(d, size(self_join("nu")))])
            worst = max(worst, float(np.abs(got - want).max()))
    return worst
