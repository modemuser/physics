"""Every neutral, colourless direction of E8 as a mass join (run 2898).

A vacuum that keeps colour and electromagnetism is an element Phi of E8 that commutes with SU(3) of colour and with the
charge; the mass table of the states of one charge and colour is ad(Phi) on them. Those elements form SO(10) x U(1),
the U(1) the charge. The down-type states of one colour and the charged leptons are 16 each: E8 over
SU(3) x SO(10) x U(1). Put in: nothing.
"""
from __future__ import annotations

import functools
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
STEPS = 101  # number: amounts tried, a tenth apart


@functools.lru_cache(maxsize=None)
def _grades() -> tuple:
    from physics.observer.particles import second_join as S
    return tuple(S._grade(i) for i in range(counts.DIMENSION))


@functools.lru_cache(maxsize=None)
def _neutral() -> np.ndarray:
    """a basis (columns) of the elements that commute with every gluon and with the charge"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    ix = [i for i, g in enumerate(_grades()) if g == ((0, 0, 0), 0)]
    gluons = [LW._ad(r) for r in e8.ROOTS if D.name(P.particle(r)) == "gluon"]
    N = M._null(np.concatenate([g[:, ix] for g in gluons])).real
    out = np.zeros((counts.DIMENSION, N.shape[1]))
    out[ix] = np.linalg.qr(N)[0]
    return out


@functools.lru_cache(maxsize=None)
def _parts() -> tuple[np.ndarray, np.ndarray]:
    """(the centre, the rest: orthogonal to it in E8's Killing form)"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    N = _neutral()
    ads = [S._ad_of(x) for x in N.T]
    z = N @ M._null(np.concatenate([a @ N for a in ads])).real
    Z = [S._ad_of(x) for x in z.T]
    row = np.array([[np.sum(q * a.T) for a in ads] for q in Z])
    return z, N @ M._null(row).real


def algebra() -> dict:
    from physics.observer.particles import second_join as S
    z, E = _parts()
    A = np.array([S._ad_of(x) for x in E.T])
    big = np.einsum("aij,bji->ab", A, A, optimize=True)
    inv = np.linalg.pinv(E)
    own = np.array([inv @ a @ E for a in A])
    small = np.einsum("aij,bji->ab", own, own, optimize=True)
    r = float(np.sum(small * big) / np.sum(big * big))
    return {"dimension": _neutral().shape[1], "centre": z.shape[1], "rest": E.shape[1],
            "killing_ratio": Fraction(r).limit_denominator(counts.DAY) if np.allclose(small, r * big, atol=1e-6) else None}


@functools.lru_cache(maxsize=None)
def _states(kind: str) -> tuple[int, ...]:
    """the roots of the down quarks' charge and one colour, or of the charged leptons' charge and no colour"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    f = {"down": "Q_down", "lepton": "L"}[kind]
    c = min(M._by_colour(f))
    want = S._grade(_index(M._by_colour(f)[c][0]))
    return tuple(i for i, g in enumerate(_grades()) if g == want)


def _index(r) -> int:
    from physics.observer.particles import lifted_wheel as LW
    return LW._idx(r)


def states(kind: str) -> dict[str, int]:
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    return dict(Counter(D.name(P.particle(e8.ROOTS[i])) for i in _states(kind)))


def _table(phi: np.ndarray, kind: str) -> np.ndarray:
    from physics.observer.particles import second_join as S
    ix = list(_states(kind))
    A = S._ad_of(phi)[:, ix]
    assert np.abs(np.delete(A, ix, axis=0)).max() < TOL                       # a neutral join keeps charge and colour
    return A[ix]


def centre_on(kind: str) -> Fraction:
    """the centre's one value on the 16 states, in units of its value on the charged leptons (theirs: -1)"""
    z = _parts()[0][:, 0]
    unit = _table(z, "lepton")[0, 0]
    T = _table(z, kind)
    assert np.allclose(T, T[0, 0] * np.eye(len(T)))
    return Fraction(-T[0, 0] / unit).limit_denominator(counts.DAY)


def centre_is_the_charge() -> bool:
    """on every root the centre's value is the charge times one number"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer.particles import second_join as S
    d = np.diag(S._ad_of(_parts()[0][:, 0]))[:len(e8.ROOTS)]
    q = np.array([float(P.particle(r).charge) for r in e8.ROOTS])
    return bool(np.allclose(d * (q @ q), (d @ q) * q))


def second_join_roots_are_the_generations_neutrinos() -> bool:
    """each root of S, plus the W-, is a generation's left-handed electron: the root is that generation's neutrino"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import second_join as S
    roots = [np.array(e8.ROOTS[i]) for i in np.nonzero(np.abs(S.join("second")) > TOL)[0]]
    electrons = {r for rs in LW.generation_roots("L") for r in rs}
    ws = [np.array(r) for r in e8.ROOTS if D.name(P.particle(r)) == "W" and P.particle(r).charge < 0]
    (w,) = ws
    return {tuple(int(x) for x in r + w) for r in roots} == electrons and len(roots) == counts.FAMILIES


def first_higgs_is_the_fourth_l() -> bool:
    """E_h plus the W- is an L outside the three generations, the one S carries to the electrons' mode apart"""
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import second_join as S
    (h,) = LW.higgs_roots("leptons")
    (w,) = [r for r in e8.ROOTS if D.name(P.particle(r)) == "W" and P.particle(r).charge < 0]
    v = tuple(int(x) for x in np.array(h) + w)
    if D.name(P.particle(v)) != "L" or v in {r for rs in LW.generation_roots("L") for r in rs}:
        return False
    out = S._ad_of(S.join("second"))[:, _index(v)]
    kinds = {D.name(P.particle(e8.ROOTS[i])) for i in np.nonzero(np.abs(out) > TOL)[0]}
    return kinds == {"e"}


def _spectrum(phi: np.ndarray, kind: str) -> np.ndarray:
    return np.sort(np.linalg.svd(_table(phi, kind), compute_uv=False))


@functools.lru_cache(maxsize=None)
def largest_difference(sums: int = counts.HOUR) -> float:
    """over a basis of the 45 and random real sums: the largest difference of the squared strengths, 16 against 16"""
    E = _parts()[1]
    rng = np.random.default_rng(0)
    phis = list(E.T) + [E @ rng.normal(size=E.shape[1]) for _ in range(sums)]
    return float(max(np.abs(_spectrum(p, "down") ** 2 - _spectrum(p, "lepton") ** 2).max() for p in phis))


@functools.lru_cache(maxsize=None)
def f_squared(kind: str, b: float) -> float:
    """f^2 of the mode apart with E_h + S + b x charge: the down quarks read on the left states, the leptons on the
    right-handed ones (where the fourth L comes in), every partner's square added"""
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    z = _parts()[0][:, 0]
    q = z * (-1 / _table(z, "lepton")[0, 0])
    A = S._ad_of(S.join("higgs") + S.join("second") + b * q)
    f = {"down": "Q_down", "lepton": "e"}[kind]
    V = M._modes(M._by_colour(f)[min(M._by_colour(f))])
    B = A @ V if kind == "down" else A.T @ V
    a, c, _ = np.sum(np.abs(B) ** 2, axis=0)
    return float(a / c)


def amounts_that_serve_both() -> tuple[float, ...]:
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import second_join as S
    lo, hi = S.window()
    return tuple(float(b) for b in np.linspace(0, counts.HOUR, STEPS)
                 if lo <= f_squared("down", float(b)) <= hi and abs(f_squared("lepton", float(b)) - 1) < M.lepton_f2_error())


def report() -> str:
    from physics.observer.particles import second_join as S
    lo, hi = S.window()
    rows = ", ".join(f"b = {b}: {f_squared('down', b):.3f} and {f_squared('lepton', b):.3f}" for b in (0.0, 1.0, 3.0))
    return (f"E_h + S + b x charge, f^2 of the down quarks and of the leptons: {rows}; needed {lo:.3f}-{hi:.3f} and 1. "
            f"The 45 other directions give the two the same table (largest difference {largest_difference():.1e})")
