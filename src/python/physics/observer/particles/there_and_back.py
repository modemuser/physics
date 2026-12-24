"""One rule of mass for matter and carriers: there and back through the Higgs (run 2910).

    m^2 = |M x|^2,    M = C [Higgs, .] C,    C = 1 + (e^(i delta) P + e^(-i delta) P^-1)/sqrt2

The Higgs is the one element of E8 made of the two Higgses and their reverses, at one strength each. P is the
generation cycle, delta the angle the charges give (one_formula, ONE-643). A state of matter has a left and a right
half and C stands once on each: a half carries sqrt(m), one way from left to right gives m, there and back m^2. A
carrier has no halves, so it shows the round trip alone, m^2 = |[Higgs, x]|^2. The strength H of the central equation is
the size of [Higgs, x], onto the state's own other half for matter. Put in: C stands on halves only; both Higgses have
one strength.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.math import alphabet
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("the generations' part stands on halves only", "both Higgses have one strength")
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8


@mass_cache()
def _higgs() -> np.ndarray:
    from physics.observer.particles import massless as ML
    return sum(ML._joins())


def _norm2(Y: np.ndarray) -> np.ndarray:
    from physics.observer.particles import neutral_mass as NM
    return NM._size2(Y)


def _fraction(x: float) -> Fraction:
    from physics.math import counts
    f = Fraction(float(x)).limit_denominator(counts.DAY)
    assert abs(float(f) - x) < TOL
    return f


@mass_cache()
def _halves(sector: str) -> tuple[np.ndarray, np.ndarray]:
    """the three modes of the left half and of the right half that belongs to it, each of size one"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import one_formula as F
    if sector == "neutrinos":
        V, R = NM._neutrinos(), NM._landing()
    else:
        from physics.modem import kind as P
        from physics.observer.particles import lifted_wheel as LW
        from physics.observer.particles import mode_apart as M
        V = F._half_modes(sector)
        Y = np.abs(_higgs() @ V).max(axis=1)
        right = M._by_colour(LW.SECTORS[sector][1])
        reached = [rs for rs in right.values() if any(Y[LW._idx(r)] > TOL for r in rs)]
        (roots,) = reached
        R = M._modes(roots)
    return V / np.sqrt(_norm2(V)), R / np.sqrt(_norm2(R))


def _onto(R: np.ndarray, Y: np.ndarray) -> np.ndarray:
    from physics.observer.particles import neutral_mass as NM
    return R.conj().T @ NM._forms()[1] @ Y


def strengths_squared(sector: str) -> tuple[int, ...]:
    """|[Higgs, x]|^2 onto the state's own other half, on (kept, omega, conj omega)"""
    from physics.observer.particles import one_formula as F
    V, R = _halves(sector)
    return F._whole((np.abs(_onto(R, _higgs() @ V)) ** 2).sum(axis=0))


@mass_cache()
def generations(delta: float) -> np.ndarray:
    """C on the 248"""
    from physics.observer.particles import mode_apart as M
    P = M._cycle()[0]
    e = cmath.exp(alphabet.i() * delta)
    return np.eye(len(P)) + (e * P + e.conjugate() * np.linalg.inv(P)) / math.sqrt(2)


def _delta(sector: str) -> float:
    from physics.observer.particles import one_formula as F
    return float(F.phase(sector))


def one_way(sector: str) -> np.ndarray:
    """M from the left half to its own right half, three by three"""
    V, R = _halves(sector)
    C = generations(_delta(sector))
    return _onto(R, C @ (_higgs() @ (C @ V)))


def matter_error(sector: str) -> float:
    from physics.observer.particles import one_formula as F
    M = one_way(sector)
    got = np.sort(np.linalg.eigvalsh(M.conj().T @ M))
    return float(np.abs(got - np.square(F.masses_as_element(sector))).max())


def ladder_error(sector: str) -> float:
    """|C x|, one half, against the root of one way's m, and one way's m against the root of there and back: on the
    modes the Higgs joins"""
    V, _ = _halves(sector)
    half = np.sqrt(_norm2(generations(_delta(sector)) @ V))
    M = one_way(sector)
    way, trip = np.sqrt((np.abs(M) ** 2).sum(axis=0)), np.abs((M.conj().T @ M).diagonal())
    on = way > TOL
    return float(max(np.abs(half[on] ** 2 - way[on]).max(), np.abs(way ** 2 - trip).max()))


@mass_cache()
def _still(which: str) -> np.ndarray:
    """the still direction that reads Y or T3 off every root"""
    from physics.modem import kind as P
    from physics.math import counts, e8
    from physics.observer.particles import mode_apart as M
    n = len(e8.ROOTS)
    rows = np.array([np.diag(a)[:n] for a in M._ads()[n:]]).T
    want = np.array([float(getattr(P.particle(r), which)) for r in e8.ROOTS])
    c, *_ = np.linalg.lstsq(rows, want, rcond=None)
    out = np.zeros(counts.DIMENSION)
    out[n:] = c
    return out / math.sqrt(_norm2(out[:, None])[0])


@mass_cache()
def carriers() -> Mapping[str, np.ndarray]:
    """the carriers of size one: W and gluon the roots, photon and Z the direction in (T3, Y) the Higgs leaves alone and
    the one across it"""
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import massless as ML
    B = np.column_stack([_still("T3"), _still("Y")])
    Y = _higgs() @ B
    _, v = np.linalg.eigh(_onto(Y, Y).real)
    one = np.eye(counts.DIMENSION)
    roots = {n: one[:, [LW._idx(r) for r in ML._named(n)]] for n in ("W", "gluon")}
    return {"photon": B @ v[:, :1], "Z": B @ v[:, 1:], **roots}


def _squared(H: np.ndarray, name: str) -> Fraction:
    (one,) = {_fraction(x) for x in _norm2(H @ carriers()[name])}
    return one


def carriers_squared() -> dict[str, Fraction]:
    """m^2 of each carrier, one value a name"""
    return {n: _squared(_higgs(), n) for n in carriers()}


def w_and_z_by_higgs() -> list[tuple[Fraction, Fraction]]:
    """(m_W^2, m_Z^2) under each Higgs with its reverse alone"""
    from physics.observer.particles import massless as ML
    J = ML._joins()
    return [(_squared(H, "W"), _squared(H, "Z")) for H in (J[0] + J[1], J[2] + J[3])]


def photon_angle() -> Fraction:
    """sin^2(theta_W): the photon's share on the W's own still direction"""
    return _fraction(float(_onto(_still("T3")[:, None], carriers()["photon"])[0, 0].real) ** 2)


def z_energy() -> int:
    """the charges' energy of a still direction, whose root is nought; the Z is made of still directions alone"""
    from physics.observer.particles import neutral_mass as NM
    assert not np.abs(carriers()["Z"][:len(NM._roots())]).any()
    return NM.photon_energy()


def carriers_kept() -> bool:
    from physics.observer.particles import mode_apart as M
    P = M._cycle()[0]
    return all(np.abs(P @ x - x).max() < TOL for x in carriers().values())
