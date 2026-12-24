"""The turn about the photon's own direction, by the charge (run 2916).

T turns a state of charge q by q whole turns. It is the one motion beside the twenty mirrors that spares photon and
gluons (all_mirrors, ONE-651), and it commutes with all of them. A carrier's m^2 is its quarter turns squared, so

    m^2 = sum over the mirrors of n_S^2 + n_T^2,    n_T = 4 |q t - nearest whole number|,    t the turns.

m_W = m_Z cos(theta_W) holds only if the W, charge one, comes back: t is whole. t = 3 does nothing. So t = 1: the charges
one and nought are where they were, the thirds are a third of a turn on; T is the centre of colour. On matter T changes
no mass: it takes no state to its other half. Put in here: that the turn is made at all; its
angle is not. The second loop on E9 makes it (second_screw.py, run 2923).
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("the turn by the charge acts beside the mirrors, and the counts add",)
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-8
ONE_TURN = Fraction(1)


@mass_cache()
def _charges() -> Mapping[tuple[int, ...], Fraction]:
    from physics.observer.particles import all_mirrors as AM
    return {r: Fraction(AM._particle(r).charge) for r in AM._roots()}


def charges() -> set[Fraction]:
    return set(_charges().values())


def quarter_turns(q: Fraction, turns: Fraction = ONE_TURN) -> Fraction:
    """from where the state was, the short way round"""
    x = Fraction(q) * turns
    return 4 * abs(x - round(x))                                            # number: quarters in a turn


def _diagonal(turns: Fraction, value) -> np.ndarray:
    """value(q) on the roots' vectors, value(0) on the still directions"""
    from physics.math import counts
    from physics.observer.particles import lifted_wheel as LW
    out = np.full(counts.DIMENSION, value(Fraction(0), turns), dtype=complex)
    for r, q in _charges().items():
        out[LW._idx(r)] = value(q, turns)
    return out


def _phase(q: Fraction, turns: Fraction) -> complex:
    """q times the turns, as a phase: the shared turn and the chronon's i (alphabet.spiral)"""
    from physics.math import alphabet
    return complex(alphabet.spiral(float(q * turns)))


def commutes_with_the_mirrors() -> bool:
    """at an angle of no special kind"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    t = _diagonal(Fraction(1, 7), _phase)                                   # number: any angle
    return all(np.abs(t[:, None] * HM._lift(h) - HM._lift(h) * t).max() < TOL for h in AM.allowed())


def carriers_squared(turns: Fraction = ONE_TURN) -> dict[str, Fraction]:
    """quarter turns squared, the mirrors' and the turn's; X the six carriers that no mirror moves"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import massless as ML
    ((_, x),) = [k for k in AM.unmoved_roots() if k[0]]
    q = {"photon": Fraction(0), "gluon": Fraction(0), "Z": Fraction(0), "X": x}
    (q["W"],) = {abs(_charges()[tuple(r)]) for r in ML._named("W")}
    mirrors = {**AM.carriers_squared(), "X": Fraction(0)}
    return {n: mirrors[n] + quarter_turns(q[n], turns) ** 2 for n in mirrors}


def w_and_z_hold(turns: Fraction) -> bool:
    """m_W^2 / m_Z^2 as with the mirrors alone, the cosine squared of the mixing angle"""
    from physics.observer.particles import all_mirrors as AM
    c, m = carriers_squared(turns), AM.carriers_squared()
    return c["W"] * m["Z"] == c["Z"] * m["W"]


def unmoved(turns: Fraction = ONE_TURN) -> int:
    from physics.observer.particles import all_mirrors as AM
    n2 = _diagonal(turns, lambda q, t: float(quarter_turns(q, t)) ** 2).real
    return int(np.sum(np.linalg.eigvalsh(AM._gram(AM.allowed()) + np.diag(n2)) < TOL))


def turned() -> dict[str, set[Fraction]]:
    """quarter turns made in one turn, by whether the charge is whole"""
    out: dict[str, set[Fraction]] = {"whole charge": set(), "third of a charge": set()}
    for q in charges():
        out["whole charge" if q.denominator == 1 else "third of a charge"].add(quarter_turns(q))
    return out


def matter_error(sector: str, delta: float) -> float:
    """m^2 with the turn made before and after every mirror, against the mirrors alone"""
    from physics.observer.particles import all_mirrors as AM
    from physics.observer.particles import higgs_mirror as HM
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import there_and_back as TB
    V, R = (M._modes(rs) for rs in HM._generations(sector))
    C, t = TB.generations(delta), _diagonal(ONE_TURN, _phase)[:, None]
    ways = [TB._onto(R, C @ (t * (HM._lift(h) @ (t * (C @ V))))) for h in AM.allowed()]
    return float(np.abs(sum(m.conj().T @ m for m in ways) - HM.table(sector, delta)).max())


def report() -> str:
    c = carriers_squared()
    return "m^2 in quarter turns squared: " + ", ".join(f"{n} {v}" for n, v in c.items())
