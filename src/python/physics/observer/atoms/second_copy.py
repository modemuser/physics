"""The walk's second copy read every second tick (run 2859).

One hand's tick (observer.quantum.walk.tick) has the phases 0, pi, +-omega, +-theta, +-(pi - theta) with
cos omega = prod cos(k_a/2) and cos 2 theta = prod cos k_a, so 2 theta(k) = omega(2 k): without mass, two ticks of the
theta copy are one tick of the omega copy at twice the momentum, the walker on the net of twice the spacing read once
per two ticks. With the mass (walk.mass_tick: cos Omega = cos m cos omega, cos Theta = cos m cos theta) the same
reading needs mass 2 m per two ticks on the coarse net, and then
    cos 2 Theta(k) - cos Omega_2m(2 k) = (2 cos^2 m cos^2 theta - 1) - cos 2m cos 2 theta = -2 sin^2 m sin^2 theta,
so the copy is the first walker read every second tick only without mass. Everything here is read off the ticks'
eigenvalues; the formulas only pick which eigenvalue is which branch.
Put in: nothing here (masses and momenta are sample points).
"""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def _nearest_phase(matrix, target: float) -> float:
    phases = np.angle(np.linalg.eigvals(np.asarray(matrix)))
    return float(phases[np.argmin(np.abs(phases - target))])


def _wrap(x: float) -> float:
    return math.remainder(x, alphabet.turn())


def _samples(n: int = 12, seed: int = 2859):
    rng = np.random.default_rng(seed)
    return [rng.uniform(-1, 1, 3) for _ in range(n)]


def theta_from_tick(k: Sequence[float]) -> float:
    from physics.observer.quantum import walk
    return _nearest_phase(walk.tick(k), walk.theta_of(k))


def omega_from_tick(k: Sequence[float]) -> float:
    from physics.observer.quantum import walk
    return _nearest_phase(walk.tick(k), math.acos(walk.cos_omega(k)))


def massless_residual() -> float:
    """the largest |2 theta(k) - omega(2 k)| (mod a full turn), both read off one hand's tick"""
    return max(abs(_wrap(2 * theta_from_tick(k) - omega_from_tick(2 * k))) for k in _samples())


def _massive_pair(k: np.ndarray, m: float) -> tuple[float, float, float]:
    """(Theta(k) of the mass-m tick, Omega(2 k) of the mass-2m tick, theta(k) of the massless tick)"""
    from physics.observer.quantum import walk
    theta = theta_from_tick(k)
    big_theta = _nearest_phase(walk.mass_tick(k, m), math.acos(math.cos(m) * math.cos(theta)))
    omega2 = omega_from_tick(2 * k)
    big_omega = _nearest_phase(walk.mass_tick(2 * k, 2 * m), math.acos(math.cos(2 * m) * math.cos(omega2)))
    return big_theta, big_omega, theta


def massive_identity_residual() -> float:
    """the largest |cos 2 Theta(k) - cos Omega_2m(2 k) + 2 sin^2 m sin^2 theta(k)| over sampled k and m"""
    worst = 0.0
    rng = np.random.default_rng(28590)  # number: a seed
    for k in _samples():
        m = float(rng.uniform(0.2, 0.7))  # number: sample mass angles
        big_theta, big_omega, theta = _massive_pair(k, m)
        lhs = math.cos(2 * big_theta) - math.cos(big_omega)
        worst = max(worst, abs(lhs + 2 * math.sin(m) ** 2 * math.sin(theta) ** 2))
    return worst


def massive_gap(m: float = 0.7, size: float = 0.3, direction=(1, 2, 3)) -> float:  # number: a sample mass angle
    """|cos 2 Theta(k) - cos Omega_2m(2 k)| at one sample point"""
    d = np.asarray(direction, dtype=float)
    k = size * d / np.linalg.norm(d)
    big_theta, big_omega, _ = _massive_pair(k, m)
    return abs(math.cos(2 * big_theta) - math.cos(big_omega))
