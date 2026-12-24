"""The jumping electron (run 2858): the two-halves picture tested.

The electron is never in one place; it jumps back and forth between itself and the neutrino. Three readings:

  on the walk (observer.quantum.walk.mass_tick): at rest W = (cos m - sin m K) U(0), U(0) symmetric, so K keeps U(0)'s
      states with eigenvalue 1 and, with K^2 = -1, w^t psi = cos(m t) psi - sin(m t) K psi: begun in the left hand, the
      right-hand weight is sin^2(m t), the trembling between hands at the rate of the mass;
  on the machine (modem.stack.both_hands): every left electron and each of its three right partners differ by a
      neutrino frame, and both hands have charge -1 (ONE-580): the jump goes through a neutrino and keeps the charge;
  on the links (modem.stack.still_five.turned): the tick carries the electron's landing (0, 0, 0, 1) to the
      neutrino's (1, 1, 1, -1) and back, so against a fixed charge ray the landing reads -1, 0, -1, 0; against the ray
      turned with it, always -1.

And for the atom: whether the jumping carries a state from one branch of the walk (ONE-589) to the other.
Put in: nothing here (masses, momentum and ticks are sample points).
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()


def hand_jumping_residual(masses=(0.3, 0.7, 1.2), ticks: int = counts.DAY) -> float:  # number: sample mass angles
    """the largest |right-hand weight - sin^2(m t)| for a rest state begun in the left hand"""
    from physics.observer.quantum import walk
    v0 = np.asarray(walk.tick([0.0, 0.0, 0.0], walk.L), dtype=float)
    values, vectors = np.linalg.eigh((v0 + v0.T) / 2)
    phi = vectors[:, np.argmax(values)]
    assert abs(values.max() - 1) < 1e-12 and np.allclose(v0 @ phi, phi)
    worst = 0.0
    for m in masses:
        w = np.asarray(walk.mass_tick([0.0, 0.0, 0.0], m), dtype=float)
        psi = np.concatenate([phi, np.zeros(8)])
        for t in range(ticks + 1):
            right = float(np.sum(np.abs(psi[8:]) ** 2))
            worst = max(worst, abs(right - math.sin(m * t) ** 2))
            psi = w @ psi
    return worst


def jumps_through_neutrinos() -> tuple[int, bool, bool]:
    """(how many left-right joins, every joining frame a neutrino with charge 0, every hand charge -1)"""
    from physics.modem import kind as K
    from physics.modem.stack import both_hands as BH
    from physics.observer import light
    joins = BH.joins()
    neutrinos = all(K.particle(BH.joining_frame(a, b)).kind == K.particle(_a_neutrino()).kind
                    and Fraction(light.light_charge(BH.joining_frame(a, b))) == 0 for a, b in joins)
    charges = all(Fraction(light.light_charge(r)) == -1 for a, b in joins for r in (a, b))
    return len(joins), neutrinos, charges


def _a_neutrino() -> tuple[int, ...]:
    from physics.observer.nuclei import seesaws as S
    return tuple(int(x) for x in S.neutrino(S.all_slots()[0]))


def landing_over_ticks(ticks: int) -> tuple[list[int], list[int]]:
    """(the charge of the electron's landing tick by tick against the fixed ray, against the ray turned with it)"""
    from physics.modem.stack import still_five as F
    x, ray = (0, 0, 0, 1), F.NEUTRAL_LIGHT
    fixed, turned = [], []
    for _ in range(ticks):
        fixed.append(int(F.link_form(F.NEUTRAL_LIGHT, x) / 3))
        turned.append(int(F.link_form(ray, x) / 3))
        x, ray = F.turned(x), F.turned(ray)
    return fixed, turned


def weight_moved_between_branches(m: float = 0.7, size: float = 0.3, direction=(1, 2, 3), ticks: int = 1000) -> float:  # number: a sample mass angle
    """the most weight a state begun on the omega branch's positive doublet ever has on the theta branch's"""
    from physics.observer.quantum import walk
    d = np.asarray(direction, dtype=float)
    k = size * d / np.linalg.norm(d)
    values, vectors = np.linalg.eig(walk.mass_tick(k, m))
    phase = np.angle(values)
    om = math.acos(math.cos(m) * walk.cos_omega(k))
    th = math.acos(math.cos(m) * math.cos(walk.theta_of(k)))
    qo, _ = np.linalg.qr(vectors[:, np.abs(phase - om) < 1e-11])
    qt, _ = np.linalg.qr(vectors[:, np.abs(phase + 0 - th) < 1e-11])
    assert qo.shape[1] == 2 and qt.shape[1] == 2
    w = np.asarray(walk.mass_tick(k, m), dtype=complex)
    psi = qo[:, 0]
    most = 0.0
    for _ in range(ticks):
        psi = w @ psi
        most = max(most, float(np.sum(np.abs(qt.conj().T @ psi) ** 2)))
    return most
