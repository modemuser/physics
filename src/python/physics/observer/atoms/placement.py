"""The electron's frames placed on the walk (run 2860).

The machine: the tick acts on the links (modem.stack.still_five.turned: n_1 -> n_2 -> n_3 -> n_1,
n_4 -> n_1 + n_2 + n_3 - n_4). A frame's landing (still_five.links_of) comes back after 1 or 2 ticks: the left
electron's (0, 0, 0, 1) and the neutrino's (1, 1, 1, -1) swap (period 2); the right electron's, two frames e + nu,
(1, 1, 1, 0), is kept (period 1).

The walk: one hand's tick at rest (observer.quantum.walk.tick(0) = Rev S8, symmetric) has eigenvalue +1 five times
(the omega and theta copies, two each, and the scalar) and -1 three times: a spin-one band, helicities +1, 0, -1 at
phases pi - theta, pi, pi + theta (J^2 = S^2/4 = 1/2 on all three; the spin-one triple of CRY-2093).
The mass (walk.mass_tick: W = (cos m - sin m K) U) keeps the two sectors apart at rest, K commuting with U(0). A
state of the phase-pi sector comes back after two steps.

The placement: a frame of period p goes to the sector whose states come back after p steps (p = 1: phase 0;
p = 2: phase pi). Its one assumption, counted: the walk's step keeps step in parity with the machine's tick (CRY-831:
a day is not thirty steps of the walk, so this is not derived).
"""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from physics.math import alphabet

PUT_IN: tuple[str, ...] = ("the walk's step keeps step in parity with the machine's tick",)
BORROWED_LAWS: tuple[str, ...] = ()

_MASS_ANGLE = 0.7  # number: a sample mass angle
_SIZE = 0.1
_DIRECTION = (1, 2, 3)


def _period(x: Sequence) -> int:
    from physics.modem.stack import still_five as F
    start = tuple(x)
    y = F.turned(start)
    for p in range(1, 13):  # number: exponents tried
        if tuple(y) == start:
            return p
        y = F.turned(y)
    raise ValueError("no period up to twelve")


def landing_periods() -> dict[str, set[int]]:
    """the periods under the tick of every left electron's, neutrino's (the seesaw's and the joining frames') and
    right electron's landing"""
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import still_five as F
    from physics.observer.nuclei import seesaws as S
    t = lambda r: tuple(int(x) for x in r)
    neutrinos = [t(S.neutrino(k)) for k in S.all_slots()] + [t(BH.joining_frame(a, b)) for a, b in BH.joins()]
    return {
        "left electron": {_period(F.links_of(t(r))) for r in BH.left()},
        "neutrino": {_period(F.links_of(r)) for r in neutrinos},
        "right electron": {_period(F.links_of(t(r))) for r in BH.right()},
    }


def _rest_tick() -> np.ndarray:
    from physics.observer.quantum import walk
    return np.asarray(walk.tick([0.0, 0.0, 0.0]), dtype=float)


def sectors_at_rest() -> dict[int, int]:
    """{0: how many eigenvalues +1, 1: how many -1} of one hand's tick at rest (the key: half turns)"""
    values = np.linalg.eigvals(_rest_tick())
    assert np.allclose(np.abs(np.abs(values.real) - 1), 0) and np.allclose(values.imag, 0)
    return {0: int(np.sum(values.real > 0)), 1: int(np.sum(values.real < 0))}


def mass_keeps_sectors() -> float:
    """the largest entry of [K, P_0], P_0 the projector on both hands' phase-zero sector at rest"""
    from physics.observer.quantum import walk
    u = np.asarray(walk.pair_tick([0.0, 0.0, 0.0]), dtype=float)
    p0 = (np.eye(16) + u) / 2  # number: u is symmetric with eigenvalues +-1
    k = np.asarray(walk.K_swap(), dtype=float)
    return float(np.abs(k @ p0 - p0 @ k).max())


def pi_sector_spin() -> list[float]:
    """J^2 of the walk's own generators on one hand's phase-pi sector: G_a = Q^T (dV/dk_a) Q / i, hermitian part,
    with V ~ -exp(i k.G) there"""
    from physics.observer.quantum import walk
    v0 = _rest_tick()
    values, vectors = np.linalg.eigh(v0)
    q = vectors[:, values < 0]
    h = 1e-6
    gens = []
    for a in range(3):
        e = [0.0, 0.0, 0.0]
        e[a] = h
        dv = (np.asarray(walk.tick(e), dtype=float) - np.asarray(walk.tick([-x for x in e]), dtype=float)) / (2 * h)
        g = q.T @ dv @ q / (-alphabet.i())
        gens.append((g + g.conj().T) / 2)
    cas = sum(g @ g for g in gens)
    return sorted(round(float(x), 2) + 0.0 for x in np.linalg.eigvalsh(cas))


def _massive_pi_phases(m: float = _MASS_ANGLE, size: float = _SIZE) -> tuple[np.ndarray, float]:
    from physics.observer.quantum import walk
    d = np.asarray(_DIRECTION, dtype=float)
    k = size * d / np.linalg.norm(d)
    phases = np.angle(np.linalg.eigvals(walk.mass_tick(k, m)))
    big_theta = math.acos(math.cos(m) * math.cos(walk.theta_of(k)))
    return phases, alphabet.half_turn() - big_theta


def pi_sector_massive_counts() -> tuple[int, int]:
    """(states at +(pi - Theta), at -(pi - Theta)) of the massive tick at small momentum"""
    phases, target = _massive_pi_phases()
    return int(np.sum(np.abs(phases - target) < 1e-9)), int(np.sum(np.abs(phases + target) < 1e-9))


def pi_sector_spin_value() -> float:
    """s from J^2 on the phase-pi sector, the generators being S/2 there as on the phase-zero pocket: S^2 = 4 J^2"""
    import statistics
    s2 = 4 * statistics.mean(pi_sector_spin())
    return (math.sqrt(1 + 4 * s2) - 1) / 2


def placed(name: str) -> tuple[float, int]:
    """(the spin of the sector the frame lands on, its states at positive energy at small momentum, read in the
    frame's own period): period 1 -> the phase-zero sector, spin one half, the omega and theta copies, two each;
    period 2 -> the phase-pi sector, read every second step"""
    (p,) = landing_periods()[name]
    if p == 1:
        from physics.observer.atoms import in_levels
        return 0.5, sum(in_levels.branch_states(b)[0] for b in ("omega", "theta"))
    return pi_sector_spin_value(), pi_sector_massive_counts()[1]


def placed_electron_states() -> int:
    """the spin-one-half states at positive energy the electron's frames land on, if one frame or two land on exactly one
    spin-one-half doublet; else the least such count found (0 when none lands on spin one half)"""
    counts = []
    for name in ("left electron", "right electron"):
        spin, n = placed(name)
        counts.append(n if abs(spin - 0.5) < 1e-6 else 0)
    return 2 if 2 in counts else min(counts)


def states_with_placement(n: int) -> int:
    from physics.observer.light import fock
    return fock.harmonic_count(n) * placed_electron_states()
