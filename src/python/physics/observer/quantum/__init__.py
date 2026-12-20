"""Quantum identities of the walk's pair: the real qubit (rebit) and Bell's value, Tsirelson's bound for symmetric involutions,
the Margolus-Levitin saturation, no cloning, the Sorkin identity.  Paper, Part II section 4 and Part III section 2.

Rebit [L CRY-100]: J = [[0,-1],[1,0]], Z = diag(1,-1), A(a) = cos 2a Z + sin 2a J Z, psi = (e0 x e0 + e1 x e1)/sqrt 2:
    <psi, A(a) x A(b) psi> = cos 2(a - b),  CHSH = 2 sqrt 2 at (0, pi/4; pi/8, -pi/8),  |CHSH| <= 2 sqrt 2 for all symmetric involutions [L CRY-097].
"""
from __future__ import annotations

import itertools
import math
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet

BORROWED_LAWS: tuple[str, ...] = ("law_born_rule",)

J: NDArray[np.float64] = np.array([[0., -1.], [1., 0.]], dtype=np.float64)
Zp: NDArray[np.float64] = np.array([[1., 0.], [0., -1.]], dtype=np.float64)
PSI: NDArray[np.float64] = np.array([1., 0., 0., 1.], dtype=np.float64) / math.sqrt(2)


def A(a: float) -> NDArray[np.float64]:
    """Observable cos 2a Z + sin 2a J Z (a symmetric involution)."""
    return math.cos(2 * a) * Zp + math.sin(2 * a) * (J @ Zp)


def correlation(a: float, b: float) -> float:
    return float(PSI @ np.kron(A(a), A(b)) @ PSI)


def chsh(a: float, a2: float, b: float, b2: float) -> float:
    return correlation(a, b) + correlation(a, b2) + correlation(a2, b) - correlation(a2, b2)


def local_bound() -> int:
    """Largest |CHSH| over the 16 deterministic +-1 assignments: 2."""
    best = 0
    for a, a2, b, b2 in itertools.product((1, -1), repeat=4):
        best = max(best, abs(a * b - a * b2 + a2 * b + a2 * b2))
    return best


def random_symmetric_involution(d: int, rng: np.random.Generator) -> NDArray[np.float64]:
    q_mat, _ = np.linalg.qr(rng.normal(size=(d, d)))
    choice_fn: Any = getattr(rng, "choice")
    signs: NDArray[np.float64] = choice_fn([-1.0, 1.0], size=d)
    return (q_mat * signs) @ q_mat.T


def max_chsh_random(d: int = 4, trials: int = 3000, seed: int = 0) -> float:
    """Largest |CHSH| over random symmetric involutions A, A' on R^d, B, B' on R^d and a random unit state on R^d x R^d (and the
    best state of each draw: the top singular value of the CHSH operator).  Tsirelson: never above 2 sqrt 2."""
    rng = np.random.default_rng(seed)
    best = 0.0
    for _ in range(trials):
        A1, A2, B1, B2 = (random_symmetric_involution(d, rng) for _ in range(4))
        s_op = np.kron(A1, B1) + np.kron(A1, B2) + np.kron(A2, B1) - np.kron(A2, B2)
        best = max(best, float(np.max(np.abs(np.linalg.eigvalsh(s_op)))))
    return best


def no_signalling_defect(d: int = 4, seed: int = 0) -> float:
    """<(1 x U) psi, (A x 1)(1 x U) psi> - <psi, (A x 1) psi> for a random real psi, symmetric A, orthogonal U [L CRY-098]."""
    rng = np.random.default_rng(seed)
    psi = rng.normal(size=d * d)
    psi = psi / math.sqrt(float((psi * psi).sum()))
    am = rng.normal(size=(d, d))
    am = am + am.T
    u_mat, _ = np.linalg.qr(rng.normal(size=(d, d)))
    x_vec = np.kron(np.eye(d, dtype=np.float64), u_mat) @ psi
    return float(x_vec @ np.kron(am, np.eye(d, dtype=np.float64)) @ x_vec - psi @ np.kron(am, np.eye(d, dtype=np.float64)) @ psi)


def margolus_levitin_overlap(m: float, t: float) -> float:
    """|<psi, exp(-iHt) psi>| for the equal superposition of the two levels -m and +m: |cos(m t)|."""
    I = alphabet.i()  # the chronon's i
    e0 = np.exp(-I * (-m) * t)
    e1 = np.exp(-I * m * t)
    return float(abs(0.5 * (e0 + e1)))


def sorkin_I3(a1: complex, a2: complex, a3: complex, power: int = 2) -> complex:
    """I_3 = P_123 - P_12 - P_13 - P_23 + P_1 + P_2 + P_3 with P_S = |sum_{i in S} a_i|^power.  Zero for power 2 (Born)."""
    def _prob(*xs: complex) -> float:
        return float(abs(sum(xs)) ** power)
    return _prob(a1, a2, a3) - _prob(a1, a2) - _prob(a1, a3) - _prob(a2, a3) + _prob(a1) + _prob(a2) + _prob(a3)


def koide_Q(m1: float, m2: float, m3: float) -> float:
    return (m1 + m2 + m3) / (math.sqrt(m1) + math.sqrt(m2) + math.sqrt(m3)) ** 2


def koide_tau_from(me: float, mmu: float) -> float:
    """The tau mass that makes Q = 2/3 given e and mu: solves (me + mmu + x) 3 = 2 (sqrt me + sqrt mmu + sqrt x)^2 for the larger root."""
    s = math.sqrt(me) + math.sqrt(mmu)
    # with y = sqrt x:  3(me + mmu + y^2) = 2 (s + y)^2  ->  y^2 - 4 s y + 3(me + mmu) - 2 s^2 = 0
    c = 3 * (me + mmu) - 2 * s * s
    y = 2 * s + math.sqrt(4 * s * s - c)
    return y * y
