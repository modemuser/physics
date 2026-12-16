"""Renou's test of real against complex quantum theory, on the package's pairs (CRY-854, CRY-857; established H-012).

The network (Renou et al., Nature 600, 625 (2021), arXiv:2101.10873): two independent sources, the first sending a
pair to Alice and Bob, the second to Bob and Charlie. Bob holds two chronons, B1 from the first pair and B2 from the
second, and reads them by a four-outcome Bell-state measurement b = (b1, b2); Alice reads her chronon along one of three
directions x, Charlie his along one of six z, each outcome +-1. With S^b_xz = sum_{a,c} a c P(a, b, c | x, z),

    T_b = (-1)^b2 (S^b_11 + S^b_12) + (-1)^b1 (S^b_21 - S^b_22)
        + (-1)^b2 (S^b_13 + S^b_14) - (-1)^(b1+b2) (S^b_33 - S^b_34)
        + (-1)^b1 (S^b_25 + S^b_26) - (-1)^(b1+b2) (S^b_35 - S^b_36),          T = sum_b T_b.

Complex quantum theory reaches 6 sqrt2; a real quantum model at most the published bound (config renou_real_bound).

Everything here is the package's own (observer.quantum.singlet):
  - each source sends the package's pair: the event of two's difference channel on the chronons 1 and e_y, kept by the
    one i inside the pair (singlet.pair, config one_i);
  - a reading along a unit direction n is A_n = -L(e_x) R(n), the Hopf square's direction (singlet.reading). Alice
    reads along the chronon's three units: Z along e_x (the modem's u = omega - alpha, the diagonal of the complex
    form), X along e_z (the rebit's second reading, quantum.A at a quarter of a half turn), Y along e_y (the direction
    only the one i reads, CRY-2037 H); Charlie along (n_i + n_j)/sqrt2 and (n_i - n_j)/sqrt2 for ij = ZX, ZY, XY;
  - Bob's measurement is the paper's naming of the Bell states read as a measurement: the joint reading of Z x Z
    and X x X on his two chronons (they commute: orthogonal readings anticommute), outcome b where
    (-1)^b2 = Z x Z and (-1)^b1 = X x X, M_b = (1 + (-1)^b2 Z x Z)(1 + (-1)^b1 X x X)/4: real projectors adding to
    one, the same in both runs. Where B1 and B2 share one i, Pi_same = (1 - L_B1 L_B2)/2, M_b is the complex line of
    one Bell state, and the four Bell states are the package's pair turned by Alice's readings on its first chronon:
    w = pair, (Z x 1) pair, (X x 1) pair, (Y x 1) pair, each labelled by its own signs (bell_states). On the
    opposite sector M_b is the same reading of the conjugate line.

The two runs differ only in the field over which the two pairs are combined:
  - "complex" (one i for all walkers, CRY-857): the product of the pairs kept where B1 and B2 share one i,
    Pi_same (pair x pair), normalised: the complex tensor product, realified. It lies in Pi_same, where the
    completion of Bob's measurement is not seen.
  - "real": the product of the pairs over the real numbers, pair x pair. A real strategy (real state, real symmetric
    readings, real projectors), so Renou's theorem bounds it.

PUT IN (config): one_i (CRY-857): the default field of combination ("complex" when one_i is on).
BORROWED (config): law_born_rule (found: the share of an outcome is psi^T M psi); renou_real_bound (the published
numerical upper bound on T for real quantum theory).
Not shown: that real quantum theory cannot do better than the bound (the paper's theorem, borrowed), nor the best real
score (the bound's tightness is open in the paper); the score of the "real" run is that of this one real strategy.
Tests: tests/observer/quantum/test_real_vs_complex.py.
"""
from __future__ import annotations

import math
from typing import Optional

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.observer.quantum import singlet

BORROWED_LAWS: tuple[str, ...] = ("law_born_rule", "renou_real_bound")

Mat = NDArray[np.float64]
ONE, EX, EY, EZ = alphabet.CHRONON_UNITS
FIELDS = ("complex", "real")


def _direction(unit: tuple) -> NDArray[np.float64]:
    """A chronon unit's imaginary part as a direction of the Hopf square's space."""
    return np.asarray(unit[1:], dtype=np.float64)


def directions() -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """Alice's three directions, in the paper's order Z, X, Y: e_x (the modem's u), e_z (the rebit's second reading),
    e_y (read only with the one i)."""
    return _direction(EX), _direction(EZ), _direction(EY)


def alice_readings() -> tuple[Mat, Mat, Mat]:
    """Alice's readings x = 1, 2, 3: A_n along Z, X, Y."""
    return tuple(singlet.reading(n) for n in directions())


def charlie_readings() -> tuple[Mat, ...]:
    """Charlie's readings z = 1..6: along (n_i + n_j)/sqrt2 and (n_i - n_j)/sqrt2 for ij = ZX, ZY, XY (the paper's
    D_ij, E_ij)."""
    z, x, y = directions()
    out = []
    for ni, nj in ((z, x), (z, y), (x, y)):
        out += [singlet.reading((ni + nj) / math.sqrt(2)), singlet.reading((ni - nj) / math.sqrt(2))]
    return tuple(out)


def _one_i() -> Mat:
    """The chronon's i, L(e_x), on one chronon."""
    return singlet.left(EX)


def bell_states() -> dict[tuple[int, int], NDArray[np.float64]]:
    """The four Bell states on (B1, B2) where the two chronons share one i: the package's pair turned by Alice's
    readings on its first chronon, each labelled b = (b1, b2) by its own signs (-1)^b2 = <Z x Z>, (-1)^b1 = <X x X>
    (the paper's naming of the Bell states)."""
    pair = singlet.pair()
    eye = np.eye(len(ONE))
    Z, X, _ = alice_readings()
    out = {}
    for turn in (eye, *alice_readings()):
        w = np.kron(turn, eye) @ pair
        zz, xx = float(w @ np.kron(Z, Z) @ w), float(w @ np.kron(X, X) @ w)
        b = (int(round((1 - xx) / 2)), int(round((1 - zz) / 2)))
        assert abs(abs(zz) - 1) < 1e-12 and abs(abs(xx) - 1) < 1e-12 and b not in out, (zz, xx)
        out[b] = w
    return dict(sorted(out.items()))


def complex_line(w: NDArray[np.float64]) -> Mat:
    """The projector on the complex line of a unit w for the one i of B1: w w^T + (L w)(L w)^T, L = L(e_x) x 1."""
    iw = np.kron(_one_i(), np.eye(len(ONE))) @ w
    return np.outer(w, w) + np.outer(iw, iw)


def bob_measurement() -> dict[tuple[int, int], Mat]:
    """Bob's four-outcome Bell-state measurement on (B1, B2): the joint reading of Z x Z and X x X,
    M_b = (1 + (-1)^b2 Z x Z)(1 + (-1)^b1 X x X)/4. Real projectors adding to one."""
    Z, X, _ = alice_readings()
    zz, xx = np.kron(Z, Z), np.kron(X, X)
    one = np.eye(len(zz))
    return {(b1, b2): (one + (-1) ** b2 * zz) @ (one + (-1) ** b1 * xx) / 4 for b1 in (0, 1) for b2 in (0, 1)}


def shared_i_projection() -> Mat:
    """Pi_same on the whole network (A, B1, B2, C): (1 - L_B1 L_B2)/2 on Bob's two chronons, where they share one i."""
    eye = np.eye(len(ONE))
    i = _one_i()
    same = (np.eye(len(ONE) ** 2) - np.kron(i, i)) / 2
    return np.kron(np.kron(eye, same), eye)


def _field(field: Optional[str]) -> str:
    if field is None:
        return "complex" if config.get("one_i") else "real"
    if field not in FIELDS:
        raise ValueError(f"field: {field!r}")
    return field


def combined(field: Optional[str] = None) -> NDArray[np.float64]:
    """The two pairs combined, on (A, B1, B2, C): over the real numbers, pair x pair; over the complex numbers (one i
    for all walkers), pair x pair kept where B1 and B2 share one i, normalised. Default: config one_i.
    ansatz: one_i"""
    pair = singlet.pair()
    state = np.kron(pair, pair)
    if _field(field) == "complex":
        state = shared_i_projection() @ state
        state = state / np.linalg.norm(state)
    return state


def correlators(field: Optional[str] = None) -> dict[tuple[int, int], NDArray[np.float64]]:
    """S^b_xz = psi^T (A_x x M_b x C_z) psi for x = 1..3, z = 1..6 (Born's rule as a quadratic form), as a 3 x 6 table
    per b (index 0 is setting 1)."""
    n = len(ONE)
    psi = combined(field).reshape(n, n * n, n)
    A, C = alice_readings(), charlie_readings()
    out = {}
    for b, M in bob_measurement().items():
        out[b] = np.array([[float(np.einsum("abc,ad,be,cf,def->", psi, Ax, M, Cz, psi)) for Cz in C] for Ax in A])
    return out


def outcome_shares(field: Optional[str] = None) -> dict[tuple[int, int], float]:
    """P(b) = psi^T (1 x M_b x 1) psi."""
    n = len(ONE)
    psi = combined(field).reshape(n, n * n, n)
    return {b: float(np.einsum("abc,be,aec->", psi, M, psi)) for b, M in bob_measurement().items()}


def score(field: Optional[str] = None) -> float:
    """Renou's T = sum_b T_b on the package's network, the two pairs combined over the given field."""
    total = 0.0
    for (b1, b2), S in correlators(field).items():
        s = lambda x, z: S[x - 1, z - 1]
        p1, p2, p12 = (-1) ** b1, (-1) ** b2, (-1) ** (b1 + b2)
        total += (p2 * (s(1, 1) + s(1, 2)) + p1 * (s(2, 1) - s(2, 2))
                  + p2 * (s(1, 3) + s(1, 4)) - p12 * (s(3, 3) - s(3, 4))
                  + p1 * (s(2, 5) + s(2, 6)) - p12 * (s(3, 5) - s(3, 6)))
    return total


def real_bound() -> float:
    """The published upper bound on T for real quantum theory (config renou_real_bound)."""
    return config.get("renou_real_bound")
