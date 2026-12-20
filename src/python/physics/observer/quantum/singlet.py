"""The singlet's correlation -a.b, read at a meeting through the modem's Hopf square (run 2220, CRY-2037).

A chronon is a quaternion q = q0 + q1 e_x + q2 e_y + q3 e_z (physics.math.alphabet, Hamilton's product chronon_product), in
its complex form q = (q0 + q1 i) + (q2 + q3 i) e_y with the chronon's i = e_x acting on the left. Everything here is a
table of whole numbers built from chronon_product, acting on the four numbers of a chronon:

    L(p) q = p q,   R(p) q = q p                                         (left and right products)
    the Hopf square   h(q) = Im(conj(q) e_x q),  |h| = |q|^2,  h_x = (q0^2 + q1^2) - (q2^2 + q3^2) = omega - alpha = u
    the reading along a unit direction n:  A_n = -L(e_x) R(n),  A_n^T = A_n,  A_n^2 = 1,  <q, A_n q> = h(q).n
    a turn  q -> q conj(g)  turns h by g . g^-1 (two to one: a sphere turn by an angle is a chronon turn by half of it)

The pair at a meeting is the event of two's difference channel on two chronons,

    D(q1, q2) = (q1 x q2 - q2 x q1)/sqrt2,

taken on the chronons 1 and e_y (the complex form's two parts) and kept by the one i: the part with
(L(e_x) x 1) D = (1 x L(e_x)) D, the projection (1 - L(e_x) x L(e_x))/2, normalised. Turning both chronons by one g
leaves it as it is, so the law depends on a.b alone. Read along a and b by Born's rule as a quadratic form
(observer.quantum.born: the share of an outcome is r^T M r, here pair^T (Pi_a^x x Pi_b^y) pair with Pi_n^x = (1 + x A_n)/2):

    P(x, y | a, b) = (1 - x y a.b)/4,     E(a, b) = sum x y P = -a.b      (Bell 1964)

The rebit (quantum.A, quantum.PSI, CRY-100) is this chain on the chronons 1 and e_y alone: its observable A(a) is the
reading along cos 2a e_x + sin 2a e_z (the Hopf square doubles the angle: a polarisation angle a is a spin direction
at 2a), and PSI is the difference channel with the first chronon turned by the half turn J = R(e_y); its
cos 2(a - b) is -a.b at the sphere angle 2(a - b), the first direction turned half round e_y.

PUT IN (config):
  - one_i: the two chronons share the chronon's i (CRY-857, adopted 2 Dec): the pair is kept on
    (L(e_x) x 1) D = (1 x L(e_x)) D. Without it (one_i False) the pair is D over the real numbers and
    E(a, b) = -a_x b_x - a_z b_z: the direction e_y is dead (CRY-2037 H).
  - reading_direction_is_hopf_image: a direction of E12's space is the Hopf image of the reading chronon, by the same
    turn of axes at both ends (CRY-2037 put-in 1). Its value names the far end's axes: "the same at both ends", or "a
    mirror at the far end" (then E = -a_x b_x + a_y b_y - a_z b_z).
Found and used: Born's rule (config law_born_rule, observer.quantum.born). The meeting itself, where the two are read, is
QUA-089's (settings are far turns, the reading one meeting): adopted, not derived here.
Tests: tests/observer/quantum/test_singlet.py.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config

BORROWED_LAWS: tuple[str, ...] = ("law_born_rule",)

Mat = NDArray[np.float64]
ONE, EX, EY, EZ = alphabet.CHRONON_UNITS


def _conj(q: Sequence[Any]) -> tuple:
    return (q[0], -q[1], -q[2], -q[3])


def left(p: Sequence[Any]) -> Mat:
    """L(p): the 4 x 4 table of q -> p q (whole numbers for a unit p)."""
    return np.array([alphabet.chronon_product(p, u) for u in alphabet.CHRONON_UNITS], dtype=np.float64).T


def right(p: Sequence[Any]) -> Mat:
    """R(p): the 4 x 4 table of q -> q p."""
    return np.array([alphabet.chronon_product(u, p) for u in alphabet.CHRONON_UNITS], dtype=np.float64).T


def hopf(q: Sequence[Any]) -> tuple:
    """The Hopf square h(q) = Im(conj(q) e_x q), as (e_x, e_y, e_z) parts; exact on whole numbers, Fractions and sympy
    symbols. Its e_x part is the modem's u = omega - alpha of the complex form's two parts."""
    s = alphabet.chronon_product(alphabet.chronon_product(_conj(q), EX), q)
    return tuple(s[1:])


def reading(n: Sequence[float]) -> Mat:
    """A_n = -L(e_x) R(n): the reading along the unit direction n, a symmetric involution with <q, A_n q> = h(q).n."""
    return -left(EX) @ right((0, *n))


def turn(g: Sequence[float]) -> Mat:
    """The turn q -> q conj(g) of a chronon by a unit chronon g: h turns by g . g^-1."""
    return right(_conj(g))


def difference(q1: Sequence[Any], q2: Sequence[Any]) -> Mat:
    """The event of two's difference channel on two chronons, (q1 x q2 - q2 x q1)/sqrt2, as 16 numbers (q1's index
    first)."""
    a, b = np.asarray(q1, dtype=np.float64), np.asarray(q2, dtype=np.float64)
    return (np.kron(a, b) - np.kron(b, a)) / math.sqrt(2)


def _far_axes() -> Mat:
    """The far end's axes under the put-in reading_direction_is_hopf_image."""
    how = config.get("reading_direction_is_hopf_image")
    if how == "the same at both ends":
        return np.eye(3)
    if how == "a mirror at the far end":
        return np.diag([1.0, -1.0, 1.0])
    raise ValueError(f"reading_direction_is_hopf_image: {how!r}")


def _pair_counts() -> tuple[list[Fraction], Fraction]:
    """The pair before normalising, exact: q1 x q2 - q2 x q1 on the chronons 1 and e_y (whole numbers), kept by the one
    i when it is put in (config one_i) as (w - (L(e_x) x L(e_x)) w)/2 (halves); and its squared length."""
    q1, q2 = ONE, EY
    w = [Fraction(q1[i] * q2[j] - q2[i] * q1[j]) for i in range(len(q1)) for j in range(len(q2))]
    if config.get("one_i"):
        i_i = np.kron(left(EX), left(EX)).astype(np.int64)
        w = [(w[k] - sum(int(i_i[k, j]) * w[j] for j in range(len(w)))) / 2 for k in range(len(w))]
    return w, sum(c * c for c in w)


def pair() -> Mat:
    """The pair at the meeting: the difference channel on the chronons 1 and e_y, kept by the one i when it is put in
    (config one_i), normalised.
    ansatz: one_i"""
    w, n2 = _pair_counts()
    return np.array([float(c) for c in w], dtype=np.float64) / math.sqrt(n2)


def joint(a: Sequence[float], b: Sequence[float]) -> dict[tuple[int, int], float]:
    """Born's rule at the meeting: P(x, y | a, b) = pair^T (Pi_a^x x Pi_b^y) pair, Pi_n^x = (1 + x A_n)/2.
    ansatz: reading_direction_is_hopf_image"""
    psi = pair()
    A, B = reading(a), reading(_far_axes() @ np.asarray(b, dtype=np.float64))
    one = np.eye(4)
    out = {}
    for x in (1, -1):
        for y in (1, -1):
            M = np.kron((one + x * A) / 2, (one + y * B) / 2)
            out[(x, y)] = float(psi @ M @ psi)
    return out


def correlation(a: Sequence[float], b: Sequence[float]) -> float:
    """E(a, b) = sum x y P(x, y | a, b): -a.b with the put-ins as given."""
    return sum(x * y * p for (x, y), p in joint(a, b).items())


def meeting_share(qa: Sequence[Any], qb: Sequence[Any]) -> Any:
    """|<q_A x q_B, pair>|^2, Born's rule at the meeting for two chronons q_A, q_B read as they are. With the one i the
    product is read in the complex form, u = q_A x q_B against the pair and against the pair turned by i,
    2 ((u.pair)^2 + (u.(L(e_x) x 1) pair)^2) (the 2: the complex product's length over its one-i part's); without it
    (u.pair)^2. Exact on whole numbers, Fractions and sympy symbols (the pair's numbers are halves)."""
    w, n2 = _pair_counts()
    u = [x * y for x in qa for y in qb]
    r = sum(c * x for c, x in zip(w, u))
    if not config.get("one_i"):
        return r * r / n2
    turned = np.kron(left(EX), np.eye(len(qa))).astype(np.int64)
    iw = [sum(int(turned[k, j]) * w[j] for j in range(len(w))) for k in range(len(w))]
    s = sum(c * x for c, x in zip(iw, u))
    return 2 * (r * r + s * s) / n2
