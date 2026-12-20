"""Which of a root and its opposite: the signs the math provides (run 2722; tests/machine/test_hidden_choices.py).

The raster needs one sign per root, odd under a -> -a (modem.screen.raster._SIGN): the meeting 'light' starts a matter chronon
with the light -sign(a) u2 hidden. Where the labels give a charge the sign is the charge's. On the 46 neutral roots it
is the positive system's:

    sign(a) = sgn Q(a)         Q(a) != 0
    sign(a) = -sgn ht(a)       Q(a) = 0,      ht(a) = <a, rho> = the sum of a's coefficients on the simple roots.

Why the positive system is no further choice: the reflections s_1..s_8 of the tick fix the simple roots up to one sign
for all of them (eps_k a_k is a simple system only if eps_k <a_k, a_l> <= 0 on every edge of the connected diagram), and
the hop g(a) = <w a, theta> reads theta, the highest root of exactly one of the two systems. The minus sign is the one
e8.ROOTS' sorted listing gave (the negative root of a pair is listed first), kept so the raster does what it did; with
"positive charge hides -u2" it is a convention of the same kind (which light goes with +1), seen by nothing on the
raster's pixels (test_the_rasters_picture_does_not_see_the_choice).

The other readings that tell a neutral root from its opposite, for comparison: the day sum f = <a, b> = -6Y (one sign
on a whole ring, nonzero only on the 20 L and Lbar roots), and the first nonzero of the day's bits from tick 0 (nonzero
on every root, but not one sign along a ring).
"""
from __future__ import annotations

import itertools

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.machine import tick
from physics.modem import readout
from physics.modem.day_sums import day_sum


def heights() -> NDArray[np.int64]:
    """ht(a) = <a, rho>: the sum of a's coefficients on the simple roots, for every root of e8.ROOTS (theta: 29)."""
    return np.array([sum(r) for r in e8.ROOTS], dtype=np.int64)


def simple_sign_choices() -> list[tuple[int, ...]]:
    """The signs eps (one for each simple root, in sorted order) for which eps_k a_k is a simple system: pairwise
    products <= 0 and every root a combination of one sign. For E8's connected diagram: all -1 and all +1."""
    out: list[tuple[int, ...]] = []
    for eps in itertools.product((-1, 1), repeat=8):
        e = np.array(eps, dtype=np.int64)
        pairwise = all(eps[k] * eps[l] * int(e8.CARTAN[k, l]) <= 0 for k in range(8) for l in range(8) if k != l)
        one_sign = all(min(c) >= 0 or max(c) <= 0 for c in (np.array(r, dtype=np.int64) * e for r in e8.ROOTS))
        if pairwise and one_sign:
            out.append(eps)
    return out


def theta_is_dominant(eps: tuple[int, ...]) -> bool:
    """theta is positive and dominant for the simple system eps_k a_k: <theta, eps_k a_k> >= 0 for every k and theta a
    combination of the eps_k a_k with coefficients >= 0."""
    th = np.array(e8.THETA, dtype=np.int64)
    pairings = th @ e8.CARTAN
    return all(eps[k] * int(pairings[k]) >= 0 for k in range(8)) and all(eps[k] * int(th[k]) >= 0 for k in range(8))


def day_sums() -> NDArray[np.int64]:
    """f(a) = <a, b>, the day's bits added (modem.day_sums.day_sum; f = -6Y): the same on every root of a ring of the tick."""
    return np.array([day_sum(r) for r in e8.ROOTS], dtype=np.int64)


def first_bit_signs() -> NDArray[np.int64]:
    """The sign of the first nonzero of the thirty bits g_t = <w^t a, theta>, t = 0..29, from tick 0."""
    out = np.zeros(len(e8.ROOTS), dtype=np.int64)
    for i, r in enumerate(e8.ROOTS):
        g = [x for x in readout.bits(r) if x != 0]
        out[i] = int(np.sign(g[0])) if g else 0
    return out


def sign_table() -> NDArray[np.int8]:
    """One sign per root of e8.ROOTS, odd under a -> -a: sgn Q(a) where the labels give a charge, else -sgn ht(a)."""
    from physics.modem import kind as particles
    ht = heights()
    q = [particles.particle(r).charge for r in e8.ROOTS]
    return np.array([int(np.sign(float(q[i]))) if q[i] != 0 else -int(np.sign(ht[i])) for i in range(len(e8.ROOTS))],
                    dtype=np.int8)
