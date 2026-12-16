"""What the tick does to a chronon on the four links, and to a direction in the Cartan (run 2728; the machine's part).

A chronon hops by its bit on link t mod 4 and turns (modem.screen.raster):

    x_i(t + 1) = x_i(t) + g(w^t a_i) n_(t mod 4),     g(a) = <w a, theta>,                       (the hop, raster.HOP)

Here: the places of a few chronons under the free hop (places), which roots travel without ticking (moves_null,
null_movers: +-u2 only), the lift (T; 2x) of a move, the energy form W(E8) forces on the Cartan (energy,
invariant_forms_dimension: <v, v>, 2 on every root) and the frequencies the tick's eigenvalues give a direction
(frequencies, mean_frequency: nu in {0, 1/2, 1/3, 1/5, 2/5}).

Whether two chronons are at one place, and what a meeting makes, is the modem's (run 2743; the owner: the machine only
ticks): the one rule for light and bodies, how often chronons meet, and the found meeting are modem.screen.meeting_rule.
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.math.e8.bracket import clock_index
from physics.cache import freeze
from physics.math.counts import DAY, RANK, ROOT_COUNT
from physics.modem.screen import raster as E

PERIOD = 60                      # number: the hop's period on the four links, lcm(DAY, 4)
assert PERIOD == int(np.lcm(DAY, 4))


@lru_cache(maxsize=1)
def _period_paths() -> NDArray[np.int64]:
    """PATH[p, a, s]: the place on the four links after s = 0..PERIOD ticks of a chronon with root a sent out at a tick
    t = p mod 4. The hop's period closes the orbit: after PERIOD ticks the root is back (w^30 = 1) and so is the link
    (PERIOD = 0 mod 4), so PATH[p, a, PERIOD] = D60[p][a] and every later place is a whole number of periods on."""
    out = np.zeros((4, ROOT_COUNT, PERIOD + 1, 4), dtype=np.int64)
    for p in range(4):
        out[p] = _places_stepwise(range(ROOT_COUNT), PERIOD, p).transpose(1, 0, 2)
    assert (out[:, :, PERIOD] == E.D60).all()
    out.setflags(write=False)
    return out


def places(roots: Sequence[int], ticks: int, start: int = 0) -> NDArray[np.int64]:
    """x[t, i]: the place on the four links of chronon i (root index at tick `start`) after t ticks of the free hop, all
    sent out from one place at tick `start`. Read off one period: x(60 k + s) = k D60(a) + x(s) (_period_paths)."""
    r = np.array(roots, dtype=np.int64).reshape(-1)
    p = start % 4
    t = np.arange(ticks + 1)
    k, s = t // PERIOD, t % PERIOD
    path = _period_paths()[p][r]                                        # (n, PERIOD + 1, 4)
    x = path[:, s, :] + k[None, :, None] * E.D60[p][r].astype(np.int64)[:, None, :]
    return np.ascontiguousarray(x.transpose(1, 0, 2))


def _places_stepwise(roots: Sequence[int], ticks: int, start: int = 0) -> NDArray[np.int64]:
    """places, tick by tick (the reference the period table is read from and checked against)."""
    r = np.array(list(roots), dtype=np.int64)
    x = np.zeros((ticks + 1, len(r), 4), dtype=np.int64)
    for s in range(ticks):
        x[s + 1] = x[s]
        x[s + 1, :, (start + s) % 4] += E.HOP[r]
        r = E.TICK_PERM[r].astype(np.int64)
    return x


def moves_null(a: int, start: int = 0) -> bool:
    """A half that travels and does not tick: over a period its proper time is nought (T = links forward minus back = 0)
    and it moves in space."""
    d = E.D60[start % 4][a].astype(np.int64)
    return int(d.sum()) == 0 and bool((d @ E.SPACE2).any())


def null_movers() -> list[int]:
    """The roots that travel without ticking: by the hop alone, +-u2 (the W pair; the raster named them 'light' until run
    2731)."""
    return [a for a in range(ROOT_COUNT) if moves_null(a)]


def lifted(c: NDArray[Any]) -> tuple[int, NDArray[np.int64]]:
    """(T; 2x): lattice proper time (links forward minus back) and twice the space move (raster.SPACE2)."""
    c = np.asarray(c, dtype=np.int64)
    return int(c.sum()), c @ E.SPACE2


def energy(v: Any) -> Fraction:
    """The forced energy form: <v, v> (2 on every root)."""
    x = tuple(int(t) for t in np.asarray(v))
    return Fraction(e8.inner(x, x))


def invariant_forms_dimension() -> int:
    """The dimension of the symmetric forms X on the Cartan with g^T X g = X for the nine reflections (W(E8))."""
    idx = [(i, j) for i in range(RANK) for j in range(i, RANK)]
    rows = []
    for g in [np.array(s, dtype=np.int64) for s in e8.S]:
        for p, q in idx:
            row = []
            for i, j in idx:
                X = np.zeros((RANK, RANK), dtype=np.int64)
                X[i, j] = X[j, i] = 1
                row.append(int((g.T @ X @ g - X)[p, q]))
            rows.append(row)
    return len(idx) - int(np.linalg.matrix_rank(np.array(rows, dtype=np.float64)))


@lru_cache(maxsize=1)
def _frequency_projectors() -> Mapping[Fraction, NDArray[np.float64]]:
    """P_nu, the real projector on the Cartan onto the tick's eigenvalues e^(+-2 pi i nu), nu = m/DAY folded to [0, 1/2]."""
    w = E._w.astype(np.float64)
    vals, vecs = np.linalg.eig(w)
    inv = np.linalg.inv(vecs)
    out: dict[Fraction, NDArray[np.float64]] = {}
    for k, lam in enumerate(vals):
        m = clock_index(complex(lam), DAY)
        nu = Fraction(min(m, DAY - m), DAY)
        out[nu] = out.get(nu, np.zeros((RANK, RANK))) + np.real(np.outer(vecs[:, k], inv[k, :]))
    return freeze(out)


def frequencies(v: Any) -> dict[Fraction, Fraction]:
    """|P_nu v|^2 in E8's form for each frequency nu (turns a tick) the vector carries; exact to the form's rationals."""
    x = np.asarray(v, dtype=np.float64)
    out = {}
    for nu, p in _frequency_projectors().items():
        y = p @ x
        q = float(y @ E.C @ y)
        if abs(q) > 1e-9:
            f = Fraction(q).limit_denominator(10 ** 4)
            assert abs(float(f) - q) < 1e-9
            out[nu] = f
    return out


def mean_frequency(v: Any) -> Fraction:
    """sum_nu nu |P_nu v|^2 / <v, v>: the frequency of a state read in the forced form."""
    fs = frequencies(v)
    return sum((nu * q for nu, q in fs.items()), Fraction(0)) / sum(fs.values())


def halves_separation(ticks: int) -> list[Fraction]:
    """The two halves of a W pair (u2, -u2) sent out from one place at tick 0: |x_1 - x_2|^2 in the links' space after
    each tick (in quarter units of raster.SPACE2's halves: (2x)^2 / 4)."""
    x = places([E.U2POS, E.U2NEG], ticks)
    out = []
    for t in range(ticks + 1):
        d = (x[t, 0] - x[t, 1]) @ E.SPACE2
        out.append(Fraction(int(d @ d), 4))
    return out
