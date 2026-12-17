"""The full turn is one shared object (the owner, 15 Dec; run 2596).

The machine's part of tests/math/test_turn.py (18 Dec: math reads nothing of physics, and a test that reads the machine
stands under tests/machine); the math stays in tests/math/test_turn.py."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import alphabet as A
from physics.tests.targets import run_module


# ---------------------------------------------------------------- the counted day

def test_the_counted_day_returns_every_root() -> None:
    """w^DAY is the identity on all 240 roots, and no fewer ticks return them all: the day is counted."""
    from physics.math import e8
    from physics.machine import tick
    w = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    assert (np.linalg.matrix_power(w, tick.DAY) @ R == R).all()
    assert tick.tick_order() == tick.DAY
    assert all(not (np.linalg.matrix_power(w, n) @ R == R).all() for n in range(1, tick.DAY))


def test_only_the_full_turn_is_counted() -> None:
    """The tick's half day w^15 is not -1: it negates exactly 2 of the 240 roots. E8's Coxeter element
    c = s_1 ... s_8 has c^15 = -1 (Euler's half turn). Recorded, not a defect: the day counts the full turn only."""
    from physics.math import e8
    from physics.machine import tick
    half = tick.DAY // 2
    w = tick.tick_matrix()
    R = np.array(e8.ROOTS, dtype=np.int64).T
    wh = np.linalg.matrix_power(w, half)
    eye = np.eye(len(w), dtype=np.int64)
    assert not (wh == -eye).all()
    assert int(((wh @ R) == -R).all(axis=0).sum()) == 2
    c = e8.word(range(1, len(e8.THETA) + 1))
    assert (np.linalg.matrix_power(c, half) == -eye).all()


def test_the_chronons_i_is_e8s() -> None:
    """E8's roots are the icosians (math.e8.icosian, from the tick and the hub-less turn): with a root e as the unit, the
    roots x with x x = -e (the unit's opposite) are the chronon's i's of E8, as many as the day has ticks; each L_x is a
    whole-number matrix with L_x^2 = -1, and its eigenvalues are the alphabet's +-i, each on half of the eight."""
    from physics.math import e8
    from physics.math.e8.icosian import Icosians
    from physics.machine import tick
    from physics.math.counts import DAY
    I8 = Icosians(0, tick.applied())
    opposite = tuple(-int(c) for c in I8.e)
    xs = [r for r in e8.ROOTS if I8.mul(r, r) == opposite]
    assert len(xs) == DAY
    i = A.i()
    for x in xs[:3]:
        L = I8.left(x)
        assert (L @ L == -np.eye(8, dtype=np.int64)).all()
        ev = np.linalg.eigvals(L.astype(float))
        assert sum(abs(z - i) < 1e-12 for z in ev) == 4 and sum(abs(z + i) < 1e-12 for z in ev) == 4


def test_phi_is_forced_by_the_day() -> None:
    """phi is no given: phi^2 = phi + 1; 2 cos(turn/10) = phi and 2 cos(turn/5) = phi - 1 (the clock of five's
    eigenvalue, in the day's field Q(zeta_DAY): the conductor 5 of Q(sqrt5) divides DAY); sqrt5 = 2 phi - 1 exactly;
    the icosians' centre Phi (an integer matrix) has Phi^2 = Phi + 1 and acts as phi on the screen plane."""
    import sympy as sp
    from physics.math.e8 import first_numbers as F
    from physics.math.e8.icosian import phi_matrix
    from physics.machine import tick
    from physics.math.counts import DAY
    p, P = A.phi(), A.phi_exact()
    assert abs(p * p - p - 1) < 1e-15 and sp.expand(P ** 2 - P - 1) == 0
    assert abs(2 * math.cos(A.turn() / 10) - p) < 1e-15 and abs(2 * math.cos(A.turn() / 5) - (p - 1)) < 1e-15
    assert sp.simplify(2 * sp.cos(A.turn_exact() / 10) - P) == 0
    assert 2 * P - 1 == sp.sqrt(5) and 2 * p - 1 == math.sqrt(5)
    assert DAY % F.conductor(5) == 0
    Phi = phi_matrix(tick.applied())
    assert (Phi @ Phi == Phi + np.eye(8, dtype=np.int64)).all()
    assert F.clock_cosine(1, 10) == P and F.clock_cosine(1, 5) == P - 1


def test_i_is_not_among_the_days_roots() -> None:
    """The day returns every root, w^DAY = 1, so every power of the tick has its eigenvalues among the DAY-th roots of
    unity. -1 is one of them (x + 1 divides the tick's polynomial; w^15 negates two roots), i is not: 4 does not divide
    DAY, gcd(x^DAY - 1, x^2 + 1) = 1, Phi_4 = x^2 + 1 divides no characteristic polynomial of a power of the tick, and
    the day's field Q(zeta_DAY) holds no square root of -1 (its conductor 4 does not divide DAY). So the i comes from
    the chronon, not from the day. Among the storeys' clocks it is first built at E5 (D5's clock of eight)."""
    import sympy as sp
    from physics.math.e8 import first_numbers as F
    from physics.machine import tick
    x = sp.Symbol("x")
    DAY = tick.DAY
    w = sp.Matrix(tick.tick_matrix().tolist())
    assert sp.gcd(x ** DAY - 1, x ** 2 + 1) == 1 and DAY % 4 != 0
    P = sp.eye(8)
    for k in range(DAY):
        cp = P.charpoly(x).as_expr()
        assert sp.gcd(cp, x ** 2 + 1) == 1, k
        P = P * w
    assert P == sp.eye(8)
    assert sp.rem(w.charpoly(x).as_expr(), x + 1, x) == 0
    assert DAY % F.conductor(-1) != 0 and F.birth(-1) == 5 and DAY % F.conductor(5) == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
