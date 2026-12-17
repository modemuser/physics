"""E8 as the icosians from the tick's clocks of five, and the screen as the Galois split (run 2341).

The machine's part of tests/math/e8/test_icosian.py (18 Dec: math reads nothing of physics, and a test that reads the
machine stands under tests/machine); the math stays in tests/math/e8/test_icosian.py."""
from __future__ import annotations

import sys

import numpy as np

from physics.math.e8 import CARTAN, ROOTS
from physics.math.e8 import icosian as I
from physics.machine import tick
from physics.tests.targets import run_module


def test_the_clocks_of_five_make_e8_the_icosians() -> None:
    """<w^6, H^6> has 600 elements, its derived group D 120 (the binary icosahedral group), with two simply transitive
    orbits of 120 on the roots; Phi (the centre of D's commutant) is an integer matrix with Phi^2 = Phi + 1; with a
    root of the first orbit as 1 the product of two roots is in E8, the first orbit is a group (the 120 unit
    icosians), the norms are 1 and 2 - phi, and Tr((4 + 2 phi)/5 S(x y*)) is the E8 form."""
    orb = I.orbits(tick.applied())
    assert len(I.group_of_600(tick.applied())) == 600 and len(I.binary_icosahedral(tick.applied())) == 120
    assert sorted(len(o) for o in orb) == [120, 120]
    Phi = I.phi_matrix(tick.applied())
    assert np.array_equal(Phi @ Phi, Phi + np.eye(8, dtype=np.int64))
    assert np.array_equal(CARTAN @ Phi, (CARTAN @ Phi).T)
    ic = I.Icosians(orb[0][0], tick.applied())
    R = [tuple(int(c) for c in r) for r in ROOTS]
    units = {R[i] for i in orb[0]}
    assert all(ic.mul(x, y) in units for x in units for y in units)
    assert {ic.norm(R[i]) for i in orb[0]} == {(1, 0)} and {ic.norm(R[i]) for i in orb[1]} == {(2, -1)}
    basis = [tuple(int(v) for v in row) for row in np.eye(8, dtype=np.int64)]
    assert all(ic.form(basis[i], basis[j]) == CARTAN[i][j] for i in range(8) for j in range(8))
    x = R[orb[0][3]]
    assert ic.mul(x, ic.conj(x)) == tuple(int(c) for c in ic.e)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
