"""E8 as the icosians from the tick's clocks of five, and the screen as the Galois split (run 2341)."""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from physics.math.e8 import CARTAN, ROOTS
from physics.math.e8 import icosian as I
from physics.machine.tick import tick_matrix
from physics.modem import screen


def test_the_clocks_of_five_make_e8_the_icosians() -> None:
    """<w^6, H^6> has 600 elements, its derived group D 120 (the binary icosahedral group), with two simply transitive
    orbits of 120 on the roots; Phi (the centre of D's commutant) is an integer matrix with Phi^2 = Phi + 1; with a
    root of the first orbit as 1 the product of two roots is in E8, the first orbit is a group (the 120 unit
    icosians), the norms are 1 and 2 - phi, and Tr((4 + 2 phi)/5 S(x y*)) is the E8 form."""
    orb = I.orbits()
    assert len(I.group_of_600()) == 600 and len(I.binary_icosahedral()) == 120
    assert sorted(len(o) for o in orb) == [120, 120]
    Phi = I.phi_matrix()
    assert np.array_equal(Phi @ Phi, Phi + np.eye(8, dtype=np.int64))
    assert np.array_equal(CARTAN @ Phi, (CARTAN @ Phi).T)
    ic = I.Icosians(unit=orb[0][0])
    R = [tuple(int(c) for c in r) for r in ROOTS]
    units = {R[i] for i in orb[0]}
    assert all(ic.mul(x, y) in units for x in units for y in units)
    assert {ic.norm(R[i]) for i in orb[0]} == {(1, 0)} and {ic.norm(R[i]) for i in orb[1]} == {(2, -1)}
    basis = [tuple(int(v) for v in row) for row in np.eye(8, dtype=np.int64)]
    assert all(ic.form(basis[i], basis[j]) == CARTAN[i][j] for i in range(8) for j in range(8))
    x = R[orb[0][3]]
    assert ic.mul(x, ic.conj(x)) == tuple(int(c) for c in ic.e)


def test_the_screen_and_the_window_are_galois_conjugates() -> None:
    """On the tick's five-part Phi is exactly 1 + w^6 + w^-6 (exact rationals): phi on the screen plane V(5,1), -1/phi
    on the window plane V(5,2). Each Galois half is one of them plus two of the four directions the clock of five
    fixes; the day's vector b has share phi^2/3 in the screen's half, u2 (5 - sqrt5)/10, each direction of V3
    (15 - sqrt5)/30. The roots' images in the screen's half are two 600-cells, squared radii 1 +- 1/sqrt5."""
    w = tick_matrix()
    w6, w6i = np.linalg.matrix_power(w, 6), np.linalg.matrix_power(w, 24)
    Phi = I.phi_matrix()
    P5 = screen.P5()
    A = (np.eye(8, dtype=np.int64) + w6 + w6i).tolist()
    lhs = [[sum((Fraction(int(Phi[i][k])) * P5[k][j] for k in range(8)), Fraction(0)) for j in range(8)] for i in range(8)]
    rhs = [[sum((Fraction(int(A[i][k])) * P5[k][j] for k in range(8)), Fraction(0)) for j in range(8)] for i in range(8)]
    assert lhs == rhs
    Gp, Gm = I.galois_halves()
    Pp, Pm = screen.P5_planes()
    assert np.allclose(Gp @ Pp, Pp, atol=1e-12) and np.allclose(Gm @ Pm, Pm, atol=1e-12)
    s5 = 5 ** 0.5
    for P, share in ((screen.P1(), I.PHI ** 2 / 3), (screen.P2(), (5 - s5) / 10), (screen.P3(), (15 - s5) / 30)):
        P = np.array([[float(v) for v in r] for r in P])
        assert abs(np.trace(P @ Gp) / np.trace(P) - share) < 1e-12
    orb = I.orbits()
    R = np.array(ROOTS, dtype=np.float64)
    assert np.allclose([R[i] @ CARTAN @ Gp @ R[i] for i in orb[0]], 1 + 1 / s5, atol=1e-12)
    assert np.allclose([R[i] @ CARTAN @ Gp @ R[i] for i in orb[1]], 1 - 1 / s5, atol=1e-12)


def test_the_icosian_products_and_the_halves_on_the_fixed_four() -> None:
    """Run 2341 (I2 to I4): the product of any two roots has integer coordinates; the roots' norms a + b phi are 1
    (120 roots) and 2 - phi (120); Phi P5 = (1 + w^6 + w^-6) P5; on the four directions the clock of five fixes (the
    complement of P5) each Galois half has rank 2 and Phi keeps that complement; Phi does not keep the day's vector
    b, u2 or V3 alone."""
    w = tick_matrix()
    R = np.array(ROOTS, dtype=np.int64)
    orb = I.orbits()
    ic = I.Icosians(unit=orb[0][0])
    assert all(all(isinstance(c, (int, np.integer)) for c in ic.mul(x, y)) for x in R[:60] for y in R[::7])
    norms: dict = {}
    for r in R:
        norms[ic.norm(r)] = norms.get(ic.norm(r), 0) + 1
    assert norms == {(1, 0): 120, (2, -1): 120}
    Phi = I.phi_matrix()
    P5 = np.array([[float(v) for v in r] for r in screen.P5()])
    w6, w6i = np.linalg.matrix_power(w, 6), np.linalg.matrix_power(w, 24)
    assert np.allclose(Phi @ P5, (np.eye(8) + w6 + w6i) @ P5, atol=1e-12)
    Gp, Gm = I.galois_halves()
    F = np.eye(8) - P5
    assert np.linalg.matrix_rank(Gp @ F, tol=1e-9) == 2 and np.linalg.matrix_rank(Gm @ F, tol=1e-9) == 2
    assert np.allclose(Phi @ F, F @ Phi @ F, atol=1e-9)
    for P in (screen.P1(), screen.P2(), screen.P3()):
        P = np.array([[float(v) for v in r] for r in P])
        assert not np.allclose(Phi @ P, P @ Phi @ P, atol=1e-9)


def main() -> int:
    for t in (test_the_clocks_of_five_make_e8_the_icosians, test_the_screen_and_the_window_are_galois_conjugates,
              test_the_icosian_products_and_the_halves_on_the_fixed_four):
        t()
        print(t.__name__, "ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
