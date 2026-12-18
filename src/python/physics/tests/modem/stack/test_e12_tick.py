"""The full tick on E12 (modem.stack.e12_tick; CRY-1057, CRY-NEW-235). Experiments."""
from __future__ import annotations

import sys

import numpy as np
import sympy as sp

from physics.math import alphabet, e8
from physics.math.e8.en import coxeter
from physics.modem.screen import chronons as chronons
from physics.modem.stack import e12_tick as F


def test_on_a_root_at_the_origin_it_is_the_machines_tick() -> None:
    """At c = 0 (s = 0) the full tick is the restriction the chronons uses: w alpha, and the bit g on link j."""
    w = chronons.Chronons()
    for r in e8.ROOTS:
        for j in range(4):
            A, c = F.apply(j, r, (0, 0, 0, 0))
            wr = F.w() @ np.array(r)
            assert np.array_equal(A, wr) and list(c) == [w.bit(e8.Root(r)) * (k == j) for k in range(4)]


def test_it_sends_the_other_links_to_n_k_plus_n_j_plus_theta() -> None:
    """T_j n_j = n_j, T_j n_k = n_k + n_j + theta for k != j (CRY-1057, Lean)."""
    for j in range(4):
        M = F.matrix(j)
        for k in range(4):
            col = M[:, 8 + k]
            want = np.zeros(12, dtype=np.int64); want[8 + k] += 1
            if k != j:
                want[8 + j] += 1; want[:8] += F.THETA
            assert np.array_equal(col, want)


def test_it_keeps_e12s_form_and_moves_a_place_by_g_plus_s() -> None:
    """T_j^T G12 T_j = G12; at a place c the root shifts by s theta and the place moves by g + s on link j,
    s the sum of the other three coordinates: where a chronon is feeds back into what it is."""
    for j in range(4):
        M = F.matrix(j)
        assert np.array_equal(M.T @ F.G12 @ M, F.G12)
    A, c = F.apply(1, e8.ROOTS[17], (2, -1, 3, 0))
    s = 2 + 3 + 0
    assert np.array_equal(A, F.w() @ np.array(e8.ROOTS[17]) + s * F.THETA)
    assert int(A @ F.G8 @ A) != 2                       # the E8 part leaves the roots
    v0 = np.concatenate([e8.ROOTS[17], [2, -1, 3, 0]]); v1 = np.concatenate([A, c])
    assert int(v0 @ F.G12 @ v0) == int(v1 @ F.G12 @ v1)


def test_in_the_order_t_mod_4_it_stretches_by_e12s_coxeter_factor() -> None:
    """Four ticks in the order t mod 4: largest |eigenvalue| lambda_12^4, lambda_12 = 1.26123..., E12's Coxeter
    element's; the factor x^2 + x + 1 divides the characteristic polynomial, as it divides E12's Coxeter polynomial.
    The restriction s = 0 removes exactly this stretch."""
    P = F.product("t mod 4", 4)
    lam = max(abs(np.linalg.eigvals(np.array(P, dtype=float))))
    _, T12 = coxeter(12)
    lam12 = max(abs(np.linalg.eigvals(T12)))
    assert abs(lam ** 0.25 - lam12) < 1e-9 and abs(lam12 - 1.2612309611) < 1e-9
    x = sp.symbols("x")
    cp = sp.Matrix(P).charpoly(x).as_expr()
    assert sp.rem(cp, x ** 2 + x + 1, x) == 0


def test_neither_corner_alone_keeps_e12s_form() -> None:
    """Putting back only theta (keeping the shear's 1) or only the shear (keeping the 0) breaks the isometry: the 0 and
    the 1 of the machine's tick go together, and so do theta and the shear of the full tick."""
    for j in range(4):
        only_theta = F.matrix(j).copy(); only_theta[8:, 8:] = np.eye(4, dtype=np.int64); only_theta[8 + j, :8] = F.ROW @ F.w()
        only_shear = F.matrix(j).copy(); only_shear[:8, 8:] = 0
        for m in (only_theta, only_shear):
            assert not np.array_equal(m.T @ F.G12 @ m, F.G12)


def test_in_the_balanced_order_it_stretches_too_and_a_root_leaves_the_roots() -> None:
    """Forward then mirror (the default): eight ticks have (x - 1)^4 (x^2 + x + 1) times a degree-6 factor, a stretch of
    1.2579138 a tick along a null direction; a lone root at the origin has E8 norm 14 after four ticks and grows."""
    P = F.product("forward then mirror", 8)
    x = sp.symbols("x")
    cp = sp.factor(sp.Matrix(P).charpoly(x).as_expr())
    assert cp == (x - 1) ** 4 * (x ** 2 + x + 1) * (x ** 6 - 6 * x ** 5 - x ** 4 - 4 * x ** 3 - x ** 2 - 6 * x + 1)
    w, V = np.linalg.eig(np.array(P, dtype=float))
    k = int(np.argmax(abs(w)))
    assert abs(abs(w[k]) ** (1 / 8) - 1.2579138) < 1e-6
    v = np.real(V[:, k])
    assert abs(v @ F.G12 @ v) < 1e-9
    from physics.modem.stack import links as L
    A, c = np.array(e8.ROOTS[0]), np.zeros(4, dtype=np.int64)
    for t in range(4):
        A, c = F.apply(L.link(t), A, c)
    assert int(A @ F.G8 @ A) == 14 and list(c) == [1, 1, 1, 1]


def test_one_tick_three_forms_machine_modem_observer() -> None:
    """w keeps E8's form; the modem's tick keeps E8 + four null links orthogonal to each other, not E12's; the full
    tick keeps E12's form, not the modem's. In E9 alone (E8 + delta, delta the radical) the Coxeter element has the 0
    and the 1: they are E9's, forced by delta being null and orthogonal to everything."""
    iso = lambda m, G: np.array_equal(m.T @ G @ m, G)
    assert iso(F.w(), F.G8)
    assert all(iso(F.restricted(j), F.G_MODEM) and not iso(F.restricted(j), F.G12) for j in range(4))
    assert all(iso(F.matrix(j), F.G12) and not iso(F.matrix(j), F.G_MODEM) for j in range(4))
    assert np.array_equal(F.G12 - F.G_MODEM, np.block([[np.zeros((8, 8), dtype=np.int64), np.zeros((8, 4), dtype=np.int64)],
                                                       [np.zeros((4, 8), dtype=np.int64), np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)]]))
    from physics.math.e8.en import cartan
    G9 = sp.Matrix(cartan(9)); d = sp.Matrix([2, 3, 4, 6, 5, 4, 3, 2, 1])
    assert (G9 * d).is_zero_matrix
    B = sp.Matrix.hstack(*[sp.eye(9)[:, k] for k in range(8)], d)
    T = sp.eye(9)
    for i in range(9):
        S = sp.eye(9); S[i, :] = S[i, :] - G9[i, :]; T = T * S
    X = B.inv() * T * B
    assert X[:8, 8].is_zero_matrix and X[8, 8] == 1


def test_the_observer_never_sees_a_tick_whole_the_machine_always_does() -> None:
    """The machine's w has order 30: its phases are m/30, a tick is sharp. Seen with E12's form, eight ticks of the
    balanced order have the irreducible non-cyclotomic Salem factor x^6 - 6x^5 - x^4 - 4x^3 - x^2 - 6x + 1: its four
    roots on the circle are not roots of unity (Kronecker), so their phases (0.3679564, 0.1737793 of a turn) never
    return and the tick is smeared. What stays sharp: (x - 1)^4, four fixed directions, and x^2 + x + 1, a period of 3."""
    assert np.array_equal(np.linalg.matrix_power(F.w(), 30), np.eye(8, dtype=np.int64))
    assert not any(np.array_equal(np.linalg.matrix_power(F.w(), k), np.eye(8, dtype=np.int64)) for k in range(1, 30))
    x = sp.symbols("x")
    salem = sp.Poly(x ** 6 - 6 * x ** 5 - x ** 4 - 4 * x ** 3 - x ** 2 - 6 * x + 1, x)
    assert salem.is_irreducible
    T = alphabet.turn()
    angles = sorted(abs(float(sp.arg(r))) / T for r in salem.nroots(n=20) if abs(abs(complex(r)) - 1) < 1e-12)
    assert len(angles) == 4 and abs(angles[0] - 0.1737793) < 1e-6 and abs(angles[2] - 0.3679564) < 1e-6


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
