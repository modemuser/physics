"""Two bodies at first post-Newtonian order: the published targets, checked against the package's own objects
(CRY-2066, CRY-1803, CRY-1797; put-ins CRY-2069; runs 2128, 2132, 2236 hold the lab notes).

The letter says: two bodies move as Einstein's at first post-Newtonian order, each on the geodesic of the other's
field: the force law of Einstein, Infeld and Hoffmann term by term, with the source factor 1 - 2u forced by conserved
momentum. These tests are that sentence. The field a body reads is the other's excess on the clock N = alpha/omega and
the ruler psi^2 = (2 omega)^2 (physics.observer.spacetime.gravity); a moving source's field is its rest field seen boosted, or
on E12's eight null links the weight of the Doppler factor (physics.observer.spacetime.net.LINKS); the motion is the plain
geodesic of that field, computed exactly (physics.observer.spacetime.two_bodies). Units G = c = 1; n = (x1 - x2)/r.

The chapter:
    1. Einstein, Infeld, Hoffmann 1938: the 1PN two-body acceleration     test_eih_acceleration_term_by_term
                                                                           test_eih_acceleration_in_any_direction
                                                                           test_eih_coefficients_one_by_one
    2. the source factor 1 - 2u is forced by a conserved momentum         test_conserved_momentum_forces_the_source_factor
                                                                           test_the_forced_source_factor_is_one_minus_two_u
    3. the conserved 1PN momentum is the published one (Blanchet 2014)    test_the_conserved_momentum_is_the_published_one
    facts of the package's own objects on the way                         test_the_static_part_is_the_clock_and_the_ruler
                                                                           test_the_boosted_rest_field
                                                                           test_the_eight_links_carry_the_fourth_power
                                                                           test_momentum_alone_fixes_the_links_power_law
"""
from __future__ import annotations

import sys
from fractions import Fraction

import sympy as sp

from physics.tests.targets import run_module

m1, m2, r = sp.symbols("m1 m2 r", positive=True)
V1 = sp.Matrix(sp.symbols("v1x v1y v1z", real=True))
V2 = sp.Matrix(sp.symbols("v2x v2y v2z", real=True))


def eih(n: sp.Matrix) -> sp.Matrix:
    """The target, as published: Einstein, Infeld, Hoffmann, Ann. Math. 39, 65 (1938), the 1PN acceleration of body 1 in
    harmonic coordinates (as written in Blanchet, Living Rev. Rel. 17, 2 (2014), at 1PN), G = c = 1:
        a1 = -(m2/r^2) n [1 + v1^2 + 2 v2^2 - 4 v1.v2 - (3/2)(n.v2)^2 - 5 m1/r - 4 m2/r]
             + (m2/r^2) (v1 - v2) [4 n.v1 - 3 n.v2]
    The Newtonian term -m2 n/r^2 is included; the rest is the first post-Newtonian part."""
    d = lambda a, b: (a.T * b)[0]
    bracket = (1 + d(V1, V1) + 2 * d(V2, V2) - 4 * d(V1, V2) - sp.Rational(3, 2) * d(n, V2) ** 2
               - 5 * m1 / r - 4 * m2 / r)
    return -(m2 / r**2) * n * bracket + (m2 / r**2) * (V1 - V2) * (4 * d(n, V1) - 3 * d(n, V2))


def test_eih_acceleration_term_by_term() -> None:
    """Target (Einstein, Infeld, Hoffmann 1938): body 1's coordinate acceleration at first post-Newtonian order, the
    plain geodesic of body 2's field with the package's put-ins, equals EIH's exactly, masses and velocities as symbols
    (n along the third axis; any other direction is the same law turned)."""
    from physics.observer.spacetime import two_bodies as T
    n = sp.Matrix([0, 0, 1])
    a = T.acceleration(n)
    diff = (a - eih(n)).applyfunc(lambda z: sp.expand(z.subs(T.symbols_map(m1, m2, r, V1, V2))))
    assert diff == sp.zeros(3, 1), diff


def test_eih_acceleration_in_any_direction() -> None:
    """Target (Einstein, Infeld, Hoffmann 1938): the same, with n = (3, 4, 12)/13, so no axis is special."""
    from physics.observer.spacetime import two_bodies as T
    n = sp.Matrix([3, 4, 12]) / 13
    a = T.acceleration(n)
    diff = (a - eih(n)).applyfunc(lambda z: sp.expand(z.subs(T.symbols_map(m1, m2, r, V1, V2))))
    assert diff == sp.zeros(3, 1), diff


def test_eih_coefficients_one_by_one() -> None:
    """Target (Einstein, Infeld, Hoffmann 1938) in the twelve-term basis of run 2132 (CRY-1803):
    a1 = (m2/r^2) { n [a1 v1^2 + a2 v1.v2 + a3 v2^2 + a4 (n.v1)^2 + a5 (n.v1)(n.v2) + a6 (n.v2)^2 + a7 m1/r + a8 m2/r]
                    + v1 [b1 n.v1 + b2 n.v2] + v2 [b3 n.v1 + b4 n.v2] } beyond Newton;
    EIH: (a1..a8) = (-1, 4, -2, 0, 0, 3/2, 5, 4), (b1..b4) = (4, -3, -4, 3)."""
    from physics.observer.spacetime import two_bodies as T
    published = dict(zip(T.COEFFICIENTS, [-1, 4, -2, 0, 0, Fraction(3, 2), 5, 4, 4, -3, -4, 3]))
    got = T.coefficients()
    assert {k: sp.Rational(v) for k, v in published.items()} == got, got


def test_conserved_momentum_forces_the_source_factor() -> None:
    """Fact the records state (CRY-1803, CRY-2066): with the source factor c left free in U = m2 (1 - c m1/(2r))/R, a
    momentum conserved at first post-Newtonian order exists for exactly one c, and it is 2. The general conditions on
    the twelve coefficients are CRY-1803's two: a1 - a3 = (b1 + b2 - b3 - b4)/2 and a7 - a8 = b2 - b3."""
    from physics.observer.spacetime import two_bodies as T
    conds = T.momentum_conditions()
    A = dict(zip(T.COEFFICIENTS, sp.symbols(" ".join(T.COEFFICIENTS))))
    expected = [A["a1"] - A["a3"] - (A["b1"] + A["b2"] - A["b3"] - A["b4"]) / 2, A["a7"] - A["a8"] - (A["b2"] - A["b3"])]
    span = sp.Matrix([[sp.expand(e).coeff(A[k]) for k in T.COEFFICIENTS] for e in conds])
    target = sp.Matrix([[sp.expand(e).coeff(A[k]) for k in T.COEFFICIENTS] for e in expected])
    assert span.rank() == 2 and span.col_join(target).rank() == 2, (conds, expected)
    assert T.forced_source_factor() == 2


def test_the_forced_source_factor_is_one_minus_two_u() -> None:
    """Fact: at the forced c the source's strength m2 (1 - c m1/(2 r)) is m2 (1 - 2u), u = m1/(2r) the excess of body 1
    at body 2 (gravity.u_of), exactly."""
    from physics.observer.spacetime import gravity, two_bodies as T
    for M, rho in ((Fraction(1, 7), Fraction(3)), (Fraction(2, 5), Fraction(11, 2))):
        assert T.source_factor(M, rho) == 1 - 2 * gravity.u_of(M, rho)


def test_the_conserved_momentum_is_the_published_one() -> None:
    """Target (Blanchet, Living Rev. Rel. 17, 2 (2014), the 1PN linear momentum of two bodies in harmonic coordinates):
        P = m1 v1 [1 + v1^2/2 - m2/(2r)] - (m1 m2/(2r)) (n.v1) n + (1 <-> 2),
    is the momentum the package finds conserved under its own two-body law (unique among momenta that split into each body's own, as CRY-NEW-431 says)."""
    from physics.observer.spacetime import two_bodies as T
    n = sp.Matrix([0, 0, 1])
    d = lambda a, b: (a.T * b)[0]
    P = (m1 * V1 * (1 + d(V1, V1) / 2 - m2 / (2 * r)) - (m1 * m2 / (2 * r)) * d(n, V1) * n
         + m2 * V2 * (1 + d(V2, V2) / 2 - m1 / (2 * r)) - (m1 * m2 / (2 * r)) * d(n, V2) * n)
    got = T.conserved_momentum(n).applyfunc(lambda z: z.subs(T.symbols_map(m1, m2, r, V1, V2)))
    assert (got - P).applyfunc(sp.expand) == sp.zeros(3, 1), got


def test_the_static_part_is_the_clock_and_the_ruler() -> None:
    """Fact: the module's static metric g_00 = -N^2, g_ij = psi^4 delta_ij is the package's clock and ruler
    (gravity.clock, gravity.ruler, u = M/(2 rho)), exactly at rational points; expanded in U = 2u it is
    -1 + 2U - 2U^2 and 1 + 2U, the isotropic Schwarzschild form to the order the motion needs."""
    from physics.observer.spacetime import gravity, two_bodies as T
    u = sp.Symbol("u")
    for M, rho in ((Fraction(1, 3), Fraction(5)), (Fraction(2, 7), Fraction(9, 4)), (Fraction(1), Fraction(13, 3))):
        uu = sp.Rational(gravity.u_of(M, rho))
        assert T.clock_form(u).subs(u, uu) == sp.Rational(gravity.clock(M, rho))
        assert T.ruler_form(u).subs(u, uu) == sp.Rational(gravity.ruler(M, rho))
    U = sp.Symbol("U")
    g00, gii = T.static_metric(U)
    assert sp.expand(g00 - (-1 + 2 * U - 2 * U**2)) == 0 and sp.expand(gii - (1 + 2 * U)) == 0


def test_the_boosted_rest_field() -> None:
    """Fact (the put-in 'a moving source's field is its rest field seen boosted', CRY-2069): the Lorentz boost of the
    linear static field 2U (dt^2 + dx^2) at the rest-frame distance gives, to V^2, g_0i = -4 U V_i, a V^2 part 4 U V^2
    in g_00 and 1/R = (1/r)(1 - (n.V)^2/2): (k, lam, mu) = (4, 4, 1)."""
    from physics.observer.spacetime import two_bodies as T
    assert T.boosted_rest_field() == {"k": 4, "lam": 4, "mu": 1}


def test_the_eight_links_carry_the_fourth_power() -> None:
    """Fact (CRY-1795, CRY-1801, run 2236 weightfn): weights f(D) of the exact Doppler factor D = 1/(gamma (1 - V.s)) on
    E12's eight null links, calibrated on the static field 2U (dt^2 + dx^2), give h_0i = -f'(1) U V_i and the V^2 part
    (f''(1) - f'(1))/2 of h_00; the power law D^k gives the boosted rest field only at k = 4."""
    from physics.observer.spacetime import two_bodies as T
    f1, f2 = sp.symbols("f1 f2")
    assert T.link_field(f1, f2) == (f1, (f2 - f1) / 2)
    assert T.links_power_matching_the_boost() == 4


def test_momentum_alone_fixes_the_links_power_law() -> None:
    """Fact (run 2236, the second route of CRY-2069): with power-law weights D^k on the links and the rest-frame
    profile mu = 1, a conserved momentum needs k(k - 2)/2 - 1 = 3: k = 4 or k = -2; a weight that grows with the
    arrivals leaves k = 4."""
    from physics.observer.spacetime import two_bodies as T
    assert T.links_power_from_momentum() == (-2, 4)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
