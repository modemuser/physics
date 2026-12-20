"""Tests for physics.observer.light.fock: hydrogen on Fock's sphere (Fock 1935; runs 2195, 2197, 2238; CRY-1989, CRY-1995,
CRY-2077, CRY-2078).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. The targets are Fock's (1935). A body of mass M bound by -k/r has, in momentum space,

    (p^2/2M - E) phi(p) = (k / 2 pi^2) int phi(p') / |p - p'|^2 d^3p'.

With p0^2 = -2ME and the stereographic point xi = (2 p0 p, p0^2 - p^2)/(p0^2 + p^2) on the sphere S^3:
  1. the projection sends this equation to the sphere: |p - p'|^2 = (p0^2 + p^2)(p0^2 + p'^2)|xi - xi'|^2/(4 p0^2),
     d^3p = ((p0^2 + p^2)/(2 p0))^3 dOmega, and the kernel 1/(2 pi^2 |xi - xi'|^2) is (1 - Laplacian)^(-1/2) on S^3:
     eigenvalue 1/n on the harmonics of degree n - 1, whose Laplacian eigenvalue is -(n^2 - 1);
  2. the level n holds n^2 states, the harmonics of degree n - 1 (SO(4)'s (j, j), n = 2j + 1), with l = 0 .. n - 1;
  3. so k M/p0 = n, and E_n = E_1/n^2: the momentum equation holds for Fock's forms at these levels, l = 0 .. n - 1.
Stated on the package's settings (the mass angle and the Bohr radius, as observer.light.kernel's hydrogen) and tied to the
modem's projection where the records tie it: xi_4 = u = sin theta = tanh eta with p/p0 = e^(-eta) (CRY-1989), and
Fock's point the square of a chronon whose shares are omega = eta_0^2, alpha = |eta_vec|^2 (CRY-1995, a reading).

Run: python -m physics.tests.observer.light.test_fock
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.observer.light import fock as F
from physics.modem import projection
from physics.tests.targets import run_module


def test_stereographic_projection_sends_the_coulomb_equation_to_the_spheres_laplacian() -> None:
    """Target (Fock 1935): stereographic projection of momentum space onto S^3 sends the Coulomb equation to the
    sphere: exactly (sympy) the chordal identity and the conformal volume, and the transported kernel
    1/(2 pi^2 |xi - xi'|^2) acts on the harmonics of degree n - 1 as 1/n = (1 - Laplacian)^(-1/2), the Laplacian's
    eigenvalue being -(n^2 - 1) (CRY-1989, run 2195)."""
    assert F.chordal_identity_holds() and F.volume_identity_holds()
    for n in range(1, 8):
        assert abs(F.kernel_eigenvalue(n) - 1 / n) < 1e-10, n
        assert F.laplacian_eigenvalue(n) == -(n * n - 1)
        assert abs(F.kernel_eigenvalue(n) - (1 - F.laplacian_eigenvalue(n)) ** -0.5) < 1e-10


def test_the_degeneracy_of_level_n_is_n_squared() -> None:
    """Target (Fock 1935; Pauli 1926): the level n holds n^2 states: the harmonic polynomials of degree n - 1 in the
    four coordinates of S^3, counted as the kernel of the Laplacian, number n^2; SO(4)'s Casimir on them is n^2 - 1; under
    the turns of space (SO(3), fixing xi_4) they split into l = 0, 1, ..., n - 1, sum of 2l + 1 = n^2."""
    for n in range(1, 7):
        assert F.harmonic_count(n) == n * n, n
        assert F.so4_casimir(n) == n * n - 1, n
        assert F.l_content(n) == list(range(n)), n
        assert sum(2 * l + 1 for l in F.l_content(n)) == n * n


def test_the_levels_are_E1_over_n_squared() -> None:
    """Target (Bohr 1913, Schrodinger 1926, Fock 1935): E_n = E_1/n^2, E_1 = -M k^2/2; Fock's forms
    phi_nl(p) = (p0^2 + p^2)^-2 |xi_vec|^l C^(l+1)_(n-l-1)(xi_4) solve the momentum-space Coulomb equation at
    p0 = k M/n for every l < n (residual below 1e-7 of the terms), and not at a p0 between two levels."""
    E1 = F.level(1)
    assert E1 < 0
    for n in range(1, 6):
        assert abs(F.level(n) - E1 / n ** 2) < 1e-15 * abs(E1)
    for n in (1, 2, 3):
        for l in range(n):
            assert F.residual(n, l) < 1e-7, (n, l, F.residual(n, l))
    assert F.residual(2, 0, p0_scale=1.2) > 1e-2


def test_fock_latitude_is_the_modems_u() -> None:
    """Fact (CRY-1989): with p/p0 = e^(-eta), Fock's xi_4 = (p0^2 - p^2)/(p0^2 + p^2) is the modem's
    u = tanh eta = sin theta (modem.projection), and |xi_vec| = cos theta = sech eta: the levels are shifts by ln n
    along Mercator's cylinder (p0 = p0_1/n)."""
    p0 = F.p0(1)
    for p in (p0 / 7, p0 / 2, p0, 2 * p0, 5 * p0):
        xi = F.stereographic(np.array([0.0, 0.0, p]), p0)
        u = xi[3]
        eta = math.log(p0 / p)
        assert abs(u - math.tanh(eta)) < 1e-14
        assert abs(projection.phi_of_u(u) - eta) < 1e-12
        assert abs(math.sin(projection.theta_of_u(u)) - u) < 1e-14
        assert abs(np.linalg.norm(xi[:3]) - math.cos(projection.theta_of_u(u))) < 1e-14
    for n in (2, 3, 4):
        assert abs(math.log(F.p0(1) / F.p0(n)) - math.log(n)) < 1e-14


def test_focks_point_is_the_square_of_a_chronon() -> None:
    """Fact (CRY-1995, run 2197): the chronon eta = (p0 + p)/|p0 + p| (alphabet's quaternion, real part p0) squared by
    the chronon product is Fock's point read as (xi_4; xi_vec); its shares omega = eta_0^2, alpha = |eta_vec|^2 give
    omega - alpha = xi_4 = u and 4 alpha omega = |xi_vec|^2, for every direction of p. That the atom's momentum is such a
    chronon is a reading (the record's own word)."""
    rng = np.random.default_rng(2197)
    for _ in range(20):
        p, p0 = rng.normal(size=3), abs(rng.normal()) + 0.1
        xi = F.stereographic(p, p0)
        sq = F.chronon_square(p, p0)
        assert abs(sq[0] - xi[3]) < 1e-14 and np.abs(np.array(sq[1:]) - xi[:3]).max() < 1e-14
        eta = F.chronon(p, p0)
        omega, alpha = eta[0] ** 2, sum(t * t for t in eta[1:])
        assert abs(omega + alpha - 1) < 1e-14
        a_down, w_down = alphabet.alpha_omega_from_u(Fraction(float(xi[3])))
        assert abs(float(a_down) - alpha) < 1e-12 and abs(float(w_down) - omega) < 1e-12
        assert abs(4 * alpha * omega - float(xi[:3] @ xi[:3])) < 1e-12


def test_a_quarter_turn_of_the_sphere_carries_2s_into_2p() -> None:
    """Fact (CRY-2078 on the continuum): on S^3 the 2s is -xi_4 and the 2p_z is xi_z; the quarter turn in the
    (xi_4, xi_z) plane, which keeps the transported Coulomb kernel (it depends on xi . xi' alone), carries one into the
    other: the n = 2 level is one SO(4) multiplet."""
    rng = np.random.default_rng(2238)
    for _ in range(20):
        p, p0 = rng.normal(size=3), F.p0(2)
        xi = F.stereographic(p, p0)
        turned = F.quarter_turn_4z(xi)
        assert abs(F.harmonic_2s(turned) - F.harmonic_2pz(xi)) < 1e-14
        xi2 = F.stereographic(rng.normal(size=3), p0)
        assert abs(float(F.quarter_turn_4z(xi) @ F.quarter_turn_4z(xi2)) - float(xi @ xi2)) < 1e-14


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
