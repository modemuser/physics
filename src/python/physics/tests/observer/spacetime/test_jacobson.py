"""Jacobson 1995, the Einstein equation of state, checked against the package's own objects (run 2605).

Target: T. Jacobson, Phys. Rev. Lett. 75, 1260 (1995), "Thermodynamics of spacetime: the Einstein equation of state".
Demand delta Q = T dS at every local Rindler horizon: S = eta A, T the reader's (Unruh) temperature kappa/TURN, delta Q
the flux kappa int (-lambda) T_ab k^a k^b d lambda dA across the generators, dA from Raychaudhuri's focusing
d theta/d lambda = -theta^2/2 - sigma^2 - R_ab k^a k^b. Together: R_ab k^a k^b = (TURN/eta) T_ab k^a k^b for every null
k, with eta = 1/4 that is 8 pi G = 4 TURN G, and from there G_ab + Lambda g_ab = 8 pi G T_ab.

No textbook law says why the package's clock N = alpha/omega and ruler psi^2 = (2 omega)^2 should obey it, so these
tests are the chapter. Each states a target; a target the package does not reach is an expected failure with its exact
reason (physics.tests.targets). Fields are the far view of counts: the metric -N^2 dt^2 + psi^4 dx^2 is the clock and
the ruler read at every place.

The chapter:
  entropy as area
    1. Bekenstein: S = A/4 from the net's shell counts                        test_bekenstein_quarter_from_the_shell_counts
    2. Jacobson: one eta for every local horizon (H-051)                       test_the_area_coefficient_is_one_for_every_local_horizon (xfail)
       the net's links per area of a flat patch (a fact)                       test_links_across_a_flat_patch_of_the_net
  Unruh 1976 (reused from test_horizons, not redone)                          test_unruh_on_the_local_horizon
  focusing
    4. the forms are the package's clock and ruler; CRY-188                    test_the_forms_are_the_packages_clock_and_ruler
    5. Schwarzschild: no focusing source in any null direction                 test_schwarzschild_has_no_focusing_source_in_any_null_direction
    6. Raychaudhuri, radial light in vacuum                                    test_raychaudhuri_radial_light_in_vacuum
    7. Raychaudhuri with matter                                                test_raychaudhuri_with_matter
  the equation of state
    8. delta Q = T dS gives 8 pi G                                             test_clausius_on_a_local_horizon_gives_eight_pi_G
    9. Schwarzschild's vacuum obeys it                                         test_einstein_from_horizons_in_schwarzschild_vacuum
   10. a dust ball obeys it to first order (Newton)                            test_dust_ball_to_first_order
   11. a uniform ball of perfect fluid obeys it (Schwarzschild 1916)           test_uniform_ball_obeys_the_equation_of_state (xfail)
  from null directions to the tensor
   12. all null k => a multiple of the metric                                  test_null_directions_force_a_multiple_of_the_metric
   13. Bianchi fixes f up to Lambda (CRY-143)                                  test_bianchi_fixes_f_up_to_lambda
   14. Lambda and de Sitter's horizon (Gibbons-Hawking, CRY-132)               test_lambda_is_de_sitters_horizon
  the old map
   15. STA-056: the clock is vacuum for two bodies                             test_old_map_clock_is_vacuum_for_two_bodies
   16. STA-057 read through Jacobson: two bodies at rest, vacuum between       test_two_bodies_at_rest_obey_the_equation_of_state (xfail)
   17. CRY-069: Einstein at rest with a source                                 test_old_map_einstein_at_rest_with_a_source
  the assembly                                                                test_einstein_from_horizons
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import sympy as sp

from physics.math import alphabet
from physics.observer.spacetime import gravity, horizons, jacobson as J
from physics.tests.targets import expected_failure, run_module

MASSES = (Fraction(1), Fraction(3, 2), Fraction(7))


# ---------------------------------------------------------------- entropy as area

def test_bekenstein_quarter_from_the_shell_counts() -> None:
    """Target: S = A/4 (Bekenstein 1973, Hawking 1975) from the net's own counts. The Chebyshev shell of r steps has
    6 r^2 + 2 places (observer.matter.thermo.modem_information.shell_places) and 24 r^2 + 24 r + 8 crossing links
    (observer.matter.thermo.surface_bits.shell_crossing_links_exact); its six faces have coordinate area 6 (2 r)^2. At one nat a place
    the shell holds 1/4 nat per crossing link and 1/4 nat per unit coordinate area, the eta = 1/4 the first law gives
    (horizons.area_coefficient), and the links per unit area of a face equal jacobson.link_flux_per_area on the axis."""
    from physics.observer.matter.thermo import modem_information as MI, surface_bits as SB
    eta = horizons.area_coefficient(Fraction(1))
    for r in (1, 2, 3):
        assert MI.shell_places(r) == 6 * r * r + 2 and SB.shell_crossing_links_exact(r) == 24 * r * r + 24 * r + 8
    big = 10 ** 6
    per_link = Fraction(6 * big * big + 2, SB.shell_crossing_links_exact(big))
    per_area = Fraction(6 * big * big + 2, 6 * (2 * big) ** 2)
    assert abs(float(per_link) - eta) < 1e-6 and abs(float(per_area) - eta) < 1e-6
    assert abs(J.link_flux_per_area((0, 0, 1)) * 6 * (2 * big) ** 2 / SB.shell_crossing_links_exact(big) - 1) < 1e-5


@expected_failure("the net's links across a flat patch per unit area depend on the patch's normal: 1 on an axis, "
                  "sqrt2/2 on a face diagonal, sqrt3/2 on a body diagonal (cubic anisotropy, H-051's fail criterion); "
                  "only the sphere's average sqrt3/2 is one number, and a local Rindler patch is flat")
def test_the_area_coefficient_is_one_for_every_local_horizon() -> None:
    """Target: Jacobson's eta, the entropy per unit area of a local horizon, is one number for every local horizon
    (Jacobson 1995: 'the one undetermined ratio' must be universal). Counted on the package's net: the links crossing
    a flat patch per unit area, jacobson.link_flux_per_area(n), must not depend on the normal n."""
    normals = ((0, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 3))
    vals = [J.link_flux_per_area(n) for n in normals]
    assert max(vals) - min(vals) < 1e-12, vals


def test_links_across_a_flat_patch_of_the_net() -> None:
    """A fact of the package's net (not a target): links per unit coordinate area across a flat patch with normal n are
    (places per volume) x sum over the eight links of max(0, v.n) = 1/4 x sum over the four pairs |v.n|: 1, sqrt2/2,
    sqrt3/2 on the axis, face and body diagonals; their average over all normals is sqrt3/2, the sphere's limit of
    observer.matter.thermo.surface_bits (run 2700)."""
    from physics.observer.matter.thermo import surface_bits as SB
    assert abs(J.link_flux_per_area((0, 0, 1)) - 1) < 1e-12
    assert abs(J.link_flux_per_area((1, 1, 0)) - math.sqrt(2) / 2) < 1e-12
    assert abs(J.link_flux_per_area((1, 1, 1)) - math.sqrt(3) / 2) < 1e-12
    assert abs(J.mean_link_flux_per_area() - SB.sphere_link_density_limit()) < 1e-12


# ---------------------------------------------------------------- Unruh (reused)

def test_unruh_on_the_local_horizon() -> None:
    """Target: the local Rindler horizon's reader is at Unruh's T = kappa/(2 pi) (Unruh 1976). Reused from
    test_horizons::test_unruh_reader_weight, not redone: jacobson.local_horizon(kappa).temperature is
    horizons.reader_temperature(kappa) and equals horizons.unruh_temperature(kappa); its eta is horizons'."""
    for kappa in (0.1, 1.0, 7.5):
        h = J.local_horizon(kappa)
        assert h.temperature == horizons.reader_temperature(kappa)
        assert abs(h.temperature / horizons.unruh_temperature(kappa) - 1) < 1e-12
        assert h.eta == horizons.area_coefficient(Fraction(1))


# ---------------------------------------------------------------- focusing

def test_the_forms_are_the_packages_clock_and_ruler() -> None:
    """The exact forms jacobson.clock_form, ruler_form are read off the package's clock and ruler (alphabet.clock,
    alphabet.ruler through gravity) and agree with gravity.clock, gravity.ruler at exact points not used to read
    them; with them N^2 = 1 - 2M/R at R = rho psi^2 (old map CRY-188, in Lean)."""
    u = sp.Symbol("u")
    for M in MASSES:
        for rho in (Fraction(25, 7), Fraction(5), Fraction(41, 3)):
            uu = sp.Rational(gravity.u_of(M, rho).numerator, gravity.u_of(M, rho).denominator)
            assert J.clock_form(u).subs(u, uu) == sp.Rational(*_nd(gravity.clock(M, rho)))
            assert J.ruler_form(u).subs(u, uu) == sp.Rational(*_nd(gravity.ruler(M, rho)))
            R = gravity.areal_radius(M, rho)
            assert gravity.clock(M, rho) ** 2 == gravity.schwarzschild_clock_squared(M, R)


def _zero(e: sp.Expr) -> bool:
    """e is exactly 0 as a rational function of its symbols."""
    return sp.cancel(sp.together(e)) == 0


def _nd(x: Fraction) -> tuple[int, int]:
    return x.numerator, x.denominator


def test_schwarzschild_has_no_focusing_source_in_any_null_direction() -> None:
    """Target: Schwarzschild's exterior is vacuum, R_ab = 0 (Schwarzschild 1916), so R_ab k^a k^b = 0 for every null k
    and light focuses only by its own expansion. Checked: the Ricci tensor of the package's isotropic form
    -N^2 dt^2 + psi^4 (d rho^2 + rho^2 dOmega^2), N and psi^2 the package's at u = M/(2 rho), vanishes identically,
    and R_kk vanishes exactly at sample places for null k in every direction of a set that spans."""
    M = sp.Symbol("M", positive=True)
    t, rho, th, ph = J.SPHERICAL
    g = J.isotropic_metric(M / (2 * rho), J.SPHERICAL)
    Ric = J.ricci(g, J.SPHERICAL)
    assert all(_zero(c) for c in Ric), Ric
    for n in J.directions():
        assert _zero(J.null_ricci(Ric, g, n))


def test_raychaudhuri_radial_light_in_vacuum() -> None:
    """Target: Raychaudhuri (1955) and Sachs for null bundles: d theta/d lambda = -theta^2/2 - sigma^2 + omega^2
    - R_ab k^a k^b. Checked on the package's Schwarzschild: the outgoing radial bundle's expansion, shear and twist are
    computed from nabla_b k_a (jacobson.radial_bundle); theta equals 2 (dR/d rho)/R d rho/d lambda with the package's
    areal radius R (gravity.areal_radius) and its light (gravity.light_speed, d t/d lambda = 1/N^2); sigma = omega = 0;
    and d theta/d lambda = -theta^2/2 exactly."""
    M = sp.Symbol("M", positive=True)
    rho = J.SPHERICAL[1]
    b = J.radial_bundle(M / (2 * rho))
    assert sp.simplify(b.sigma2) == 0 and sp.simplify(b.omega2) == 0
    assert sp.simplify(b.dtheta + b.theta ** 2 / 2) == 0
    for Mv in MASSES:
        for rv in (Fraction(4), Fraction(9, 2)):
            R = gravity.areal_radius(Mv, rv)
            dR = sp.diff(J.areal_form(M / (2 * rho)) , rho).subs({M: _q(Mv), rho: _q(rv)})
            drho_dlam = _q(gravity.light_speed(Mv, rv)) / _q(gravity.clock(Mv, rv)) ** 2
            want = 2 * dR / _q(R) * drho_dlam
            assert sp.simplify(b.theta.subs({M: _q(Mv), rho: _q(rv)}) - want) == 0


def _q(x: Fraction) -> sp.Rational:
    return sp.Rational(x.numerator, x.denominator)


def test_raychaudhuri_with_matter() -> None:
    """Target: Raychaudhuri's equation with a source, d theta/d lambda + theta^2/2 + sigma^2 = -R_ab k^a k^b, for the
    package's clock and ruler with any excess u(rho) (a ball, a shell, anything spherical): computed on both sides."""
    rho = J.SPHERICAL[1]
    u = sp.Function("u")(rho)
    b = J.radial_bundle(u)
    g = J.isotropic_metric(u, J.SPHERICAL)
    Rkk = sum(J.ricci(g, J.SPHERICAL)[a, c] * b.k[a] * b.k[c] for a in range(4) for c in range(4))
    assert _zero(b.dtheta + b.theta ** 2 / 2 + b.sigma2 + Rkk)
    assert not _zero(Rkk)


# ---------------------------------------------------------------- the equation of state

def test_clausius_on_a_local_horizon_gives_eight_pi_G() -> None:
    """Target: delta Q = T dS on a local Rindler horizon forces R_kk = 8 pi G T_kk (Jacobson 1995, eq. 8 pi G = 2 pi/eta
    in units hbar = c = 1). Checked: with T the reader's temperature at kappa (horizons.reader_temperature: its 2 pi
    from the phase of i), eta from the first law (horizons.area_coefficient), delta A from integrating Raychaudhuri
    (jacobson.focusing) and delta Q the boost flux (jacobson.flux_across), the ratio R_kk/T_kk that makes
    delta Q = T eta delta A tends to TURN/eta = 4 TURN as the patch shrinks, for every kappa."""
    for kappa in (0.2, 1.0, 5.0):
        errs = [abs(J.clausius_coefficient(kappa, lam0) / (4 * alphabet.turn()) - 1) for lam0 in (1e-1, 1e-2, 1e-3)]
        assert errs[0] > errs[1] > errs[2] and errs[2] < 1e-5, (kappa, errs)
    assert abs(J.einstein_coefficient() / (4 * alphabet.turn()) - 1) < 1e-9


def test_einstein_from_horizons_in_schwarzschild_vacuum() -> None:
    """Target: in vacuum the equation of state is R_kk = 0 for every null k (Jacobson 1995 with T_ab = 0). Checked: the
    residual R_kk - 4 TURN T_kk of jacobson.einstein_from_horizons on the package's Schwarzschild (no source) is
    exactly 0 at every sample place and direction, for M != 1 (M = 1 is checked in test_einstein_from_horizons)."""
    for M in MASSES:
        if M == 1:
            continue
        coeff, residual = J.einstein_from_horizons(M)
        assert abs(coeff / (4 * alphabet.turn()) - 1) < 1e-9 and residual == 0


def test_dust_ball_to_first_order() -> None:
    """Target: inside a ball of dust of density rho0 the equation of state R_kk = 8 pi rho0 (u.k)^2 holds to first order
    in M (Newton's limit: Laplace U = -4 pi rho0). The package has no interior solution and no matter source, so the
    test source is dust and the excess inside is Newton's u = M (3 R^2 - rho^2)/(4 R^3) continued from the package's
    u = M/(2 rho) outside. Checked: the residual R_kk - 4 TURN rho0 for null k (u.k = -1) has no term of order M."""
    res = J.dust_ball_residual()
    eps = sp.Symbol("eps")
    for n in J.directions():
        r = res(n)
        assert sp.simplify(r.subs(eps, 0)) == 0
        assert sp.simplify(sp.diff(r, eps).subs(eps, 0)) == 0


@expected_failure("the package's clock is tied to its ruler (N psi^2 = 1 - u^2): inside a ball of uniform density the "
                  "stress this forces is anisotropic, R_kk(radial) - R_kk(tangential) = c rho^2 + O(rho^4) with c != 0 "
                  "at the centre, so no perfect fluid (and no dust) of uniform density obeys R_kk = 8 pi (rho + p)(u.k)^2 "
                  "in every null direction")
def test_uniform_ball_obeys_the_equation_of_state() -> None:
    """Target: a ball of uniform density with isotropic pressure (Schwarzschild's interior, 1916) obeys the equation of
    state in every null direction: with u.k = -1, R_kk = 8 pi (rho + p), the same for every direction. The package has
    no interior: the test excess solves G_00 = 8 pi rho0 N^2 (uniform rho0) as a series about the centre
    (jacobson.uniform_ball_excess); the target asks R_kk(radial) - R_kk(tangential) = 0."""
    aniso = J.uniform_ball_anisotropy()
    assert sp.simplify(aniso) == 0, aniso


# ---------------------------------------------------------------- from null directions to the tensor

def test_null_directions_force_a_multiple_of_the_metric() -> None:
    """Target (Jacobson 1995, and Wald's textbook step): X_ab k^a k^b = 0 for every null k implies X_ab = f g_ab.
    Checked on symbolic tensors: the symmetric X with X(k, k) = 0 for the null k of jacobson.directions() form a
    space of dimension one, spanned by the metric (Minkowski's at a point, in an orthonormal frame)."""
    basis = J.null_kernel()
    assert len(basis) == 1
    X = basis[0]
    assert X == X[0, 0] * sp.diag(1, -1, -1, -1) or X == -X[0, 0] * sp.diag(-1, 1, 1, 1)


def test_bianchi_fixes_f_up_to_lambda() -> None:
    """Target: the contracted Bianchi identity nabla^a R_ab = (1/2) d_b R (old map CRY-143, open there), which with
    nabla^a T_ab = 0 turns R_ab - 8 pi T_ab = f g_ab into f = R/2 - Lambda, Lambda a constant of integration. Checked:
    jacobson.bianchi_residual vanishes identically on the package's isotropic form with any excess u(rho)."""
    rho = J.SPHERICAL[1]
    u = sp.Function("u")(rho)
    res = J.bianchi_residual(J.isotropic_metric(u, J.SPHERICAL), J.SPHERICAL)
    assert all(sp.simplify(c) == 0 for c in res), res


def test_lambda_is_de_sitters_horizon() -> None:
    """Target: Lambda, the constant the equation of state leaves free, is de Sitter's: static de Sitter
    -f dt^2 + dr^2/f + r^2 dOmega^2 with f = 1 - H^2 r^2 has G_ab + Lambda g_ab = 0 at Lambda = 3 H^2 (old map CRY-132),
    its horizon r = 1/H has surface gravity kappa = H, and Gibbons and Hawking's temperature
    horizons.gibbons_hawking_temperature(H) is kappa/TURN. So Lambda = 3 (TURN T_GH)^2: the free constant is read
    off the cosmological horizon, not fixed by the equation of state."""
    H = sp.Symbol("H", positive=True)
    g, x = J.de_sitter_metric(H)
    G = J.einstein_tensor(g, x)
    assert all(sp.simplify(c) == 0 for c in G + 3 * H ** 2 * g)
    assert sp.simplify(J.static_surface_gravity(g, x, 1 / H) - H) == 0
    for Hv in (0.5, 2.0):
        assert abs(3 * (horizons.turn() * horizons.gibbons_hawking_temperature(Hv)) ** 2 / (3 * Hv * Hv) - 1) < 1e-12


# ---------------------------------------------------------------- the old map

def test_old_map_clock_is_vacuum_for_two_bodies() -> None:
    """Old map STA-056 (Lean): for any harmonic excess the clock part satisfies Einstein's vacuum equations,
    R_00 = R_0i = 0, for any number of bodies at rest. Checked on the package's clock and ruler with the excess of two
    bodies u = M1/(2|x - a|) + M2/(2|x - b|) (the net's Green function is linear), at sample places."""
    for Ric in J.two_body_ricci_at_places():
        assert all(abs(complex(Ric[0, c])) < 1e-12 for c in range(4))


@expected_failure("the package's clock and ruler with two bodies' excess are no vacuum: R_ij != 0 between them, "
                  "bilinear in M1 M2 (old map STA-057), so R_kk != 0 with T_ab = 0 for some null k; two bodies held "
                  "at rest need a stress between them")
def test_two_bodies_at_rest_obey_the_equation_of_state() -> None:
    """Target: between two bodies there is no matter, so the equation of state demands R_kk = 0 for every null k
    (Jacobson 1995 with T_ab = 0). Checked on the package's clock and ruler with the two bodies' excess."""
    for Ric, g in J.two_body_ricci_at_places(with_metric=True):
        for n in J.directions():
            assert abs(complex(J.null_ricci(Ric, g, n))) < 1e-12


def test_old_map_einstein_at_rest_with_a_source() -> None:
    """Old map CRY-069 (Lean): for any excess U = 2u with psi = 1 + U/2, N = (2 - U)/(2 + U):
    G_00 psi^5 = -2 N^2 Laplace U (so G_00 = 8 pi rho N^2 iff Laplace U = -4 pi rho psi^5), G_0i = 0, and
    G_ij = 2 [U (U_ij - delta_ij Laplace U) - 3 U_i U_j + delta_ij |grad U|^2]/(4 - U^2). Checked exactly at a
    rational place for a polynomial U on the package's forms."""
    x, y, z = J.CARTESIAN[1:]
    U = (x * x + 2 * y * z + x * z + 3) / 10
    G, pt = J.einstein_tensor(J.isotropic_metric(U / 2, J.CARTESIAN), J.CARTESIAN), {x: sp.Rational(1, 3), y: sp.Rational(-1, 2), z: sp.Rational(2, 5)}
    lap = sum(sp.diff(U, v, 2) for v in (x, y, z))
    psi, N = 1 + U / 2, (2 - U) / (2 + U)
    assert sp.simplify((G[0, 0] * psi ** 5 + 2 * N * N * lap).subs(pt)) == 0
    for i in range(1, 4):
        assert sp.simplify(G[0, i].subs(pt)) == 0
    grad = [sp.diff(U, v) for v in (x, y, z)]
    for i, vi in enumerate((x, y, z)):
        for j, vj in enumerate((x, y, z)):
            d = 1 if i == j else 0
            want = 2 * (U * (sp.diff(U, vi, vj) - d * lap) - 3 * grad[i] * grad[j] + d * sum(q * q for q in grad)) / (4 - U * U)
            assert sp.simplify((G[i + 1, j + 1] - want).subs(pt)) == 0, (i, j)


# ---------------------------------------------------------------- the assembly

def test_einstein_from_horizons() -> None:
    """Target: imposing delta Q = T dS on every local horizon gives G_ab + Lambda g_ab = 8 pi G T_ab (Jacobson 1995).
    The pieces are in jacobson: a local horizon through any event (local_horizon: the reader's T and eta), its
    focusing (Raychaudhuri, integrated) and the flux across it; the chain gives the coefficient 4 TURN = 8 pi G and,
    on the package's Schwarzschild (M = 1), residual 0 in every null direction."""
    for piece in ("local_horizon", "focusing", "flux_across"):
        assert hasattr(J, piece), piece
    coeff, residual = J.einstein_from_horizons(Fraction(1))
    assert abs(coeff - 4 * alphabet.turn()) < 1e-8 and residual == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
