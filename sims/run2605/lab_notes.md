# Run 2605: Jacobson 1995, the Einstein equation of state, on the package's objects

Target: T. Jacobson, Phys. Rev. Lett. 75, 1260 (1995), "Thermodynamics of spacetime: the Einstein equation of state".
Demand delta Q = T dS at every local Rindler horizon, with S = eta A (eta = 1/4 in Planck units), T the Unruh
temperature kappa/TURN of the accelerated reader, delta Q the flux kappa int (-lambda) T_ab k^a k^b d lambda dA across
the generators, and dA from Raychaudhuri's focusing d theta/d lambda = -theta^2/2 - sigma^2 - R_ab k^a k^b. Together:
R_ab k^a k^b = (TURN/eta) T_ab k^a k^b = 8 pi G T_ab k^a k^b for every null k, hence G_ab + Lambda g_ab = 8 pi G T_ab.

No textbook law says why the package's clock and ruler should obey it, so the tests are the textbook:
`physics/tests/spacetime/test_jacobson.py` (the chapter), module `physics/spacetime/jacobson.py`.
Names checked free before writing (`ls`): sims/run2605, spacetime/jacobson.py, tests/spacetime/test_jacobson.py.

## Searched first

- `registry.py find Jacobson`: CRY-NEW-414 only (run 2595: Jacobson's first law dM = T dS passes; Einstein's equations
  from local horizons an expected failure). `find Einstein equation of state`, `find Raychaudhuri focusing`,
  `find Raychaudhuri`, `find null energy`, `find local horizon` (CRY-NEW-414 again): nothing else.
- `find Ricci` (54): STA-056 (old Lean: the clock part R_00 = R_0i = 0 for any harmonic excess, any number of bodies),
  STA-057 (old Lean: R_ij = 0 for one body, nonzero (-M1 M2/2 at a point) for two: the ruler is no vacuum beyond one
  body), EIN-047, EIN-059 (linearised GR), EIN-093.
- `find CRY-069`: CRY-069 (old Lean: Einstein at rest with a source: G_00 = 8 pi rho N^2 iff Laplace U = -4 pi rho
  psi^5, G_0i = 0, G_ij second order in U and not nought); CRY-143 (open: contracted Bianchi); CRY-188 (Lean: N^2 =
  1 - 2M/R at R = rho psi^2); CRY-114 (open: S = A/(4G) unique from T_H and Clausius; FCC boundary links per area
  differ from 1/4); CRY-132 (open: static de Sitter G + 3 H^2 g = 0, S_dS = pi/(G H^2)); CRY-451/453 (parked archive).
- `seen.py Jacobson Raychaudhuri focusing`: notes/HOLLOW-DIAMONDS.md H-051 (Jacobson, hollow: needs (i) eta A with
  one eta for every local horizon, (ii) Unruh, (iii) Raychaudhuri focusing from counts; FAIL if eta varies with
  direction, cubic anisotropy) and run 2595's notes. `seen.py Einstein equation state horizon entropy area`: H-051,
  CRY-453, CRY-445, CRY-646, nothing in the package.
- Package: horizons (run 2595: reader's weight, Unruh, area_coefficient eta = 1/4 from the first law), gravity (clock,
  ruler, areal radius, light speed), thermo.surface_bits (run 2700: Chebyshev shell 6r^2 + 2 places, 24r^2 + 24r + 8
  crossing links; sphere sqrt3/2 links per coordinate area). No curvature, no Raychaudhuri, no interior solution, no
  matter source T_ab, no de Sitter metric anywhere in the package.

## The chapter: the test list (written before any code)

Entropy as area
 1. test_bekenstein_quarter_from_the_shell_counts: places on the Chebyshev shell per crossing link and per unit
    coordinate area of the cube's faces -> 1/4 = horizons.area_coefficient.
 2. test_the_area_coefficient_is_one_for_every_local_horizon: Jacobson's eta must be the same for every local
    horizon, so the net's links across a flat patch per unit area must not depend on the patch's normal (H-051's
    fail criterion).
Unruh (reused, not redone)
 3. test_unruh_on_the_local_horizon: jacobson's local horizon reads horizons.reader_temperature(kappa) =
    unruh_temperature(kappa).
Focusing
 4. test_the_forms_are_the_packages_clock_and_ruler (+ CRY-188 N^2 = 1 - 2M/R).
 5. test_schwarzschild_has_no_focusing_source_in_any_null_direction: R_ab k^a k^b = 0 for every null k.
 6. test_raychaudhuri_radial_light_in_vacuum: theta of the outgoing radial bundle is 2 R'/R d rho/d lambda with the
    package's areal radius; sigma = omega = 0; d theta/d lambda = -theta^2/2.
 7. test_raychaudhuri_with_matter: d theta/d lambda + theta^2/2 + sigma^2 = -R_kk for any excess u(rho).
The equation of state
 8. test_clausius_on_a_local_horizon_gives_eight_pi_G: delta Q = T dS with T = reader's, eta = horizons' forces
    R_kk/T_kk = TURN/eta = 4 TURN (8 pi G), for any kappa.
 9. test_einstein_from_horizons_in_schwarzschild_vacuum: the residual R_kk - 4 TURN T_kk vanishes (T = 0).
10. test_dust_ball_to_first_order: inside a uniform ball (test dust; the package has none), with the Newtonian
    excess, the residual is second order in M.
11. test_uniform_ball_obeys_the_equation_of_state: a uniform ball of perfect fluid (Schwarzschild 1916) with the
    package's clock tied to its ruler (N psi^2 = 1 - u^2): R_kk/(u.k)^2 the same in every null direction.
From null directions to the tensor
12. test_null_directions_force_a_multiple_of_the_metric: X_ab k^a k^b = 0 for all null k => X_ab = f g_ab.
13. test_bianchi_fixes_f_up_to_lambda: nabla^a R_ab = d_b R/2 on the package's metric form (any u(rho)).
14. test_lambda_is_de_sitters_horizon: G + Lambda g = 0 for static de Sitter with Lambda = 3 H^2, its horizon's
    kappa = H, horizons.gibbons_hawking_temperature(H) TURN = kappa.
The old map
15. test_old_map_clock_is_vacuum_for_two_bodies (STA-056).
16. test_two_bodies_at_rest_obey_the_equation_of_state (STA-057 read through Jacobson: vacuum between two bodies).
17. test_old_map_einstein_at_rest_with_a_source (CRY-069).
The assembly
18. test_einstein_from_horizons: the pieces local_horizon, focusing, flux_across, and einstein_from_horizons
    returning coefficient 4 TURN and residual 0 on the package's Schwarzschild.

## Predictions (written before computing)

 1. PASS: (6r^2 + 2)/(24r^2 + 24r + 8) -> 1/4 and (6r^2 + 2)/(6 (2r)^2) -> 1/4.
 2. FAIL (expected failure): links per unit area across a flat patch = (1/4) sum over the four link pairs |v.n|:
    1 for an axis normal, sqrt2/2 for a face diagonal, sqrt3/2 for a body diagonal; the sphere's average is sqrt3/2
    (surface_bits). Cubic anisotropy.
 3. PASS.
 4. PASS.
 5. PASS: every Ricci component of the isotropic form vanishes identically.
 6. PASS.
 7. PASS (the identity is mathematics; it checks the code).
 8. PASS: coefficient = TURN/eta = 8 pi at the given turn.
 9. PASS.
10. PASS: residual/M^2 tends to a nonzero constant.
11. FAIL (expected failure): with uniform rho the excess solves Laplace U = -4 pi rho psi^5; the stress the tied
    clock implies is anisotropic at order r^2 near the centre (by hand: coefficient -12 U2^2/psi0 in
    U(U'' - U'/r) - 3 U'^2), so no perfect fluid of uniform density.
12. PASS: the solution space is one-dimensional, spanned by g.
13. PASS.
14. PASS.
15. PASS.
16. FAIL (expected failure): R_ij != 0 between two bodies, so R_kk != 0 with T = 0 for some null k.
17. PASS.
18. PASS.

## Results

Red first: `python -m physics.tests.spacetime.test_jacobson` failed on import (no `physics.spacetime.jacobson`).
Then: 19 tests, 16 pass, 3 expected failures, no failure; under 30 s after the slips below.

 1. PASS. (6r^2 + 2)/(24r^2 + 24r + 8) and (6r^2 + 2)/(6 (2r)^2) -> 1/4 = horizons.area_coefficient; the axis
    patch carries 1 link per unit coordinate area, as the cube's faces do (24r^2 links on 24r^2 area).
 2. EXPECTED FAILURE, as predicted. Links across a flat patch per unit coordinate area, (1/4) sum_pairs |v.n|:
    1 (axis), sqrt2/2 = 0.7071 (face diagonal), sqrt3/2 = 0.8660 (body diagonal), 0.8018 for n = (1, 2, 3).
    Fact test: the average over all normals is sqrt3/2 = surface_bits.sphere_link_density_limit (exact).
 3. PASS (reused: local_horizon(kappa).temperature is horizons.reader_temperature).
 4. PASS. The forms read off alphabet.clock/ruler at u = 1/10, 2/10, 3/10 are (1 - u)/(1 + u) and (1 + u)^2; they
    agree with gravity at nine other exact places; N^2 = 1 - 2M/R (CRY-188) exact.
 5. PASS. Every Ricci component of -N^2 dt^2 + psi^4 (d rho^2 + rho^2 dOmega^2) at u = M/(2 rho) is 0 identically;
    R_kk = 0 for all 17 directions.
 6. PASS. theta = 2 (dR/d rho)/R x 1/(N psi^2) with R = gravity.areal_radius, sigma = omega = 0,
    d theta/d lambda = -theta^2/2; k is geodesic.
 7. PASS. d theta/d lambda + theta^2/2 + sigma^2 = -R_kk for any u(rho), R_kk not 0.
 8. PASS. R_kk/T_kk forced by delta Q = T eta delta A: relative error to 4 TURN = 0.0449, 4.19e-4, 4.19e-6 at
    lambda0 = 0.1, 0.01, 0.001, the same for kappa = 0.2, 1, 5 (kappa cancels); Richardson limit 25.13274122900 against
    4 TURN = 25.13274122872 (1.1e-11).
 9. PASS. residual 0 (exact) at rho = M, 2M, 5M, 17 directions, M = 1, 3/2, 7.
10. PASS. Dust ball (radius 1, mass eps, Newton's excess inside, rho0 = -Laplace(2u)/(4 pi)) at rho = 1/2: the residual
    R_kk - 4 TURN rho0 starts at eps^2: -153/8 eps^2 (pole direction), -463/24 eps^2 ((-2/3, -2/3, 1/3)), -39/2 eps^2
    ((-1, 0, 0)). Newton's limit holds; the second order is direction-dependent.
11. EXPECTED FAILURE, as predicted. With uniform rho0 the centre's excess is u = u0 - (TURN/6) rho0 psi0^5 rho^2 + ...
    (psi0 = 1 + u0; G_00 = 8 pi rho0 N^2 is Laplace(2u) = -4 pi rho0 psi^5, CRY-069), and
        R_kk(radial) - R_kk(tangential) = 2 TURN^2 rho0^2 psi0^4 rho^2 / (3 (u0 - 1)) + O(rho^4)   (= 8 pi^2 ...)
    negative for 0 < u0 < 1. On any spherical excess, written in u, u', u'':
        R_kk(radial) - R_kk(tangential) = 2 (u u'/rho - u u'' + 3 u'^2)/((u - 1)(u + 1)^5),
    zero for u = M/(2 rho) (vacuum) and nonzero at the centre of any uniform ball.
12. PASS. The symmetric X with X(k, k) = 0 on the 17 null directions form one dimension, spanned by g.
13. PASS. nabla_a R^a_b - (1/2) d_b R = 0 identically on the form with any u(rho).
14. PASS. Static de Sitter: G + 3 H^2 g = 0, kappa = H at r = 1/H, TURN T_GH = H.
15. PASS (STA-056). R_00 = R_0i = 0 to 1e-12 for M1 = 1 at z = 1, M2 = 2 at z = -1, at three places.
16. EXPECTED FAILURE, as predicted (STA-057). At (1, 1, 0): R_ij = diag(-16/27, -16/27, 32/27) (traceless);
    R_kk = 0.098, -0.033, -0.049 in the first directions; nonzero at all three places.
17. PASS (CRY-069). G_00 psi^5 = -2 N^2 Laplace U, G_0i = 0, the G_ij formula, exactly at a rational place.
18. PASS. jacobson.local_horizon, focusing, flux_across exist; einstein_from_horizons(1) gives coefficient 4 TURN
    and residual 0.

Guards: test_numbers, test_sides, test_config, test_turn pass; test_horizons (unchanged) and test_gravity pass as
before.

What is new relative to the records: H-051 (hollow) gets its three pieces on the package: (i) eta = 1/4 from the
shell counts, but eta per flat patch depends on the normal (H-051's own fail criterion, met); (ii) Unruh (run 2595);
(iii) Raychaudhuri on the package's clock and ruler. CRY-NEW-414's expected failure (Einstein from local horizons)
now has its pieces and the coefficient 8 pi G = TURN/eta. STA-056, STA-057, CRY-069, CRY-188 (old Lean) hold on the
current package's forms; STA-057 read through Jacobson: two bodies at rest violate the equation of state in vacuum.
New: inside any uniform ball the package's tied clock (N psi^2 = 1 - u^2) forces an anisotropic stress at order
rho^2, so no perfect-fluid ball of uniform density; Newton's dust ball holds to first order only. CRY-143 (contracted
Bianchi, open) and CRY-132 (de Sitter G + 3 H^2 g = 0) checked on sympy forms.

## Slips

- First uniform-ball code ran the Einstein tensor of the series excess through sympy's series: 155 s and a
  RecursionError. Rewritten on jets (u, u', u'' as symbols): 5 s.
- test_raychaudhuri_with_matter expanded R_kk before cancelling: 145 s; without the expand 0.8 s.
- First test-timing script was named timeit.py in the scratchpad and shadowed the standard module (a double run).

## Limits

- Jacobson's principle (delta Q = T dS at every local horizon) is put in; the package does not count it.
- The curvature is of the continuum form -N^2 dt^2 + psi^4 dx^2 (config law_geodesic_metric), not of the net.
  Raychaudhuri for a bundle of the net's own links is open.
- The package has no interior and no T_ab: the balls are test sources (Newton's dust; the uniform series).
- The 1/4 of the shell counts is at one nat a place on an axis-faced shell; other patch normals give other numbers.
