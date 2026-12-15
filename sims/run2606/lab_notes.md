# Run 2606: Hawking from the crowd, evaporation, the Page curve (the cube's corner hbar G k_B)

The chapter is the tests: `physics/tests/spacetime/test_evaporation.py`, module `physics/spacetime/evaporation.py`.
No textbook law says how a horizon's count gives its temperature, so the tests are the textbook: the published
targets plus the old map's statements, each checked against the CURRENT package (spacetime.gravity's clock and ruler,
modem.dictionary's crowd, spacetime.horizons), never re-implemented to pass. Framed in counts and possibilities:
the crowd's 1/T = ln(alpha/omega), the two possibilities of a mode in the observer's grid (outside and inside the
clock's stop), the hole's and the radiation's possibilities. "Horizon" is the standard one (a black hole's).

## Searched first

- `registry.py find Hawking crowd temperature`: nothing with all three words.
- `find evaporation`: WAL-158 (open question: a horizon that gives off heat and shrinks), WAL-195 (open: does the
  heat carry out what fell in, the Page curve), CRY-082 (open; target Lean: Rindler limit kappa = 1/(4M), Tolman-Unruh
  T_H, KMS, dT_H/dM = -1/(8 pi M^2) < 0, M(t) = (M0^3 - 3Ct)^(1/3), lifetime M0^3/(3C) for any put-in C), CRY-176
  (open; target Lean: uRad = (pi^2/15) T^4, C_SB = 1/(15360 pi), t = 5120 pi M0^3, 1+1D Dirac flux (pi/12) T^2 and
  entropy flux (pi/6) T), CRY-179 (open; target Lean: Page curve on a free-fermion model, S_tot = 0, S_int = S_ext <=
  min(|a|, |b|) ln 2, S_ext = 0 at complete evaporation, Hayden-Preskill I(R:E) + I(R:L) = 2 S_R), CRY-451/470/472/
  479/481 (parked archives of those Lean targets), CRY-858 (the crowd 1/T = ln(alpha/omega); T_H and evaporation only
  "with one further assumption (F): periodic in turned time"), CRY-1298 (Hartle-Hawking: nothing evaporates if
  single-valuedness means Euclidean regularity of the two-sided state), CRY-1443 (queue chain flux), CRY-NEW-414 (run
  2595: the horizons chapter).
- `find Page curve`: WAL-195, CRY-179, CRY-470, CRY-NEW-414.
- `find WAL-049`: WAL-049 (put-in, "Premise R: what a horizon shows is what a reader at it finds", weight
  exp(-2 pi W/kappa); Lean TopDown/Horizon/AreaOverFour.pieces_give_ways), WAL-050 (S = 4 pi M^2 from W and R),
  WAL-051 (the share 64 M^2 r^2/(2r + M)^4 <= 1; R carries the 2 pi), WAL-032 (T S = M/2 for T = c kappa; A/4 iff
  c = 1/(2 pi)), WAL-042 (reader's weight), WAL-114 (first law from the textbook), WAL-115 (light's length grows at
  kappa l; the signal l^(i W/kappa) is the textbook's), BOT-243 (the clock as a reader's pitch, eta = 2 phi).
- `seen.py Hawking evaporation lifetime` and `seen.py Page curve entanglement radiation`: the same records in MAP.md
  and crystal.jsonl; no package code.
- Config: WAL-049 is NOT a Setting. It lives only in the docstring of spacetime/horizons.py ("stays a put-in of the
  chain"). What it supplies there: the identification of the far reader's weight exp(-TURN W/kappa) with what the
  horizon shows, i.e. the step from the reader's computed weight (horizons.reader_weight at g = kappa) to Hawking's T_H.
- Package: no Planck integral, no Stefan-Boltzmann function (only the CODATA check
  test_views_of_the_basics::test_c_in_statistical_is_in_the_stefan_boltzmann_constant, typed paper's pi), no
  luminosity, no lifetime, no Page formula. cube.LAWS carries the textbook groups "Hawking luminosity" (1/15360, pi^-1)
  and "Hawking lifetime" (5120, pi^1) as borrowed labels. thermo.surface_bits has reduced_density_matrix and
  von_neumann_entropy; quantum.gravity_entangles the one-shared-i pair tables.

## The test list (the chapter), written before the code

1. Hawking from the crowd (target: T_H = kappa/TURN = 1/(8 pi M), Hawking 1975)
   1a. the crowd's 1/T = ln(alpha/omega), carried along the package's outgoing light, runs at kappa = 1/(4M) in far time
       at the stop (d ln N/dt = N'/psi^2 -> kappa); the closed-form light time t(rho) has t - ln N/kappa -> constant.
   1b. inside the stop the package's shares have alpha < 0; the crowd's 1/T there is ln|alpha/omega| plus a half turn.
   1c. TARGET: a far steady turn e^(-i E t) is (alpha/omega)^(-i E/kappa) in the crowd's ratio; continued through the stop
       its two possibilities weigh w = e^(-TURN E/kappa); the crowd reads w as its omega/alpha: 1/T = TURN E/kappa,
       T = kappa/TURN for every E = T_H.
   1d. the finite count picks the way round: with e^(+TURN E/kappa) the share runs to 1 and the radiated count diverges.
   1e. the crowd's weight equals the reader's computed weight (horizons.reader_weight, WAL-042) to 1e-12.
2. Evaporation (Hawking 1975; Page 1976)
   2a. Stefan-Boltzmann from the crowd's whole counts (Planck's occupation 1/(e^(E/T) - 1)): u = (pi^2/15) T^4,
       sigma = pi^2/60; the integral by quadrature equals the Bernoulli form; against CODATA's sigma (k_B, hbar, c).
   2b. TARGET: P = sigma A T_H^4 = 1/(15360 pi M^2), A = 16 pi M^2 the package's area at the stop; against cube.LAWS.
   2c. TARGET: t = 5120 pi M0^3 (G = hbar = c = 1), the M^3 law exactly; M(t)^3 = M0^3 - 3 C t; RK4 of dM/dt = -P(M)
       ends at t_evap; the SI form 5120 pi G^2 M^3/(hbar c^4) with CODATA.
   2d. the high-frequency (geometric optics) cross-section 27 pi M^2 = pi b_c^2 from the package's light circle R = 3M.
   2e. EXPECTED FAILURE: Page 1976's rates need greybody factors Gamma(E) for each spin and the species (neutrinos,
       gravitons); the package has no wave scattering off the barrier at the light circle.
3. The Page curve (Page 1993)
   3a. Page's average S_(m,n) = sum_(k=n+1)^(mn) 1/k - (m - 1)/(2n), exact Fractions; against the Lloyd-Pagels
       eigenvalue density for m = 2 by quadrature (1e-12).
   3b. against random pure states built with the chronon's i (surface_bits' reduced entropy), Monte Carlo.
   3c. the curve over k of n bits: symmetric (the total is pure, S_rad = S_hole), turns at half, within 1/2 nat of
       min(k, n - k) ln 2, zero at both ends.
   3d. TARGET: over the evaporation of 2, the hole's bits S_BH/ln 2 = (A/4)/ln 2; the turn when half the initial entropy
       has left: M = M0/sqrt 2, t_Page = (1 - 2^(-3/2)) t_evap; the curve rises to t_Page and falls to 0 at t_evap.
   3e. one-shared-i pairs of gravity_entangles: the two sides' entropies are equal (pure total).
   3f. Zurek 1982: the radiated crowd's entropy is 4/3 of the hole's loss (geometric optics), the coarse count.
4. The old map's statements against the current package
   WAL-032 (T S = M/2; S = A/(8 pi c) for T = c kappa; A/4 iff c = 1/TURN), WAL-050 (S' from the weight, S = 4 pi M^2),
   WAL-051 (the share 64 M^2 rho^2/(2 rho + M)^4 <= 1, greatest at the stop), WAL-115 (light's length grows at
   kappa l), CRY-082 (dT/dM < 0; M(t), lifetime), CRY-176 (uRad, C_SB, t_evap, 1+1D Dirac flux and entropy flux),
   CRY-179 (pure total, S_int = S_ext <= min ln 2, empty interior gives 0, Hayden-Preskill), CRY-858 (evaporation
   numbers).

## Predictions (before running)

- 1a, 1b, 1d, 1e pass. 1c passes: T_H comes from the crowd's own ratio, with ONE step left: the mode is one function of
  the crowd's ratio alpha/omega through the stop (the count passes the stop unmarked). That is WAL-049's content in
  count form; no reader at the horizon is used. The way round is forced by the finite count.
- 2a-2d pass exactly (Fractions for the coefficients). 2e expected failure.
- 3a-3f pass; the Monte Carlo to about 0.02 nat.
- 4: all pass; CRY-176's 1+1D fluxes pass with the crowd's Fermi share.

## Results

`python -m physics.tests.spacetime.test_evaporation`: 22 pass, 1 expected failure, under 4 s. Red first (ImportError:
no module), then green. Guards: test_turn, test_numbers, test_config, test_sides pass; test_horizons unchanged
(13 ok, 3 xfail); thermo/test_surface_bits passes.

1. Hawking from the crowd.
   1a PASS: d ln(alpha/omega)/dt along outgoing light = N'/psi^2, exactly 1/(4M) at the stop; t(rho) - ln N/kappa settles
      (successive differences 4.0e-6, 4.0e-10, 4e-14 at eps = 1e-3, 1e-5, 1e-7, 1e-9, M = 1); the closed form's slope is psi^2/N to 1e-8.
   1b PASS: inside the stop alpha < 0 < omega; the crowd's log gains +-half a turn.
   1c TARGET REACHED: the mode's two possibilities weigh w = e^(-TURN E/kappa) (M = 1, E = kappa: 0.0018674427 =
      e^(-2 pi)); the crowd's 1/T = ln(alpha/omega) of the mode is TURN E/kappa, T = kappa/TURN = 0.0397887 = 1/(8 pi)
      for every E, equal to horizons.hawking_temperature to 1e-12. It moves as 1/TURN under config.override(turn=...).
   1d PASS: the other way round gives share -> 1 and a radiated energy growing as E^2; the finite way's total is
      (pi^2/12) T^2 to 1e-9.
   1e PASS: the crowd's weight equals horizons.reader_weight (WAL-042's Gamma integral) to 1e-10.
2. Evaporation.
   2a PASS: int x^3/(e^x - 1) = Gamma(4) zeta(4) = pi^4/15 (zeta(4)/TURN^4 = |B_4|/(2 4!) = 1/1440); u = TURN^2 T^4/60,
      sigma = TURN^2/240 = pi^2/60 = 0.16449; with CODATA k_B, hbar, c: CODATA's sigma to 1e-8.
   2b TARGET REACHED: P TURN = 1/(7680 M^2), i.e. P = 1/(15360 pi M^2) = cube.LAWS "Hawking luminosity".
   2c TARGET REACHED: t/TURN = 2560 M0^3, t = 5120 pi M0^3 (16084.95 at M0 = 1); t(2M) = 8 t(M) exactly; RK4 of
      dM/dt = -P(M) agrees with (M0^3 - 3Ct)^(1/3) to 1e-8; SI form 5120 pi G^2 M^3/(hbar c^4) = 5120 pi (M/m_P)^3 t_P.
   2d TARGET REACHED: b_c^2 = R^2/N^2 at R = 3M is 27 M^2 exactly; the geometric-optics rate is 27/16 of the area's
      (P TURN = 9/(40960 M^2)).
   2e EXPECTED FAILURE: no greybody factor (no wave scattering off the barrier at the light circle), no neutrinos or
      gravitons: Page 1976's rates are not reached.
3. The Page curve.
   3a PASS: Page's S_(m,n) exact; S_(2,2) = 1/3; against the Lloyd-Pagels density for m = 2, n = 2..6 to 1e-12.
   3b PASS: 200 uniform pure states (amplitudes a + i b, i the chronon's) on 8 qubits, k = 1, 3, 4: within 4 sigma.
   3c PASS: n = 6, 10, 11: symmetric, rising to n/2, within half a nat of min(k, n-k) ln 2, zero at the ends.
      n = 10: 0, 0.692, 1.379, 2.049, 2.648, 2.966, 2.648, ...
   3d TARGET REACHED: S_BH/TURN = 2 M^2 (A/4) from the crowd's T_H and the first law; n = 12 bits at M0 = 0.8136;
      the curve over the bit times rises to t_6 = 5599.5 and falls to 0 at t_evap = 8661.9; t_Page/t_evap =
      1 - 2^(-3/2) = 0.64645 to 1e-12.
   3e PASS: gravity_entangles' pair, 'each possibility': S(A) = S(B) > 0; 'as read': 0 on both.
   3f TARGET REACHED (Zurek 1982): the radiated whole counts carry 4/3 of the hole's loss of entropy (1.3333333333).
4. The old map.
   WAL-032 PASS (T S = M/2; S(c) = 2M^2/c; A/4 only at c = 1/TURN). WAL-050 PASS on the crowd's weight (slope 8 pi M,
   S = 4 pi M^2). WAL-051 PASS (share 64 M^2 rho^2/(2 rho + M)^4 <= 1, one only at the stop, exact). WAL-115 PASS
   (N/l -> kappa; t - ln l/kappa settles): what was a put-in there is now computed from the package's ruler and light.
   CRY-082 PASS (dT/dM = -1/(8 pi M^2); lifetime M0^3/(3C)). CRY-176 PASS (uRad, C_SB, t_evap; 1+1D Dirac flux
   (pi/12) T^2 and entropy flux (pi/6) T on dictionary.fermi_share). CRY-179 PASS on generic (not only Gaussian)
   pure states: S_tot = 0, S_int = S_ext <= min ln 2, empty interior 0, I(R:E) + I(R:L) = 2 S_R. No old statement fails.

## WAL-049

As worded ("what a horizon shows is what a reader at it finds") it is no longer used: no reader stands at the horizon in
the chain. What remains, counted once: the mode is one function of the crowd's ratio alpha/omega through the stop (the
count passes the stop unmarked), so its inside possibility is the half-turn continuation of its outside one. The
package supplies the rest: the ratio's rate kappa along light, alpha < 0 inside, the finite count that fixes the way
round, the crowd's 1/T = ln(alpha/omega), the one turn. In the standard theory this step is the regularity of the
state at the horizon (Unruh's state, positive frequency in the Kruskal coordinate).

## What is new relative to the records

- CRY-858 had T_H only under (F), periodicity in turned time; here T_H comes from the crowd of a mode, with the step
  above. CRY-NEW-414 (run 2595) had T_H through the reader at the peel rate with WAL-049; here the same weight without
  the reader, and the two routes agree to 1e-10.
- WAL-158, CRY-176: evaporation now in the package, the luminosity and the M^3 lifetime exactly, from a Stefan-Boltzmann
  constant computed from whole counts (the package had only a CODATA check of sigma).
- WAL-195, CRY-179: Page's curve in the package over the hole's bits and the evaporation's times; the turn at
  1 - 2^(-3/2) of the lifetime.
- WAL-115's "length grows at kappa l" is computed from the package's ruler, not put in.

## Slips and limits

- Slip: the first light-time test lost digits at eps = 1e-9 (ln of 2 rho/M - 1 in floats); x - 1 now taken exactly.
- Slip: the luminosity check compared P TURN M^2 to the textbook's coefficient of 1/pi without the factor 2; fixed in
  the test (2 x 1/15360 = 1/7680).
- Slip: a cube root written 1/3 was caught by test_numbers; now math.cbrt.
- Left out of the rates: greybody factors (the barrier at the light circle), neutrinos and gravitons, massive species
  when T_H passes their masses, and the hole's back-reaction; the photon rate is with the horizon's area, the
  geometric-optics capture area 27 pi M^2 gives 27/16 of it.
- The Page curve rests on Page's typical pure state of hole and radiation; the radiation's dimension is taken as
  the hole's lost one (fine-grained), while its coarse count carries 4/3 of the loss (3f).
