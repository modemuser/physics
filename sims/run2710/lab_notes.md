# Run 2710: closing the dark sphere (nothing passes the clock's stop; spin gravitates once)

## Searched first
- Coordinator (rule 20): H-126 "spin gravitates like orbital motion: J = L + S" (Belinfante 1940; Lense-Thirring; MTW),
  state part, tied to CRY-1975; EIN-083 (failed: spin counted twice) and EIN-079 (drag 2J/r^3) the same miss; nothing
  on modes continued through the clock's stop.
- Mine: `registry.py find Belinfante`: CRY-NEW-447 only. `find continued through`: CRY-NEW-424 only (the continuation
  this run removes). `find spin orbit conserved`, `find Unruh state`, `find redshift exponential Hawking`: 0.
  `seen.py Kobzarev`, `seen.py gravitomagnetic moment`, `seen.py frame dragging spin`: 0.
- Reference checked (OSTI record; a 2001 arXiv citation): I. Yu. Kobzarev and L. B. Okun, Zh. Eksp. Teor. Fiz. 43,
  1904 (1962) [Sov. Phys. JETP 16, 1343 (1963)], "On the gravitational interaction of fermions": the fermion-graviton
  vertex at zero momentum transfer is fixed by the conserved generators (no anomalous gravitomagnetic moment).
- New relative to: CRY-NEW-424 (run 2606), CRY-NEW-445 (2705), CRY-NEW-446 (2706), CRY-NEW-447 (2707), CRY-1975 (2186).
- (run2709 was taken by the hydrogen agent at the same minute; this is run 2710.)

## Tested
Part 1: nothing in the package evaluates a mode, count or wave beyond the clock's stop (N >= 0 wherever N enters);
Hawking's T = 1/(8 pi M) (with P = 1/(15360 pi M^2), t = 5120 pi M^3, Page) from the outside alone.
Part 2: the far field's angular momentum is the total J = L + S, each once (H-126; Kobzarev and Okun 1962).

## Predictions (BEFORE computing)
1. Guard, red today: gravity.clock(M, rho < M/2) returns N < 0 and gravity.shares alpha < 0; evaporation.crowd_ratio,
   crowd_log continue inside; echoes.tortoise(M, R < 2M) returns a complex number (mpmath log of a negative);
   spinning.tortoise inside r_+ complex; evaporation.proper_distance inside returns a number.
2. Hawking without the continuation: kappa = dN/dl at the stop, N'/psi^2 = 1/(4M) exactly (l the ruler's length).
   Along ingoing light the infaller's own ticks left to the stop are l (int N dt = int psi^2 drho), and
   d ln l/dt -> -N/l -> -kappa: the infaller's count runs out as e^(-kappa t) of the outside's ticks (run 2706's
   freeze in closed form). A count steady in the infaller's own ticks, e^(i x), x = e^(-kappa t), read in the outside's
   ticks over t in (-inf, inf) (x > 0 only: the stop approached, never passed): F(nu) = int dt e^(i nu t) e^(i x)
   = Gamma(-i nu/kappa) (-i)^(i nu/kappa)/kappa, |F(-E)|^2/|F(E)|^2 = e^(-TURN E/kappa): T = kappa/TURN to 1e-12.
   Expect reached; Stefan-Boltzmann, P, t_evap, Page unchanged (they rest only on T_H). What it rests on: the arriving
   count is steady in its own ticks up to the stop (the freeze: its own ticks converge), not a continuation.
3. Spin: rotation invariance of the step, D(q) = (q x d_q)_z W(q) + i [S_z, W(q)] (S = walk_spin.spin_generators),
   vanishes faster than q (expect O(q^3) at least on the positive-energy octet), while with L_z alone or with
   L_z + 2 S_z it is O(q): the walk's conserved rotation generator is J = L + S, S weighted once. The momentum density
   whose first moment is that conserved J is Belinfante's, pi_B = pi + curl(s)/2 (pi's own moment: L, spin part 0,
   run 2707): spin drags 1 per unit S, the orbit 1 per unit L, ratio 1 at every m (not 2r/(1+r): the energy flux,
   which differs from the momentum density by r = m/tan m on the walk, is not the gravitomagnetic source).
   Risk: if spin_generators do not commute with W(0, m) on all sixteen components, D = O(1); then only on the octet.

## Seen red first
- tests/spacetime/test_freeze.py (new: test_nothing_is_evaluated_beyond_the_stop, test_the_clock_is_never_negative,
  test_no_way_round_the_stop): 2 FAIL. Continued beyond the stop: echoes.areal, light_time, tortoise (complex
  r_* = -0.386 + 6.283 i), evaporation.crowd_rate_along_light, crowd_ratio (-1/9), proper_distance (-0.448), gravity's
  areal_radius, carrier_weight_in_field, circular_angular_momentum_sq, clock (-1/9), clock_index, light_speed, ruler,
  schwarzschild_clock_squared (-1), shares (alpha = -1/8), static_acceleration, u_of, horizons.proper_acceleration,
  kerr_newman.clock_sq, spinning.clock_sq, spinning.tortoise (complex), two_bodies.source_factor. Ways round the stop:
  evaporation.crowd_log, mode_amplitude, mode_share, mode_weight, radiated_energy. Prediction 1 held (and more).
- test_evaporation (new freeze-rate tests): AttributeError, TypeError. test_kerr_newman (new rotation tests):
  AttributeError; the target test_spin_drags_like_orbit was an expected failure.

## Results
1. Guard: gravity.u_of refuses u > 1 (rho < M/2) with one refusal gravity.beyond_the_stop; R < 2M refused in
   schwarzschild_clock_squared, circular_angular_momentum_sq; echoes.tortoise -inf at R = 2M, refused inside;
   echoes.light_time infinite to the stop, refused inside; evaporation.proper_distance, spinning.clock_sq / tortoise /
   infall_proper_time, kerr_newman.clock_sq refuse inside r_+. horizons.proper_acceleration and
   two_bodies.source_factor refuse through gravity (files not touched). Green.
2. Hawking from outside: kappa_of = N'/psi^2 at the stop = 1/(4M) exactly; freeze_rate N/l = kappa (1 + O(d/M)):
   within 3 10^-k at d = 10^-k M; d ln(ticks left)/dt from the closed-form light time = -kappa to 1e-4 at d = 1e-6 M.
   mode_weight = horizons.reader_weight(E, kappa) = e^(-TURN E/kappa) (to 1e-12); reader_weight at the freeze rate
   read 1e-14 M from the stop equals it to 1e-12. T = kappa/TURN = 1/(8 pi M) to 1e-12, every E. Stefan-Boltzmann
   TURN^2/240, P = 1/(15360 pi M^2), t = 5120 pi M^3, Page, Zurek: unchanged, green (23 ok in test_evaporation).
   Removed: crowd_log, mode_amplitude, finite_way, the 'way' argument. Prediction 2 held.
3. Spin: the step's first-order rotation equations (q_a d_b - q_b d_a) W + i [G_c, W] = 0 have a 5-dimensional
   homogeneous part (identity and four more, all commuting with G_x, G_y: the step's internal symmetries, rotation
   scalars). The least solution (rcond 1e-7) has residual 4e-11 relative; [G_x, G_y] - i G_z = 7e-15, 4e-15, 1e-15 at
   m = 0.1, 0.3, 0.6; Casimir {0 (x2), 3/4 (x8), 2 (x6)}; <G_z> = <S_z> = 0.5 on spin_up_at_rest. Relative misses:
   L alone ~ 1, L + 2S ~ 1, L + S (S on all sixteen) ~ 0.4: S_z alone is not the generator; G = S + X with X zero on the
   positive-energy rest sector (1e-13) and nonzero on the spin-0 and spin-1 components. g_grav = 1 at m = 0.1, 0.3,
   0.6 (TargetReached; mark removed). config spin_drag_source removed, with the 'link current' and 'symmetric'
   branches. Prediction 3 held except its risk: S_z alone fails on all sixteen (as feared), the completion G fixes it.
4. One picture at the stop: the freeze. gravity.walk_turn_back_clock restated (docstring) as what happens OUTSIDE the
   stop: the walk's bounded band turns a massive walker back at N = N0 m/(pi - m) > 0, before the stop; light (m -> 0)
   not turned back, freezes. spinning.walk_turn_back_links (run 2706's wave reading, already withdrawn there) and its
   test left the package.

## Slips
- First exploration of G (lstsq at the default rcond) gave <G_z> = 0.5375 at m = 0.3 and generators that did not close
  (0.026): finite-difference noise on the 5 null directions; with the null directions cut (rcond 1e-7) the least
  solution closes to 1e-15 and gives exactly 1/2. The noisy numbers are withdrawn.
- test_gravity's inversion test evaluated gravity's functions at rho < M/2; now checked on the projection's own
  u -> 1/u (modem.projection), outside the stop only. test_evaporation's WAL-051 test ran k < 10 (inside): now outside.
- First rewrite of that inversion test compared u_inv psi^2 instead of rho_inv psi^2.
- run2709 was taken by the hydrogen agent in the same minute: this is run 2710.

## Limits
- Hawking's T rests on the arriving count being steady in its own ticks up to the stop (the freeze; Unruh's state in
  standard words, now read outside only); the 2 pi is the phase of the shared i in the damped power integral.
- The rotation generator is a first-order (wide packet) result; the cubic step's higher orders not examined. That the
  far field's angular momentum is the conserved one is the step argued, not a theorem of the package's flow.
- The walk's band edge still returns a massive walker before the stop while counts carried by ticks freeze: both say
  nothing passes the stop; they differ before it, at the Planck scale (open).
- horizons.py's docstring still calls the reader-to-horizon tie (WAL-049) a put-in; not touched (not mine).
- test_turn found older spellings in these modules (runs 2705 to 2707): 2 sp.pi in spinning.ring_far_field_coefficient,
  complex(re, im) in echoes.ringdown and spinning.kerr_ringdown, mpmath.e in echoes.barrier_transmission, math.pi/2 in
  test_spinning and test_kerr_newman: now alphabet.turn_exact, alphabet.i, mpmath.exp, alphabet.turn()/4. Green.
