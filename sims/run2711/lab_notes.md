# Run 2711: the temperature of a moving body (open since 1907) and the microwave sky seen in motion

## Searched first
- Coordinator (rule 20): no record on the temperature of a moving body; nearby WAL-042 (the reader's weight
  exp(-2 pi omega/g), spacetime/horizons.reader_weight), BOT-243 (the horizon's and the reader's mirror), the book
  section "the hinge: a period is not yet a temperature".
- Mine: `registry.py find` "moving body temperature", "Doppler temperature", "CMB dipole", "Ott Planck temperature",
  "temperature boost", "Landsberg", "cosmic microwave": 0 records each. `seen.py` "temperature boost", "Landsberg",
  "cosmic microwave", "Unruh reader weight": 0 lines. `find Unruh`: 36 records (WAL-041/042/043, WAL-049 put-in,
  PRJ-013, CRY-111 Tolman, CRY-454..456, CRY-NEW-424, ...); `find Tolman`: CRY-111 (Tolman's law, proven).
  established.json: no entry for the dipole or a moving body's temperature (one for the horizon problem, one for N_eff).
- Package read: thermo/temperature.py (1/T = ln(E_o/E_e) on the sides; ln(alpha/omega) on the lens; Tolman
  T_loc = T_inf e^{2y}); alphabet.py:282 (1/T = ln(alpha/omega) = ln N, the holon's inverse temperature);
  thermo/information (1/T = dH/d omega, the stream); spacetime/horizons.py (T = a/TURN, thermal share
  1/(e^{TURN E/kappa} + 1), reader_weight); spacetime/evaporation (whole counts 1/(e^{k/T} - 1) on modes d^3k);
  observer.py (the lens: screen_boost(y), boost_frame, seen_four_momentum); laws test
  test_einstein_inverse_T_is_twice_the_log_of_the_doppler_factor (ln N = 2 ln(nu'/nu)).
- New relative to: WAL-042 (the weight), CRY-111 (Tolman), CRY-NEW-424 (Hawking from the crowd).

## Tested
1. Target (Planck 2018 I, A&A 641, A1, Table 2 and Sect. 2; FIRAS T0, Fixsen 2009): a reader moving at beta through
   the sky's count sees a black body in every direction, T(theta) = T0/(gamma (1 - beta cos theta)), with the
   package's own Doppler (the lens, observer.screen_boost) and the count per mode left as it is; the dipole
   A = T0 beta; the quadrupole; the aberration velocity (Planck 2013 XXVII) as the one independent measure of beta.
2. The question: which of Planck-Einstein T/gamma, Ott gamma T, Landsberg T the package's temperature gives.
3. Consistency: the monopole the moving reader sees against FIRAS's T0.
4. Unruh: uniform motion only transforms the count; acceleration makes a temperature, T = g/TURN.

## Predictions (BEFORE computing)
1. The lens is a Lorentz boost on the screen: E'/E = 1/(gamma (1 - beta cos theta')) to 1e-12 for every arrival
   direction theta' in the reader's frame; the count per mode n = 1/(e^{E/T0} - 1) is a count, the reader's count in
   the same mode is the same number, so ln(1 + 1/n) is linear in E' with zero intercept in each direction: a black
   body, T(theta') = T0 D(theta'). The phase-space cell d^3p/E is kept by the lens (Jacobian, to 1e-6).
2. Dipole (Legendre l = 1 coefficient of T(theta)): T0 beta (1 + O(beta^2)); with T0 = 2.72548 K and Planck's
   beta = 1.23357e-3: 3362.1 uK against 3362.08 +- 0.99 uK. NOT independent: Planck derived beta from A and T0 by
   this very relation; the match checks the package's Doppler against the published conversion. Independent: the
   aberration of the lens, Planck 2013 XXVII 384 +- 78 (stat) +- 115 (syst) km/s against 369.82: within 0.1 sigma.
3. Quadrupole: P_2 coefficient (2/3) T0 beta^2 = 2.77 uK (cos 2theta coefficient T0 beta^2/2 = 2.07 uK). Not measured:
   Planck 2018 I, Sect. 5.1: "no estimate has been made of the amplitude ... just a check that it is broadly
   consistent with expectation"; the induced quadrupole is subtracted from the maps.
4. Monopole: the sky average of T(theta') is T0 artanh(beta)/(gamma beta) = T0 (1 - beta^2/6 + ...), a shift of
   -0.69 uK; the brief's guess (1 + beta^2/6) is the temperature of the photon NUMBER (n' = gamma n, T_n = gamma^{1/3}
   T0), and the energy density gives (1 + beta^2/3). All three are below FIRAS's 570 uK by three orders: consistent,
   unobservable (Planck 2018 I calls the monopole shift unobservable). The rest T0 comes back exactly from the moving
   reader's counts: 1/T(n) = a - b.n is linear in n, and sqrt(a^2 - b^2) = 1/T0; also sqrt(T_max T_min) = T0 and the
   sky's root-mean-square temperature is T0 (<D^2> = 1 exactly).
5. The question: the package's temperature is a log of a ratio of two counts, 1/T = ln(alpha/omega) = dH/d omega,
   per unit of energy. Counts are the reader's grid's and do not depend on the reader; only the energy the count is
   read against goes through the lens. So: the temperature (the rest one) is invariant, Landsberg passes; what a
   moving reader sees is direction-dependent T0 D(theta) (the fourth view, which is the CMB target). Planck-Einstein's
   T0/gamma is a reading: the time component of the inverse-temperature four-vector (a, b), = the sky's harmonic mean;
   Ott's gamma T0 is the time component of T0 U, the other four-vector. Exactly one, Landsberg, is the package's.
   Caveat predicted: the SIDES' ratio (seesaw, 1/T = ln(E_o/E_e)) is not a count but a pair of light-cone counts the
   lens stretches by e^{+-y}: under motion 1/T_sides shifts by -2y (it reads the motion, ln N = 2 ln D). That is the
   one place the package's word "temperature" moves with the reader.
6. Unruh: horizons.reader_weight's pitch e^{-g t} is the lens's backward Doppler e^{-y} at y = g t; constant
   rapidity (uniform motion) gives one pitch and no weight on the negative one (T = 0), acceleration g gives
   T = g/TURN (reader_temperature, already tested).

## Results (physics.thermo.moving; tests/thermo/test_moving.py: 10 ok, 0 expected failures; record CRY-NEW-505)
Every prediction held.
1. Lens Doppler D = 1/(gamma (1 - beta cos theta)) to 1e-12 at beta in {0, 1e-3, 0.1, 0.5, 0.9}; aberration
   (c + beta)/(1 + beta c) to 1e-12; cell Jacobian 1 to 1e-9 (beta 0.9); ln(1 + 1/n) = E'/(T0 D) to 1e-10: a black
   body at T0 D(theta) in every direction. TARGET reached.
2. Dipole a_1 = 3362.12 uK at v = 369.82 km/s (beta from CODATA's c) with FIRAS T0 = 2.72548 K, against
   3362.08 +- 0.99 uK (Planck 2018 I, Table 2). Not independent (A = beta T0 is how Planck got beta).
3. The beta the dipole needs: 369.816 km/s; the aberration-and-modulation measurement 384 +- 78 +- 115 km/s
   (Planck 2013 XXVII): 0.1 sigma. The independent check of one lens for both.
4. Quadrupole a_2 = 2.765 uK = (2/3) T0 beta^2 to 1e-5; monopole shift -0.691 uK = -T0 beta^2/6. No measurement of
   the quadrupole (Planck 2018 I, Sect. 5.1).
5. Monopole from the moving Earth: mean -0.691 uK, harmonic (T0/gamma) -2.07 uK, rms 0 (exactly T0), photon number
   +0.691 uK, energy +1.38 uK; all inside FIRAS's 570 uK. TARGET (consistency) reached.
6. 1/T(n) = a - b.n with residual 2e-15; (a, b) = (gamma, gamma beta)/T0; sqrt(a^2 - b^2) = 1/T0 to 1e-10 at all
   beta: Landsberg is the package's. 1/a = T0/gamma (Planck-Einstein), a/(a^2 - b^2) = gamma T0 (Ott), both readings
   (components). Heat on the sides: dE' = gamma (Ott's heat), dE' - beta dp' = 1/gamma (Planck-Einstein's).
7. Sides: ln(E_o'/E_e') = ln(E_o/E_e) - 2y to 1e-9 with observer.seen_four_momentum (the lens's sign: depth +y).
8. Unruh tie: pitch(g, t) = lens backward D at tanh(g t) = e^(-g t) to 1e-12; reader_temperature(g) = g/TURN to
   1e-6; an empty count stays empty under uniform motion.

## Slips
- The brief's guess "monopole T0 (1 + beta^2/6)" is the photon NUMBER's temperature; the mean temperature moves the
  other way, T0 (1 - beta^2/6). Both are in the test, with the energy's (1 + beta^2/3).
- Took CRY-NEW-504 first; the hydrogen agent had written CRY-NEW-504 a minute earlier (registry check caught the
  duplicate); renumbered to CRY-NEW-505.
- A first draft of sky_means wrote 1/3 and 1/4 as exponents (bare numbers, rule 10); replaced by cbrt and two square
  roots before the numbers test ran.

## Limits
- The decision rests on reading the package's temperature as a count ratio per unit of the reader's energy (the
  day's tick counts, a mode's count): counts no reader changes. The sides' ratio (seesaw) is the one place the word
  "temperature" moves with the reader (by -2y): it reads a root's motion.
- The package has no definition of heat for a moving body; the three textbook answers differ exactly by what heat is
  (dE', dE' - v dp', the rest energy), so they are carried as readings, not refuted.
- A thermometer at rest in a moving bath (no single equilibrium temperature; depends on its absorption) not computed.
- The dipole match is not independent of the Doppler law (Planck's conversion); the aberration speed is, but loose
  (+-140 km/s).
