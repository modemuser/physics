# Run 2595: horizons as published targets (the cube's corner hbar G k_B)

The owner, 15 Dec: "I love publish targets. Let's put them in code." No textbook law says why all horizons are
alike, so the tests are the textbook: `physics/tests/spacetime/test_horizons.py` (the chapter), module
`physics/spacetime/horizons.py`. "Horizon" is the standard word (a black hole's, an accelerated reader's, the
cosmological one); "the modem" is ours (E9). Whether a horizon IS a modem is what the tests decide.

## Searched first

- `registry.py find Hawking temperature`: STA-022 (old Lean: the clock stops at alpha = 0, R = 2M, kappa = 1/(4M),
  T = kappa/(2 pi); OPEN: T = kappa/(2 pi) taken from the textbook), CRY-082 (open: Rindler limit, Tolman-Unruh,
  KMS, evaporation), CRY-453 (parked), CRY-1445 (a comoving reader in the cold start does not read c/(2 pi)),
  CRY-858/CRY-864 (the crowd: 1/T = ln(alpha/omega)), CRY-1279 (a forming limit radiates only while the clock changes).
- `find Unruh`: WAL-041, WAL-042 (old Lean: weight exp(-2 pi w/g) for a reader gaining rapidity g a tick, via the
  damped power integral PRJ-013), WAL-043, WAL-049 (put-in: what a horizon shows is what a reader at it finds),
  WAL-115, BOT-243 (clock alpha/omega = e^(-2 phi) as a reader's pitch e^(-eta), eta = 2 phi), CRY-113 (open).
- `find Bekenstein`: WAL-198/199/200/205/206 (bound, second law, the bridge 8 pi M room per unit mass), CRY-114 (open:
  S = A/(4G) uniqueness from T_H and the first law), CRY-176 (evaporation), CRY-178, CRY-182.
- `find Page`: WAL-195 (open: does the heat carry out what fell in), CRY-179 (open: a Page curve on a fermion model).
- `find Jacobson`: nothing. `find de Sitter Gibbons`: CRY-132 (open), CRY-482, CRY-484 (parked).
- `seen.py Hawking Unruh horizon temperature` and `seen.py de Sitter cosmological horizon entropy`: the same records
  (MAP rows for STA-022, CRY-082, CRY-132, CRY-858), nothing in the package beyond them.
- Package: `modem.dictionary` (surface_gravity, temperature = kappa/2 as the coefficient of 1/pi, horizon_mode_share
  with a typed 2 pi, inverse_temperature), `spacetime.gravity` (clock, ruler, static_acceleration,
  horizon_entropy_over_pi defined by integrating dM = T_H dS), `cube.py`/`views_sheet.py` (the formulas as labels),
  `thermo/information.py` (eps_hawking), `spacetime.cosmos` + `modem.tick_laws.universe_count`. No Unruh, no
  Gibbons-Hawking, no Jacobson, no Page curve in the package.

## Predictions (written before computing)

1. Bekenstein-Hawking S = A/4. With A from the package's areal radius at the clock's stop (R = 2M) and T = kappa/TURN,
   the first law dM = T d(eta A) fixes eta = TURN/(8 pi) = 1/4. PASS. `gravity.horizon_entropy_over_pi` agrees, but it
   is defined from the same first law (circular on its own).
2. Hawking T_H = kappa/(2 pi).
   a. kappa: the package's clock and ruler give kappa = N'/psi^2 = 1/(4M) and outgoing light peels off the stop at the
      rate kappa (light_speed/(rho - M/2) -> kappa). PASS.
   b. KEY: the crowd's 1/T = ln(alpha/omega) at the clock's stop. Prediction: FAILS. The crowd's T depends on the shares
      alone (a pure number), T_H on the gradient of the clock (a scale 1/M); at the stop alpha = 0, 1/T -> -infinity,
      T -> 0 from below: the crowd's heat-death end, for every M. No function of N alone gives 1/(8 pi M).
   c. A reader whose pitch falls as e^(-g t) and reads (demodulates) a steady outside turn finds the weight
      |F(-W)|^2/|F(W)|^2 = exp(-2 pi W/g), computed from the damped power integral with the phase of i (old Lean
      WAL-042, PRJ-013). PASS to 1e-12. Then T = g/(2 pi) with the 2 pi from the phase of i, four quarter turns,
      not typed. With g = the peel rate kappa: T_H. So T_H is computed, given that the reader demodulates the turn
      continuously and that what the horizon shows is what a reader at it finds (WAL-049 stays a put-in).
3. Unruh T = a/(2 pi): from 2c with g = a. PASS. Tolman: N a_loc -> kappa at the stop (the package's clock and ruler). PASS.
4. Gibbons-Hawking: T = H/(2 pi), S = pi c^5/(hbar G H^2) from Planck's H0: about 2.6e122 nats, 3.8e122 bits.
   The package's universe count N = 1920/alpha_G^2 is about 5.5e79 proton masses. Prediction: S_dS is NOT the count:
   since cosmos.hubble makes the Hubble sphere a hole of N proton masses, S_dS = 4 pi N^2 alpha_G identically
   = 4 pi sqrt(1920) N^(3/2); with the machine's alpha_G = 2^-127: S = 4 pi 1920^2 2^381 nats, about 2^407 bits,
   against N about 2^265. That S_dS equals the hole entropy of the count is the cosmos's definition, not a lead.
5. Jacobson: dM = T dS with T from 2c and S = A/4: PASS. Einstein's equations everywhere: EXPECTED FAILURE, the package has no
   local horizon at every event, no focusing (Raychaudhuri) and no flux of energy across it.
6. Page: the modem's demodulation is lossless on the roots (the four carriers' pieces add back to the root, all 240):
   PASS. The projection (E, Q) -> u keeps the shares and loses B; with B (the tick count) it is invertible: PASS.
   The crowd's ways ln C(B, Q) rise and fall with the turn at half, but the curve is B H(Q/B), not Page's
   min(k, n-k) ln 2: EXPECTED FAILURE, the package holds no pure state split into hole and radiation.
7. The shared turn (owner, via the coordinator): every horizon temperature in horizons.py moves as 1/TURN under
   config.override(turn=...). Prediction: FAILS twice: config has no Setting "turn" yet (KeyError), and when the
   turn is patched, three laws keep a private 2 pi: dictionary.horizon_mode_share (typed 2 pi), dictionary.temperature
   (the coefficient of 1/pi), and the reader's weight of 2c (its 2 pi is four quarter turns of the phase of i).

## Results

`python -m physics.tests.spacetime.test_horizons`: 12 pass, 3 expected failures, 1 failure (the shared turn: config has
no Setting "turn" yet). Under 1 s.

1. S = A/4: PASS. eta = TURN/(8 pi) = 1/4 from dM = T d(eta A), A from the areal radius R = 2M at the stop.
2. kappa = N'/psi^2 = 1/(4M) at the stop: PASS. Peel rate (N/psi^2)/(rho - M/2) -> kappa, error falling linearly in
   eps: PASS. Reader's weight exp(-2 pi W/g) to 1e-12 for every W, the 2 pi from the phase of -i (arg = -pi/2, four
   quarter turns): PASS; its temperature at g = kappa equals kappa/TURN. Thermal share w/(1 + w) = fermi_share(W/T_H) =
   horizon_mode_share: PASS. The stop's shares are (0, 1), the crowd's heat-death end: PASS.
   KEY, as predicted, EXPECTED FAILURE: the crowd near the stop, M = 1: T = -0.217, -0.109, -0.072 at eps = 1e-2, 1e-4,
   1e-6 (T N = -2e-3, -1e-5, -7e-8) against T_H = 0.0398; M = 7: T = -0.153, -0.090, -0.063 against T_H = 0.0057.
   The crowd's T is negative, runs to 0 from below as 1/ln N, and does not know M.
3. Unruh: reader_temperature(a) = a/TURN: PASS. Tolman N a/TURN -> kappa/TURN at the stop (1e-6 at eps = 1e-7): PASS.
4. Gibbons-Hawking, Planck 2018 H0 = 2.193e-18 /s: T = H/TURN = 3.49e-19 /s; S = 2.248e122 nats = 3.243e122 bits.
   SLIP in the prediction: 2.6e122 is the figure for an older, lower H0; with Planck's 67.66 it is 2.25e122.
   Count N = 1920/alpha_G^2 = 5.504e79 (CODATA alpha_G). S/N = 4.08e42; ln S/ln N = 1.534. S_dS = 4 pi N^2 alpha_G =
   4 pi sqrt(1920) N^(3/2) holds identically (cosmos.hubble puts the Hubble sphere at the hole's radius); S(Planck H0)/
   S(count) = 0.99979 (the 1920 fit, circular). Machine alpha_G = 2^-127: S = 4 pi 1920^2 2^381 nats = 3.292e122 bits =
   2^406.994, N = 2^264.907; S(Planck)/S(machine) = 0.985 (the 1.6 sigma of H0 seen in test_cosmos). The de Sitter
   entropy is not the universe's count: it is the count's hole entropy, N^(3/2) times 4 pi sqrt(1920).
5. dM = T dS with T from the reader at the peel rate and S = A/4: PASS (1e-6, central difference). Einstein's
   equations everywhere: EXPECTED FAILURE (no local horizon, focusing or flux in the package).
6. Demodulation adds the four carriers' pieces back to all 240 roots exactly: PASS. Projection forgets B ((1,3) and
   (2,6) read the same u, N, phi), and with B it is one-to-one: PASS. Page curve: EXPECTED FAILURE. n = 10:
   ln C(10, k) = 0, 2.30, 3.81, 4.79, 5.35, 5.53 against Page's 0, 0.69, 1.38, 2.05, 2.65, 2.97 (k = 0..5); both turn
   at half, the crowd's is 1.86 times Page's there.
7. Shared turn: FAILS on KeyError "Unknown setting: 'turn'" (config.override rejects the name). Simulated in a
   scratch harness (config.get patched for "turn" only): hawking, unruh, gibbons_hawking and thermal_share move as
   1/TURN; three keep a private 2 pi: horizons.reader_temperature (computed: the phase of i, so the given TURN must
   equal four quarter turns of the phase of i, which is what the reader test checks), dictionary.horizon_mode_share
   (typed 2 pi) and dictionary.temperature (the coefficient of 1/pi).

What is new relative to the records: STA-022 (old Lean) and CRY-739/CRY-791 have kappa = 1/(4M); here the same kappa
also comes out as the peel rate of the package's light. WAL-042 (old Lean) had the reader's weight; it is now in the
package, and with the peel rate gives T_H. CRY-858/CRY-870 (the crowd): new, the crowd's temperature does not give
T_H, and the clock's stop is the crowd's heat-death end. CRY-132: new, S_dS against the count, an identity of the
cosmos's definition. WAL-195/CRY-179: new, the package draws no Page curve; the crowd's ways are not it.

## Limits and slips

- The reader's weight uses a continuous demodulation of the outside turn (a Fourier reading); WAL-049 (what a horizon
  shows is what a reader at it finds) stays a put-in of the chain to T_H.
- The 2 pi of run 2592 (the modem's read-out over a tick, 30/(2 pi)) and the 2 pi of the reader's weight (the phase
  of i) are not tied by any test here; that they are one turn is the owner's shared TURN, open.
- S = A/4's coefficient is fixed by the first law with T = kappa/TURN, so it rests on the same TURN.
- Prediction slip: S_dS about 2.6e122 should have been 2.25e122 (Planck's H0).
