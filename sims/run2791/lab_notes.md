# Run 2791: the cold start as a temperature

The owner, 17 Dec: "When creation happened in temperature terms, we kind of know. It was at 0 degrees. We have a cold
start. If you have nothing, you can't have temperature. And we can calculate temperature."

One bounded cosmology run (then cosmology is parked): read run 2790's density lambda (chronons per place per tick) as
the package's temperature, test the cold start, and set the creation window against the measured epochs.

## Searched first (twice, different words)

- `registry.py find cold start temperature` (0 records holding half), `find reheating` (3: CRY-NEW-550, the reheating
  temperature listed as not yet a test; CRY-509 and CRY-491, parked top-down archives with reheating open),
  `find omega alpha temperature` (0), `find temperature ticks empty` (0), `find temperature` (176), `find cold` (37);
  `seen.py cold start temperature` (127 lines), `seen.py reheating omega alpha`.
- What stands: the package defines the temperature ONCE, `modem.translation.inverse_temperature`:
  1/T = ln(alpha/omega) [L CRY-870, CRY-1382; C CRY-1396], with `fermi_share` omega = 1/(e^(1/T) + 1); the observer's
  copy `observer.matter.thermo.information.stream_inv_temperature` (config `stream_temperature_side`) is the same
  formula. So the brief's "T = omega/alpha" is not the package's temperature: omega/alpha is the ratio of ways per tick
  (Tolman's T x clock = 1, the old map's first weight, decided 20 Nov for the ratio of ways); the package's crowd
  temperature is T = 1/ln(alpha/omega) = 1/ln N. This run uses the package's.
- CRY-1396 (by hand and computed, batch 22): the crowd temperature runs from +0 at the empty start (alpha = 1) through
  infinity at alpha = omega to -0 at alpha = 0; the empty start's T = +0 is already there, on the shares, with no density.
- CRY-1397 (by hand): the crowd temperature of ticks is a different object from the temperature an observer reads off
  a field; no identity between them.
- CRY-1570 (run 1944): the start is hot for an observer through the ruler, T_rad = T_0 (1 + z) automatic; the proposal
  of two temperatures joined through E = mN failed as stated; no reading of time and length gave the measured history.
- CRY-1572 (run 1946): with all 240 present the shares are 21/40 and 19/40 from the first tick, no history.
- CRY-2047 (run 2227): all 240 chronons hold one place at tick 0; every two last met at the start.
- CRY-NEW-574 (run 2790): lambda falls as lambda' = -(p_2/2) lambda^3 e^-lambda (ansatz meeting_adds_place); the
  window 1.394 < lambda < 5.526, peak 3.0; eta reached only at a chosen lambda_0 = 2.84e-4; no map from lambda to a
  temperature.
- In the package: `observer.si.tick_seconds` (the tick is the Planck time, not a Setting; every axis one), the data
  rows `desalas_t_rh_bbn` (T_RH > 4.1 MeV, 95 per cent), Planck's T0 and age, `observer.spacetime.pair_freeze_out`
  (run 2789: x_f = 37.86, T_f = 13.5 keV). An older target `spacetime.test_first_cascade.test_reheating_is_above_nucleosynthesis`
  (no reheating in the package) is left as it is.

## Tested

The cold start and the map from density to the tick's shares; the temperature's rise; the creation window read as a
temperature against the BBN floor and the pairs' freeze-out; eta from the cold start; the vacuum today; the two routes
to temperature (the crowd's shares and the ruler's T_0 (1 + z)).

## Predictions (written before the tests were run; the soup's bit share 19/40 and the crowd temperatures at the window's
edges were looked at once in the exploration, before this list)

P1  Cold start: at lambda = 0 the shares are (1, 0) exactly and the package's 1/T = ln(alpha/omega) is +infinity:
    T = +0. Structural, true for any map with omega(0) = 0.
P2  The package does not force a map from lambda to the shares: no function of the package gives a place's shares
    from its chronon count. Two candidates, both ansatz: (a) "a bit at a place": a place's tick carries a bit when a
    chronon there carries one; with Poisson's placement (already borrowed) and the soup's bit share w = 19/40 (exact,
    the mean of Q/30 over the 240 roots, any frame), alpha = e^(-w lambda), so alpha/omega = 1/(e^(w lambda) - 1) and
    1/T = -ln(e^(w lambda) - 1); (b) the brief's "ratio": omega/alpha = lambda, 1/T = -ln lambda. In both the hotness
    -1/T rises monotonically from -infinity; T is positive and rising up to the equator lambda* (40 ln 2/19 = 1.459
    for (a), 1 for (b)), infinite there, negative (an inverted population, hotter than any positive T) beyond.
P3  The window: for (a) the window's late edge 1.394 sits just below the equator (T = +16 in the unit), the peak and
    the early edge beyond it (T = -0.87, -0.39). In the package's own unit (energy one per nat, every axis one: the
    Planck temperature) the end of creation is at ~16 T_P, far above de Salas's 4.1 MeV and the pairs' 13.5 keV:
    green, but Planckian, not an epoch of nucleosynthesis. Read instead through the ruler (T proportional to the
    cube root of the lights' density, CRY-1570's T_0 (1 + z)) with today's density from the meetings' own law after
    the measured age, lambda_today = (p_2 t_0)^(-1/2) ~ 1e-30, the window's end comes near 2.6 MeV (by hand): below
    4.1 MeV, an expected failure, but at the MeV scale.
P4  eta: the cold start lambda = 0 is a fixed point of run 2790's law (lambda' = O(lambda^3)): nothing is made, eta = 0;
    a filling (lambda rising from 0) is not in the package, so lambda_0 stays free. Expected failure.
P5  The vacuum via the map: today's T_0 = 2.7255 K in the Planck unit is 1.9e-32, so lambda_today = e^(-5e31): no
    bodies, green with a log10 of about -1e32. Via the meetings' own law after the measured age (lambda ~ 1e-30): about
    1e117 bodies per Hubble volume per Hubble time: expected failure.
P6  The crowd's temperature is logarithmic in the density, the ruler's a cube root: as the density rises by (1 + z)^3
    the crowd's T rises by 1/(1 - 3 ln(1 + z)/L), L = 1/T_today ~ 5e31: at z = 1089 by 1 + 4e-31, not 1090. The two
    routes disagree: an expected failure, and the three routes to today's density (the map from T_0, the meetings'
    law after the age, the measured light count per place) disagree by tens of orders of magnitude.

## Red, then green

Red first (no modules): 15 FAIL (7 in tests/modem/test_cold_start.py, 8 in tests/observer/spacetime/test_reheating.py).
Green: test_cold_start 6 ok, 1 expected failure; test_reheating 4 ok, 4 expected failures.

## Results (record CRY-NEW-575)

- The package's temperature is 1/T = ln(alpha/omega) (modem.translation.inverse_temperature), not omega/alpha (the ratio
  of ways, the clock's inverse). Used unchanged; no second definition (a test checks the identity).
- S1 green (exact): lambda = 0 gives (alpha, omega) = (1, 0), 1/T = +infinity, T = 0. Already true on the shares by
  hand (CRY-1396); new is that it is the density's nought.
- S2 green (digits): with 'a bit at a place' (alpha = e^(-w lambda), w = 19/40 exact) the hotness -1/T = ln(e^(w lambda)
  - 1) rises strictly; T > 0 below lambda* = 40 ln 2/19 = 1.4593, T = infinity there, T < 0 beyond. The 'ratio' map
  (omega/alpha = lambda) gives the same shape with lambda* = 1. The map is an ansatz (config density_to_shares): the
  package has no function giving a place's shares from its chronon count (P2 held).
- R1, R2 green (digits): 1/T at the window = -0.392 (start, lambda 5.526), -0.869 (peak, 3.000), +0.0626 (end, 1.394).
  The window straddles the equator: creation happens in an inverted population and ends just below alpha = omega.
  End in the package's unit: 15.97 T_P = 2.26e33 K = 1.95e23 MeV, above de Salas's 4.1 MeV and the pairs' 13.5 keV
  (P3's first half held; the pass is Planckian, not an epoch of nucleosynthesis). With the 'ratio' map the end is at
  1/T = -3.008 (negative T), hotter still.
- S3 expected failure: the cold start is a fixed point (lambda' ~ lambda^3, order 3 read off the rate): eta = 0 from
  the cold start; lambda_0 still free (6.104e-10 needs lambda_0 = 2.84e-4, as run 2790). Through the shares run
  2790's history is a cooling, hot to T -> +0 (P4 held).
- R4 green, trivially: T_0 = 2.7255 K is 1/T = 5.20e31 in the unit; ln lambda_today = -5.2e31; no bodies.
- R5 expected failure: the meetings' own law after the measured age (13.787 Gyr = 8.07e60 Planck ticks) leaves
  lambda = (p_2 t_0)^(-1/2) = 1.01e-30, and at that density the vacuum makes 10^117.1 bodies per Hubble volume per
  Hubble time (P5 held: predicted ~1e117).
- R6 expected failure: the crowd's T rises by 1 + 4.04e-31 when the density rises 1090^3 times, not by 1090: log
  against cube root (P6 held).
- R7 expected failure: today's density ln lambda = -5.2e31 (shares from T_0), 1.01e-30 (meetings after the age),
  1.73e-96 (black body at T_0 per place of one link cubed). The meetings leave 6e65 times the measured light count.
- R3 expected failure: by the ruler with the meetings' density today the window runs 4.14 (start), 3.38 (peak), 2.62
  MeV (end): the MeV scale of nucleosynthesis, the end below 4.1 MeV by a factor 1.6 (P3's second half held: 2.6 MeV
  predicted by hand).
- Run 2790's test_target_the_creation_window_is_at_the_measured_epochs keeps its mark; its reason, which said the
  package had no map, now gives the two readings (16 T_P through the shares, 2.6 MeV through the ruler) and its row in
  appendix B too.

Computed exactly: the soup's bit share 19/40, the shares at nought. In digits: everything else. By hand: the small-x
expansions (ln ln(1 + y) = ln y - y/2; ln(expm1(x)/x) = x/2) used to keep 1/T = 5e31 free of cancellation. Nothing in
Lean.

## Slips

- The inverse map ln ln(1 + e^(-1/T)) underflowed at 1/T = 5e31; replaced by its expansion below a tolerance.
- The crowd's rise at z = 1089 printed "1 + 0" (a difference of 5e31-sized numbers); a cancellation-free drop
  (inverse_temperature_drop) gives 4.04e-31.
- The first R1, R2 compared T > floor; with the 'ratio' map the end is at negative T and would have read as colder.
  Now compared in hotness -1/T.
- R4 first asserted log10 N < -3; test_targets read the negative bound as a count of sigmas (a miss written as a
  pass). Now asserts the count itself below a thousandth.
- The ansatz docstring marks (test_ansatze) and the switch price of density_to_shares were missing at first.
- The brief named "T = omega/alpha"; the package's temperature is 1/ln(alpha/omega); the brief's candidate map
  lambda = omega/alpha is kept as the second value of the ansatz.

## Limits

- The map from density to shares is an ansatz; Poisson's placement is borrowed (run 2790); the ruler's T^3 count of
  lights is borrowed (law_light_count_cubed).
- The unit: energy one per nat (the crowd's 1/T is a slope of entropy in nats), so T_P = E_P/k_B; per bit it would be
  T_P/ln 2. The place is one link cubed and the tick the Planck time (observer.si), the package's own units; an O(1)
  factor in either changes no verdict here (the margins are 1e33, 1e66, 1e117), except R3's factor 1.6.
- The meetings' late law lambda^-2 = lambda_0^-2 + p_2 t gives a ~ t^(1/6), not the measured expansion; reading the
  measured age into it (R3, R5, R7) uses a measured number in a law that misses the history (CRY-1570).
- R1 and R2 compare the crowd's temperature with bounds on a bath's temperature; R6 shows the two are different
  objects off today. Which one the BBN floor bounds is open.
- One bounded run: no filling law, no new mechanism; cosmology is parked after it.
