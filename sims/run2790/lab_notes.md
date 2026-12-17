# Run 2790: bodies by chance, multiplicity the dial

The owner, 17 Dec: "To create a body, you need 4 lights, 4 chronons meeting. And in our relatively empty ... now,
it's just exceedingly unlikely to make 4 chronons meet. You need the conditions of the early universe where there's
not much space yet, so the chronons fill it, thereby creating space in the process. ... So it's not the closeness of
chronons per se between 2 chronons, but it's a chance thing."

This replaces run 2789's closeness as the dial with multiplicity by chance.

Package: `physics.modem.coincidence` (new; imports `modem.interaction` and `modem.stack.e12_tick`, edits neither
`interaction.py` nor `body.py`); test `tests/modem/test_coincidence.py` (registered in run_all and in test_paper's
"Meetings" group). Config: `law_poisson_coincidence` (borrowed), `meeting_adds_place` (ansatz), `first_creation_reading`
(ansatz, added after the owner's correction mid-run).

## Searched first (twice, different words)

- `registry.py find coincidence Poisson` (80 loose hits), `find coincide chance chronons` (14), `find space created
  meetings` (49), `find chronon density early` (24), `find baryon photon ratio` (78), `find four chronons meet body`,
  `find thirds fixed order hand CP`, `find CP exact reflections eta`; `seen.py coincidence chance chronons`,
  `seen.py space grows meetings density`. Nothing on chance coincidences of k chronons or on space made by meetings.
  Relevant: CRY-NEW-573 (run 2789, closeness), CRY-1619 (Gram 3I - J), CRY-NEW-570 (the body of four), CRY-NEW-535 and
  CRY-NEW-529 (meetings in a gas of walkers / chronons, two at a place), CRY-1579 (events cause events, a doubling
  tree: an exploration, not space), CRY-357 (eta open), CRY-NEW-513 (CP exact for E8's reflections), BOT-339 and
  QUA-127 on the old map (the thirds in a fixed order and the hand).
- In the package: no density of chronons per place, no age in ticks, no map from a density to a temperature;
  observer.cosmos counts the universe's mass in proton masses (ansatz universe_combinations), not chronons.

## Tested

The ladder of multiplicity on the 960 placed chronons (all-meeting sets counted exactly by clique search); charge,
baryon and lepton number per coincidence; the two regimes (first creation, today); Sakharov's three conditions; the
universe's neutrality; Poisson rates with one place per two-fold meeting; the window, the relic, eta; the low-density
limit against run 2789.

## Predictions (written before computing)

P1  The ladder (all-meeting k, Gram 3I - J): E12 norm of the placed sum k(3 - k) = 2, 0, -4, -10, -18 for k = 2..6.
    k = 2 and 3 exist in E8; k = 4 first at E10 (run 2789); k = 5 needs two chronons in one frame at E12 (four
    links): guess it exists (the form is Lorentzian, the Gram 3I - J has one negative eigenvalue for every k >= 4).
    On the observer's links the reading differs: m^2 = -Q(d) = |s|^2 - k(3 - k), so two chronons in two frames with
    day sums of one sign already read time-like (m^2 = 2 f f'): the norm's ladder and the observer's ladder are NOT
    the same; I expect the coordinator's reading (k = 2 exchange, 3 light, 4 body) to hold for the E12 norm only.
P2  A soup of chronons uniform over the 240 roots and the four frames is C-symmetric: a -> -a on every chronon is a
    bijection of coincidences that takes every body (T > 0) to an antibody (T < 0). Bodies and antibodies come out in
    equal numbers in expectation, exactly; per coincidence the E12 sum is kept, so the E8 sum (every charge) of the
    inputs is the outcome's. A neutral coincidence (E8 sum 0) has T = f(0) = 0 and Q(d) = |d|^2 >= 0: never a body.
    So run 2789's obstacle dissolves for soup chronons (they carry E8 parts: a lone body is made with the strict sum)
    and stays for neutral inputs (lights with E8 part nought, or any set with E8 sum nought).
P3  The package has no density of chronons per place today: target 3 an expected failure stating Schwinger's
    threshold and the vacuum's stability.
P4  Poisson (borrowed): a k-fold coincidence per place per tick lambda^k e^-lambda / k!, all-meeting with chance p_k
    (counted on the 960 (root, frame) chronons). Bodies per chronon per tick go as lambda^3 e^-lambda: the window
    peaks at lambda = 3 and dies as lambda^3 below. No map from lambda to temperature in the package: the epoch
    comparison an expected failure.
P5  A meeting adds a place (ansatz): P' = P p_2 lambda^2 e^-lambda / 2, so with N fixed lambda' = -(p_2/2) lambda^3
    e^-lambda (-c lambda^3 at small lambda, c = p_2/2: the coordinator's by-hand form holds there). The fraction of
    chronons bound in bodies then is F = p_4 (lambda_0 - lambda_end) / (3 p_2) at small lambda: set by lambda_0,
    which the package does not fix. eta misses (or is reached only by choosing lambda_0); the net excess is nought by
    C symmetry: both expected failures.
P6  As lambda -> 0 the two-fold meetings dominate (r_3 / r_2, r_4 / r_2 -> 0) and a two-fold meeting is run 2789's
    exchange: the guard holds.

Added after the owner's correction (17 Dec, mid-run, before computing these): P7 the first creation's lone body keeps
E12's sum (no break needed); P8 baryon number is not linear in the roots, so B is violated by fusions; P9 C and CP are
exact in the census, so bodies alone need a reading that selects the forward sets; P10 those bodies are not neutral.

## Red, then green

Red first (no module): 14 FAIL, 1 xfail. After the correction the target set was rewritten (equal numbers became a
stated fact; seven targets added); green: 16 ok, 7 expected failures (26 s).

## Results (record CRY-NEW-574)

- C1 the ladder (exact counts): all-meeting k-sets of the soup 56064, 229136, 221760, 34560, 5760 for k = 2..6, none
  for k = 7. The E12 norm of every sum is k(3 - k) = 2, 0, -4, -10, -18: the coordinator's ladder holds for the norm,
  for every set (P1 held). k = 5, 6: heavier time-like sums, all in exactly three frames; k >= 7: nothing as a whole.
  On the links (the observer): m^2 = |s|^2 - k(3 - k). k = 2: 44904 null (a chronon again), 10800 time-like
  (m^2 = 2 f f' in {2, 4}), 360 space-like; k = 3: 210240 time-like (m^2 = |s|^2 in {2..10}), 18896 the zero vector.
  So the observer's ladder is NOT set by k alone (expected failure; P1's second half held).
- C2 charge (exact): Q = q . a, q = (1/3, 1, 1/3, -1, -1/3, 2/3, -1/3, 2/3) in root coordinates, exact on the 240;
  kept in every all-meeting set, k = 2..6. B is not linear: 2160 of 6720 E8 fusions a + b = c change it; 2880 of
  14920 four-fold outcomes are reached from inputs of different B (Sakharov 1 met by the structure; P8 held).
  KEY QUESTION: run 2789's obstacle dissolves for soup chronons: four that all meet make one body with E12's sum kept,
  T = f(s) != 0, its charges the inputs'. It stays for neutral inputs: no neutral set of any k reads time-like
  (T = f(0) = 0, Q(d) = |d|^2 >= 0), and today's lights (E8 part nought) need the antibody (guard: strict census 0
  pairs; forward reading Breit-Wheeler unchanged). The coordinator's lead (a space-making meeting may break the sum)
  is not needed and not offered by the package: the sum is kept in (a), and a place is no vector of E12. What
  separates the regimes is the inputs' E8 part (P7 held).
  C and CP: the census is C-symmetric, 110880 sets forward in T and 110880 back, frames alike; no order of the thirds
  enters a product, so the hand does not act in a coincidence: expected failure (P9 held). With the ansatz
  first_creation_reading ('forward only'): no antibodies (Cohen, De Rujula, Glashow reached by the ansatz, not by the
  structure); the bodies carry net Q -74400, B -88320, L -28800 over 110880 (means -155/231, -184/231, -20/77). The
  leftover chronons carry the opposite charge: the universe is neutral exactly, its bodies are not (P10 held).
- C3 vacuum today: expected failure; no density today in the package (P3 held). Rate per chronon (p_4/24) lambda^3
  with lambda^-2 = lambda_0^-2 + p_2 t.
- C4 window (digits): body rate per chronon peaks at lambda = 3.0005, half-max 1.394 to 5.526, crossed in 65.3 ticks;
  it vanishes on both sides (as lambda^3 below, as e^-lambda lambda^5 above with nothing at k >= 7). Against the
  epochs: expected failure, no lambda-to-temperature map (P4 held).
- C5 (digits): p_k = 0.12167, 1.5539e-3, 6.2663e-6, 5.086e-9, 5.30e-12. lambda' = -(p_2/2) lambda^3 e^-lambda: the
  by-hand -c lambda^3 holds at small lambda with c = p_2/2 = 0.0608, checked. e^-lambda cancels between the rates:
  sets per chronon = sum_(k>=4) 2 p_k lambda_0^(k-3) / (p_2 k! (k - 3)) (closed form = integration to 1e-6); made bodies
  (forward only) 2.146e-6 a light at lambda_0 = 1 against eta = 6.104e-10 (Fields et al. 2020, Table IV, CMB alone):
  3500 times too many; eta only by choosing lambda_0 = 2.84e-4. Net baryon number -1.71e-6 a light at lambda_0 = 1.
  Creation freezes out (Gamma/H = p_4 lambda/(12 p_2) -> 0), reached by the ansatz meeting_adds_place.
- C6 guard: r_3/r_2 < lambda, r_4/r_2 < lambda^2 at small lambda; every two-fold sum is a root; run 2789's Compton
  identity unchanged.

Proven: nothing in Lean. Computed exactly: the census, the charges, the Sakharov counts. Computed in digits: rates,
window, relic, eta. By hand: the cancellation of e^-lambda and the closed form (checked against the integration).

## Slips

- First run of the regime functions took 76 s (Fractions summed in Python loops, recomputed in every reason string);
  cached and vectorised, 26 s.
- A docstring said "below every measured bound": test_targets read it as a miss written as a pass; reworded.
- Writing appendix B through a Python string turned \t and \b of \times and \bar into a tab and a backspace; fixed.
- After the correction, relic() first reported made bodies against the closed form for all sets (factor 2); the
  closed form now compares with "sets per chronon".
- universe_charge first written as a tautology (soup - x + x); rewritten so the bodies' charge is read from their sums.

## Limits

- Poisson is borrowed (independent placement); the meeting-makes-a-place rule and the forward-only first creation are
  ansätze; the starting density lambda_0 is free and sets eta linearly.
- Two-fold meetings are counted as exchanges that keep both chronons; read as fusions (the sum is one root), N would
  fall by one a meeting and lambda' ~ -lambda^2 at small lambda: not built.
- Depletion counts every all-meeting set, also the ones the forward reading lets pass (a 1e-5 effect at lambda_0 = 1).
- No annihilation of bodies with antibodies, no break-up of bodies (out of equilibrium by construction).
- "Bodies" are all-meeting sets of four to six chronons, not named baryons; B per body is the dictionary's, its sign
  the dictionary's convention.
