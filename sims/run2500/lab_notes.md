# run 2500: the holons column for time, distance, temperature, entropy

Searched first: registry.py find (pair time clock; two holons distance; pair temperature; pair entropy ways) found
nothing on the new map; seen.py (joint pair temperature; recoil year return) found only older map text (CRY-858/870 the
crowd's temperature, CRY-066 Landauer). Read: modem/places.py, machine/reflect.py (sides), modem/durations.py,
thermo/temperature.py, thermo/entropy.py, tests/atoms/test_binding.py (read only).

## Predictions (written before any test ran)
- temperature: a pair's two sides are the sums of its sides, so 1/T_pair = ln((E_o^a+E_o^b)/(E_e^a+E_e^b)); the ratio is
  the mediant of the two ratios, so T_pair lies between the two; every recoil keeps both column sums, so it keeps T_pair.
  Equal ratios: the pair has the same ratio (equilibrium).
- entropy: the pair's seesaw entropy E h(E_e/E) (sides summed) is at least the sum of the two parts (concavity of h);
  the gain is 0 exactly when the two ratios are equal (the same temperature). The ways of two independent days multiply:
  ln W = ln W_a + ln W_b, W = C(30, Q).
- distance: a place moves by its root's bit, so the separation of two places drifts as the root a - b; after a year
  (120 ticks) it is (f_a - f_b)(1,1,1,1), f the day sum: along time only; it is zero exactly when f_a = f_b.
- time: the pair's shared clock returns after lcm of the two periods; a bonded pair (a + b a root) has a sum whose
  period divides that lcm.

## Results
All four predictions held on first run after the functions existed (the tests first failed on the missing functions).
- CRY-NEW-320 temperature (tests/thermo/test_temperature.py): pair ratio (E_o^a+E_o^b)/(E_e^a+E_e^b), mediant, equals
  both at equal ratio, kept by every recoil of ROOTS[::4]. Holds.
- CRY-NEW-321 entropy (tests/thermo/test_entropy.py): E h(E_e/E) >= parts, mixing gain 0 iff equal temperature, ways
  multiply. Holds.
- CRY-NEW-322 time (tests/modem/test_modem.py): both back iff k multiple of lcm of periods; bonded sum's period divides.
  Holds.
- CRY-NEW-323 distance (tests/modem/test_places.py): year drift (f_a - f_b)(1,1,1,1) by stepping two places. Holds.
## Slips
- First entropy test line was garbled (a stray *0 term); simplified. Sheet tool needs the venv python (scipy).
- The pair's ways product is the independent-days count: it says nothing yet about a bonded pair, whose day is the sum
  root's (left open, no record).
