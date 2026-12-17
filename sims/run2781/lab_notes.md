# Run 2781: the meeting rule is demodulation, and demodulation rewrites the machine

The owner, 17 Dec: "meetings have a rule, but the rule is just demodulation, and thus a rewriting of the machine."

## Searched first

- `registry.py find`: "meeting demodulation" (0), "demodulate meeting rewrite" (0), "positronium" (CRY-NEW-108, the
  reduced mass only), "annihilation two photons" (0), "C parity photons" (0), "two lights back to back" (CRY-NEW-527,
  523, 248, 246, 245), "pair annihilate light" (0), "readout injective lattice" (0), "bits linear root" (0).
- `seen.py meeting demodulation`: CRY-NEW-546 (the four-way split) and run 2751's notes (root_reading moved into
  modem/demodulation). Nothing has read a meeting as demodulation, nor tested positronium's C selection or the
  lifetime ratio.
- Built on: CRY-NEW-548 (the machine only ticks), 527 (the found meeting, switch meeting_rules), 523 (the lights +-u2,
  C-odd, the forced Killing energy <v, v>), 535 (the bracket's scatter), 556 (the bit along the reader).
- New relative to them: no meeting table at all; the outcome set is read off the joined day; the count of roots out
  is fixed by the forced energy; the C selection of positronium; the old rules as selections of demodulated outcomes.

## Tested, and why

The rule: G = g(v1) + g(v2) = g(v1 + v2); D(G) = sets of roots whose days add to G; the rewrite sets the machine's
state to D(G) (all of them, weighted by their ordered assignments to the two chronons). Targets in
`src/python/physics/tests/modem/demodulation/test_meeting.py` (T1 to T6 of the brief), written before the module.

## Seen before writing predictions (a probe, so these are not predictions)

- The readout g is a 30 x 8 matrix of rank 8 (all 256 orders) with an 8 x 8 minor of determinant 1: injective on the
  lattice, whole preimages. So sum r_i = v1 + v2 is forced.
- E8's inner products: a root has 126 orthogonal, 56 at +-1. Hence two-root sets with sum a + b: 120 (a = -b),
  28 (<a,b> = -1), 7 (<a,b> = 0, from 2160 norm-4 vectors), 1 otherwise (worked by hand from c.s = (|s|^2)/2).
- The only null movers are +-u2 (photon.null_movers), at every start mod 4; electron sides (3,3), u2 sides (15,15):
  energy in the sides form is NOT kept by e- e+ -> u2, -u2 (12 to 60); the forced Killing form <v,v> = 2 is.

## Predictions (written before the module and the tests ran)

1. T1: every outcome keeps lattice sum, Q, T3, Y, colour (the labels are linear). HOLD.
2. T2: two lights among e- e+'s outcomes at every phase; never one light (size 1 empty by injectivity); 511 keV and
   back to back as in CRY-NEW-523. HOLD. The two-photon branching (count weights) is 1/120: target RED.
3. T3: para (C-even order sum) to two lights; ortho (C-odd) cancels on EVERY outcome (one joined day for both
   orders): no even lights (green) but no three lights either (red). Three lights impossible anyway: an odd number of
   +-u2 never sums to nought. Lifetime ratio red (ortho's rate nought).
4. T4: every found-rule outcome is a demodulated outcome (sizes 1, 2). Reflect and recoil hand-overs too (a hand-over
   keeps the sum). With the forced energy kept (k = 2), the found rule's fusion and 'annihilate' are NOT demodulated
   outcomes. Reversal: many to one, red.
5. T5: CHSH unchanged (the singlet reads no meeting): 2 sqrt2 both ways. HOLD (trivially).
6. T6: conservation and Bell need no rewrite; the two lights and positronium's selection need it.

## Results (computed, exact; tests/modem/demodulation/test_meeting_by_demodulation.py: 18 ok, 6 expected failures)

- Readout: g = R v, R 30 x 8 whole, rank 8 for all 256 orders, a minor of det 1: injective on the lattice. Conservation
  of sum r_i = v1 + v2 is forced by demodulation.
- T1: every two-root and one-root outcome of all 28 920 unordered meetings keeps the lattice sum; Q, T3, Y and the two
  colour charges (T3_c, Y_c) checked on a sample of a (every 17th) against all b. HELD.
- T2: e- e+ (every electron root, every 5th phase): the two-light set {u2, -u2} among the outcomes; no one-root outcome
  of the zero day; each light m_e c^2 in the forced energy, moving opposite and null. HELD. Two-photon branching with
  count weights 1/120: target RED (expected failure), as predicted.
- T3: para (C-even order sum) two-light amplitude 2; ortho amplitude 1 - 1 = 0 on EVERY outcome. Para to even: HELD;
  ortho never to even: HELD; ortho to three lights: RED (no odd set of +-u2 sums to nought; ortho cancels anyway);
  tau_o/tau_p = 7990.9/7.0404 = 1135.0 (published.csv rows added, Al-Ramadhan and Gidley 1994; Vallery, Zitzewitz and
  Gidley 2003): RED, ortho's rate nought. The brief's 0.1244 ns for tau_p differs from the measured 125.14 ps.
- T4: 57 600 of 57 600 found-rule outcomes demodulated (sizes 1, 2); it picks one of 120 / 29 / 7 / 1 outcomes; the
  found fusion (13 440 ordered meetings) and 'annihilate' break the forced energy; reflect and recoil hand-overs are
  demodulated outcomes (sample). Run back: many to one (120 pairs from two lights): RED, as predicted. Breit-Wheeler
  (the pair among the lights' outcomes): HELD.
- T5: CHSH = 2 sqrt2 under off, energy kept, any count: the singlet reads no meeting. HELD (trivially).
- T6: closed vs rewritten: conservation and Bell hold both ways; the two lights and para's two-light decay are RED
  closed and green rewritten: the rewrite is what reaches them ("it happens").

## Slips

- The first test draft asserted the raw SU(5) colour slots are conserved: they carry an overall shift and are not
  charges; the charges T3_c, Y_c are (the dictionary's). Fixed in the test.
- The first draft asserted lights in an outcome of the zero day come in +-u2 pairs: a three-root outcome may hold one
  light beside two other roots (allowed in physics too). The target is "no outcome is one light alone". Fixed.
- The test module was first named test_meeting.py, clashing with tests/modem/screen/test_meeting.py in the papers'
  module counts: renamed test_meeting_by_demodulation.py.

## Limits

- The rewrite is a function of the modem (rewrite(state, i, j)), not wired into the chronons engine.
- Outcomes are roots only: Cartan (weight-nought) states, CRY-NEW-548's light H_a, are invisible to the day and would
  make the demodulation of any day unbounded.
- The number of roots out is not in the day: 'energy kept' takes it from the forced energy, a law used as a rule
  (Setting meeting_by_demodulation, put in). Count weights are the obvious-or-all choice, not derived.
- Para/ortho are read as the C-even/C-odd order sums of the pair (no spin in the machine): a reading taken from the
  textbook's C = (-1)^(L+S).
