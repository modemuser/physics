# Run 2298: the lens as the combiner: three waves on three sub-screens, added as amplitudes for one observer
The picture (12 Dec): the screen is inside the modem. It takes in bits, creates 3 waves. The waves are each projected by
Mercator, but these are still 3 waves landing on the 3-piece screen. And then only the lens puts it together from the
perspective of an observer.
Searched: run 2297 (physics.membrane: carriers as Ramanujan-weighted day averages; summed as intensities the masses
wash out; carrier 6 alone gives one heavy state), runs 2290-2291 (Maxwell's fish-eye = Mercator through the exponential;
weight n^2 = 4/(1 + r^2/R^2)^2), WAL-021.
## The rule (put in, one line each)
- Each sub-screen d = 2, 3, 5 has its own fish-eye; a Higgs root h is seen there with weight
  w_d(h) = 4/(1 + r_d^2/R_d^2)^2, r_d^2 = |P_d h|^2 its brightness, R_d^2 = r_d-mean = rank_d/4 (1/4, 1/2, 1): the mean
  brightness of the 240 roots, which are spread evenly (no fit). Also the plainest lens, w_d(h) = brightness.
- The steady part is the backlight: weight 1. A beat (mixed carrier 6, 10, 15, 30) sees the product of its waves'
  weights.
- The observer adds amplitudes: D_obs = sum over d | 30 of D_d[ sum_h (prod_{p | d} w_p(h)) M_h ].
  With every weight 1 this is 30 M (the machine's corner as it happens); with only the backlight it is run 2282's day.
NB: the five-sub-screen is taken whole here (4 directions); runs 2288-2296 used only its hidden plane.
## Predictions
Amplitudes can cancel where intensities could not: the spread grows beyond run 2297's sums (1 : 1.07 : 1.5 : 2.2) and
the single heavy state of carrier 6 may survive; I expect ratios up to ~100, not the leptons' 1 : 16.8 : 3477.

## Results (`out.txt`, ~8 min; module tests pass: the combiner gives 30 M with all weights 1 and the day with none)
- The fish-eye weights are exact squares: w = n^2 with index n = 2/(1 + x), x = brightness / (rank/4). On the
  two-sub-screen a root's brightness is <a, u>^2/2 with <a, u> in {0, +-1, +-2} (u = u2, the W), so 1 + x = 1, 3, 9
  and the index is 2, 2/3, 2/9: a ladder of thirds, exact (by hand, checked on the Higgs roots). A root lying wholly on
  the two-sub-screen (+-u itself) has index 2/9. A shape, noted as a lead (blank I.12 asks for the count that gives
  2/9); not tested further.
- Masses, old labels (heaviest/each): fish-eye combiner 1 : 1.01 : 1.71 : 1.73; brightness lens 1 : 1.03 : 1.50 : 1.87;
  no lens (the machine's corner, 30 M) all equal (51.96 four times); backlight only (the day) 1 : 1.39 : 3.57 : 0.
  Tick frame: fish-eye 1 : 1.04 : 1.06 : 4.5 : 5.2; brightness 1 : 1.04 : 1.04 : 3.9 : 4.3; no lens 1 : 1.03 : 1.03 :
  4.35 : 4.35; day 1 : 1 : 1.31 : 1.31 : 3.28.
- Prediction FAILED: added as amplitudes with these lenses the waves do not cancel; the sum is close to the machine's
  own corner (30 M, all masses equal in the old labels), and the single heavy state of carrier 6 does not survive.
## Verdict
A lens that weighs the Higgs roots by their brightness on each sub-screen and adds the three waves leaves the masses
within a factor two (old labels) or five (tick frame). The combination is dominated by the instant corner, which the
day's waves rebuild when no carrier is suppressed. A hierarchy needs a lens that suppresses carriers strongly and
unequally (a focus), not one that weighs each by order-one factors. Put in and not forced: the fish-eye on every
sub-screen, R_d, the backlight's weight, the product rule for beats.
