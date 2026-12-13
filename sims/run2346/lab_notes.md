# run2346: the 8 Dec balance rerun with the tick's own carriers in place of the put-in one half a pixel

## Searched first
- Run 2345 (CRY-NEW-129): nucleon number is the steady line (H = -b); what passes between nucleon roots rides the
  carriers (movers on 5, the changer on 2); each modem part hosts one family of carriers whole.
- The 8 Dec scratch probes (the older deck plan and its nucleus probes, kept privately; no run folder, no record):
  each nucleon root's day split into a charge part c (spreads freely, kernel g, Watson's g0 = 1.34466) and the part a
  along the neutrino's bits plus the rest R, taken in at a share mu = 1/2 of the pixels passed,
  K = sum_n (1 - mu)^n P_n = (1 - (1 - mu) lambda)^-1; gain = 15 A - D, D = sum over pixels of overlap x kernel.
  With it: valley right (2469 of 2702 decay directions with a deuteron a pixel), but the holding too weak: the four
  lightest, one nucleon a pixel, every pixel taking in: deuteron 1.26, triton 1.57, helium-3 1.10, helium-4 2.04 counts
  against measured 1.65, 6.31, 5.74, 21.04 (1.345 MeV a count); gain per nucleon of round clusters never above 0.96;
  too few protons chosen (7 of 20, 17 to 19 of 56). mu = 1/2 was put in (the best of a scan).
- registry find: no record of a frequency-resolved exchange kernel.

## The rule, nothing put in beyond 8 Dec's net and the propagation
A root's day g_t = <W^t a, theta> is linear in the root, so its spectrum is its carriers: for a nucleon root the
frequencies 0 (steady), 2pi/5 and 4pi/5 (the five-carrier) and pi (the two-carrier). The overlap of two days splits
exactly by frequency, <V_a, V_b> = sum_k Re(F_a(k) F_b(k)*)/30. Each part travels with the kernel of a quantum that
hops one link a step and turns by omega a step: K_omega = Re (1 - e^{i omega} lambda)^-1 on the net of twelve
neighbours (lambda the hop's symbol), normalised at 0; the steady part (omega = 0) keeps 8 Dec's g/g0. Self term 15 a
root as before. This replaces the split by charge and neutrino, and the put-in mu = 1/2.

## Predictions (before computing)
Q1 (by hand, structural): proton and neutron roots have the same steady part (f = -3 both), so the steady line pushes
   every pair alike and does not tell protons from neutrons; the kind (and with it the charge difference) sits in the
   period-2 part, which is short range here. So there is NO long-range push of protons: the valley cannot bend to
   neutron-rich heavy nuclei; chosen proton numbers stay near A/2 (or are set by the short-range kind term).
   The electric push needs charge Q = Y + T3, a mix of the steady and the two-carrier: the tick alone does not single
   out the photon's direction. Predicted failure of the valley.
Q2: the steady part costs 9/30 a pair at every distance (long range), so the gain per nucleon of round clusters
   peaks at small A (below 20) and turns to a loss before A = 60.
Q3: the four lightest: the deuteron bound, 0.5 to 3 counts; helium-4 over deuteron 2 to 5 (measured 12.7): the
   helium-4 jump not reached.
Q4: kernels with omega > pi/2 change sign at the first neighbour (pi exactly: (1 + lambda)^-1), so like parts at those
   frequencies hold: the holding comes from the two-carrier and the 4pi/5 plane, not the 2pi/5 plane.

## Not done
No fit, no unit fitted (counts compared with measured binding at 8 Dec's 1.345 MeV a count, one nucleon a pixel).

## Results (out.txt, results.json; net L = 144, one nucleon root a pixel)
Spectrum of the nucleon roots: k = 0, 6, 12, 15 only (steady, five-carrier's two planes, two-carrier), as expected.
Overlaps: steady 0.3 for every pair; k = 15 is +7.5 for like kinds, -7.5 for unlike (the kind, tau); the five-carrier
parts take 7 values (-5.08 to 6.28) by slot.
Kernels at the first, second, third neighbour (normalised at 0): steady g/g0 0.256, 0.171, 0.145 (8 Dec's);
2pi/5: -0.0034, -0.0245, -0.0125; 4pi/5: -0.0555, +0.0072, +0.0039; pi: -0.0674, +0.0207, +0.0083.
8 Dec's put-in mu = 1/2 gave 0.0523 at the first neighbour: the turns per step reach the same size, 0.056 and 0.067,
but with the opposite sign.

The four lightest (gain in counts; by frequency steady / 2pi/5 / 4pi/5 / pi):
  deuteron  -0.461 (-0.154, 0.006, 0.697, -1.011)   measured 1.65   8 Dec 1.26
  triton     0.639 (-0.461, 0.019, 2.092, -1.011)   measured 6.31   8 Dec 1.57
  helium-3   0.639                                  measured 5.74   8 Dec 1.10
  helium-4   1.279 (-0.923, 0.038, 4.185, -2.021)   measured 21.04  8 Dec 2.04
Round clusters, roots free: gain per nucleon 0.78 (A = 2), 1.84 (4), 2.89 (8), 3.62 (16), 3.65 (20), 3.51 (28),
3.30 (36), 3.28 (56) counts; the chosen nuclei are all protons or all neutrons at every A.

## Against the predictions
- Q1 (the steady line does not tell protons from neutrons; no long-range proton push): HELD as stated. The valley
  fails worse than predicted: not N = Z but a single kind, because of the next point.
- Q2 (peak below 20, a loss before 60): FAILED. The peak is at about 20 (3.65 counts) and the gain stays near 3.3
  at 56: the steady part's 0.3 a pair is too small to undo it by 60.
- Q3 (deuteron bound 0.5 to 3; helium-4 over deuteron 2 to 5): FAILED. The deuteron is unbound (-0.46); helium-4 gains
  1.28, less than 8 Dec's 2.04, against 21 measured.
- Q4 (the kernels above pi/2 change sign at the first neighbour; holding from 4pi/5 and pi): HALF. 4pi/5 and pi change
  sign as predicted and 4pi/5 holds (+4.19 in helium-4); 2pi/5 is also slightly negative (not predicted) and adds
  nearly nothing; pi works against the deuteron: with a negative kernel at contact, like kinds gain and unlike lose,
  the opposite of the rank-1 sign along kind under a positive kernel (CRY-NEW-112) and of nature (pn binds, pp and
  nn do not).

## Reading
- Supplied: the reach. A quantum that turns by 4pi/5 or pi a step reaches its first neighbour at 0.056 to 0.067 of
  its own pixel, the size 8 Dec had to put in as one half a pixel (0.052).
- Not supplied: the sign at contact. Turning makes the kernel alternate, so at contact like parts attract. That gives
  holding on the five-carrier but sorts the kinds the wrong way on the two-carrier, and leaves the deuteron unbound.
- The electric push is absent in the tick's split (the charge mixes the steady line and the two-carrier); 8 Dec
  put charge in as the freely spreading part.
- One round; not chased. Whether the static exchange is the real part of sum_n e^{i omega n} P_n (as here) or its
  modulus, or a sum over both turns of a carrier, is the choice the result hangs on; it is not decided by the tick.

## Limits
One nucleon root a pixel only (8 Dec's deuteron-a-pixel case not redone); clusters by sweeps, not proven lowest;
nothing fitted.
Ported 13 Dec: the logic now lives in physics.matter.day_split.frequency_overlaps, kernel_at_frequency, balance_by_frequency, best_roots_by_frequency, lowest_by_sweeps, round_sites (tests in tests/test_day_split.py).
