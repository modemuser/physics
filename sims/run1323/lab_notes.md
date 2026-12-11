# Run 1323: what each order of the thirds does to the map's knots

Follows run 1322 (the table of patterns). Brief of 28 Nov: (a) the first-order term QUA-127; (b) the
doubler MAT-121 and the handed slab MAT-122; (c) weight against inertia QUA-080: the fall of two masses in a
weak field with both walks; (d) which words of "special relativity" (QUA-018) and "Dirac" (BOD-041)
survive; (e) what gets worse.

## Searched first

As run 1322, plus QUA-080 (weight against inertia: rest phase m N, inertia tan m from cos E = cos m cos k,
fall ratio m cot m; TopDown/Body/MassAngleKnot), QUA-018 (TopDown/Quantum/SpecialRelativity: ccc_long_wave,
body_long_wave: "the body's handed part being third order"), BOD-041 (DiracWalk.dirac3_dispersion),
MAT-122 (Mixed/Particles/HandedSlab: the slab binds a mode exactly when |W| < m0 < 2 - W, W put in), MAT-124
(walk then mirror: 8 and 8 zeros per zone). Run 1236 is the horizon fall on one line, not a weak-field
equal-fall test; QUA-080's numbers are from the law (InertiaFromMotion), so here the fall is done with
packets on the 3D net, which QUA-080 did not do.

## Tested

(c) Two walks, the map's (xyz every tick) and the palindromic (xyz, then zyx), light at one link a tick
(theta = 0), flip angle mu(n) = m N(z) with a weak clock N(z) = 1 - g (L/2 pi) sin(2 pi z / L) on a
periodic net (L = 96), g = 0.002, masses m = 0.4 and 0.8, packets of width 6 at rest, projected on the
band of positive E with the closed projector (both walks have U + U^-1 scalar at theta = 0), 40 ticks.
Measured: the centroid's fall; compared with the law averaged over the packet: a(t) = g (m cot m)
<cos(2 pi z/L)>_t (rest phase m N, inertia tan m). Also by sympy: the k^2 and k^3 coefficients of E with
mass for both walks along the axis, the face and the body diagonals.

## Predicted before (saved before the first real run)

Caller's: none specific beyond the questions.
Mine:
(a) every pattern with as many mirror ticks as plain ones removes the cubic (from run 1322); the
    screw of orders keeps it.
(b) the palindrome has 8 zeros a zone at E = 0 (MAT-124) of both hands in equal number; since its law is
    even it has no hand at all, so MAT-122's "one hand binds, not its doubler" has nothing in the walk
    to grip; the slab rule's own W would have to supply the hand.
(c) Both walks: the same rest phase (w = 1 at p = 0 for any order), the same k^2 coefficient (inertia
    tan m), so the same fall, ratio a(0.8)/a(0.4) = (0.8 cot 0.8)/(0.4 cot 0.4) = 0.8166 within a few
    parts in a thousand; the two walks agree to better than 1e-3 relative. The order of the thirds does
    nothing to QUA-080's gap.
(d) QUA-018: "share omega^2 = k^2 at leading order in every direction" survives word for word; "the
    body's handed part being third order" becomes "the body has no handed part; its first departure is
    fourth order". BOD-041: the exact form sin^2E = sin^2 mu r^2 + cos^2 theta (1 - r^2) does not
    survive (pal_law instead), "for small momenta E^2 = mu^2 + |p|^2, the same in every direction"
    survives at theta = 0; at theta not 0 it fails (two bands, QUA-130) unless a period-4 pairing is
    found (run 1322 scans it).
(e) Worse: period two in time, a quartic four times the field's, four times the zeros, two bands with
    theta not 0, and the uniqueness of D'Ariano and Perinotti (which singles out the fixed order with
    every tick alike) no longer covers the walk.

## Results

(written after the run)

### (c) the fall (run.py, then analysis.py once)

| walk | m | fall in 40 ticks, measured | law averaged over the packet's momenta | gap | m cot m at one momentum |
|---|---|---|---|---|---|
| map (xyz every tick) | 0.4 | 1.1891 | 1.1537 | +3.1% | 0.9458 |
| palindrome (xyz, zyx) | 0.4 | 1.1720 | 1.1387 | +2.9% | 0.9458 |
| map | 0.8 | 1.0804 | 1.0889 | -0.8% | 0.7724 |
| palindrome | 0.8 | 1.0500 | 1.0587 | -0.8% | 0.7724 |

Net L = 96, g = 0.002, packet width 6, theta = 0, 40 ticks; squares kept to 2e-14.
- Ratio heavy over light: map 0.909 measured, 0.944 law averaged; palindrome 0.896 and 0.930; one momentum
  (m cot m) 0.821. The packets are not at rest in momentum: the spread of momenta lowers the light one's
  inertia response more, which is why the ratio is nearer one than m cot m.
- The two walks differ by 1.4% (m 0.4) and 2.8% (m 0.8) in the fall; the law averaged over the packet gives
  1.3% and 2.8%: the difference is the packet's momenta meeting the palindrome's larger quartic (its
  inertia grows faster with momentum), not a difference at rest.
- By sympy (run.py, k_coefficients_theta0), exact: along the axis, the face and both body diagonals, both
  walks have E = mu + k^2 cos(mu)/(2 sin(mu)) + ..., the same rest phase and the same k^2 coefficient
  (inertia tan mu); the only k^3 term is the map's along the body diagonals (-+ sqrt3 cos mu/(9 sin mu)),
  absent for the palindrome.
- So at one momentum the fall ratio is m cot m for both walks: QUA-080's gap is untouched by the order of
  the thirds. Prediction (c) held for the law; "the two walks agree in packets to 1e-3" FAILED: 1.4% and
  2.8%, explained by the law averaged over the packet (one round, not chased further). The remaining 3%
  gap at m = 0.4 between the packet and the law average (band projection weights, the linear
  interpolation of <cos>) is reported and not chased.

### (a), (b), (d), (e) (from run 1322's table; by hand from it)
- (a) held: every pattern pairing each order with its reverse removes the cubic; the screw of orders keeps it.
- (b) held: palindrome 8 zeros a zone, four of each hand (run 1322); the walk has no hand, so MAT-122's
  one-hand binding must come from the slab rule.
- (d) held as predicted; with the ruler the period-4 pattern of run 1322 keeps one band (not predicted), its
  massive law not derived.
- (e) held; also: the map's flips already alternate with period two when theta is not 0.

## Slips
- First fall comparison used the law at one momentum (m cot m); for packets of width 6 that is off by
  14% at m = 0.4. The house rule (compare with the law averaged over the packet's momenta) was then
  applied once in analysis.py.

## Limits
- theta = 0 only (light at one link a tick); a weak clock field only, no ruler; two masses, one width,
  one g; periodic net of 96 we calculate on; the k distribution ignores the band projection's weights.
- QUA-080's choice (which requirement gives way) is untouched; nothing here bears on it.

## What it is and is not
Computed (packets) and exact by sympy (k^2 and k^3 coefficients). It shows the order of the thirds does
not enter the fall at long wavelength; it does not test the palindrome with a ruler (theta not 0), where
it has two bands (QUA-130).
