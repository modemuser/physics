# Run 1017: how compact a body can be before the taking back stops (2026-11-17)

Maybe the proof tells us something. The worry from run 1016: the swing of a body at rest grows as the field
goes flat. Worked through before any run.

1. What "stops being possible" is. The dwell angle is arccos(clock over ruler), and clock over ruler is at most
   one: light cannot do more than one site per step. That is U >= 0, the bit share at least the tick share.
   After a step in which the body has taken back, the field at its sites is low by the swing b. So the limit is
   b <= (smooth field at the site): the body can take back only what the site has above flat, its surplus of
   bits over ticks.

2. The swing in a given smooth field (near flat, theta' = 1/sqrt(U); a body at rest; rho its weight at the site).
   The field at the site is S + b and S - b in turn (S the smooth field), and by `alternating_stays` and
   `swing_split`
       b = (g rho / 4) (theta'(S + b) + theta'(S - b)).
   With b = beta S and kappa = g rho / (2 S^(3/2)):
       beta / ((1 + beta)^(-1/2) + (1 - beta)^(-1/2)) = kappa / 2.
   The left side rises from 0, has its largest value 0.272 at beta = 0.76 and falls to 0 at beta = 1. So in a
   given smooth field a steady swing exists only for kappa <= 0.544, and then beta <= 0.76.
   A bound that can be proven: b sqrt(S - b) >= g rho / 4 and b^2 (S - b) <= 4 S^3 / 27 give
   (g rho)^2 <= (64/27) S^3, that is kappa <= 0.77.

3. A lone body. Its smooth field is its own. For a bell of width sigma (standard deviation of the weight, per
   axis) and flip angle m: S at the centre = 0.127 g m / sigma, rho at the centre = 1/(15.75 sigma^3), so
       kappa = 0.70 / (sqrt(g) (m sigma)^(3/2)),
   and kappa <= 0.544 reads  sigma >= 1.19 / (g^(1/3) m).  For a coupling of order one that is a little more
   than 1/m sites, the number of steps in which the body's own clock turns by one radian.

4. But the smooth field is not given. With the swing the body writes more on average: the mean of the two
   amounts is m/L + (theta'(S - b) - theta'(S + b))/2 per unit weight, and the second part grows without bound
   as S - b goes to zero. What is written more deepens the body's own field, at the centre by about
   0.127 g / sigma per unit, while the swing lowers the field there by g rho / 4 = g / (63 sigma^3) per unit.
   For sigma above one site the first wins. So I expect the body to hold itself off the limit: as the low value
   of the field nears flat, the body writes more and lifts it. The price would be a body that writes more than
   its mass.

`compact1017.py`: three dimensions, 128^3 sites, the rule in time for the field. The body is held at rest with a
fixed bell shape cut off at three widths (flip overlap one at every site, as for a body at rest), and writes by
the per-step rule, m/L minus and plus lambda theta'(U) per unit weight. 40 steps with lambda = 0 (the own field
settles), 50 steps in which lambda rises to one, 30 steps at one. The run stops if the field at a site of the
body reaches flat. This is the field's side only; the walk's side (the amounts) was run 1016.

Predictions, written before the run.
C1. At the centre the swing obeys the equation of point 2 with the smooth field measured there (and the exact
    theta'), to 5% for sigma >= 5.
C2. A lone body with g = 0.3, m = 0.3 (bare limit sigma = 5.9), with lambda raised slowly: the field stays above
    flat for every width from 12 down to 3. I am not sure of this one; point 4 is an estimate.
C3. In every run that survives, kappa taken with the measured smooth field stays below 0.55 and beta below 0.8.
C4. The mean amount over the mass grows as the body shrinks: between 1.2 and 3 at sigma = 6, above 3 at
    sigma = 3.
C5. Scaling: the same for g = 0.03, m = 0.3 and g = 0.3, m = 0.15 at the same sigma m g^(1/3).
C6. Switched on at once (lambda = 1 from step 40) the field does reach flat for widths at or below the bare
    limit (sigma = 5), because the swing answers in a step or two and the smooth field only after about sigma
    steps; at sigma = 12 it does not.

First results (`res_compact.json`), and what they sent me to.
- C2 failed. The field reached flat at the centre for sigma = 4 (step 119) and sigma = 3 (step 94); in a longer
  run also for sigma = 5 (step 139). Not during the rise of lambda but in the steps after, by a growing wobble.
- C4: the body does write more than its mass: 2.05, 2.38, 2.60, 2.74 times at sigma = 12, 8, 6, 5 (g = m = 0.3),
  and its smooth field is 2.5 to 3 times the bare one. I had expected 1.2 to 3 at sigma = 6 (held) but not 2 at
  sigma = 12. The extra amount per unit weight is about g rho / (4 S^2), and S is small for a wide lone body.
- C3 held where the run survived: kappa with the measured field 0.05 to 0.13, beta below 0.27.
- C5 failed: at the same sigma m g^(1/3) the cases g = 0.03 and m = 0.15 write 3.6 to 5.1 times the mass and
  stay far from the limit. The bare limit is not what governs.
- C6 held: switched on at once, sigma = 8 and 5 reach flat in the first step, sigma = 12 does not.
- C1, read properly (the swing as the alternating part, the smooth field as the two-step mean): measured swing
  over that of the local equation 0.97, 0.90, 0.90 at sigma = 12, 8, 6. Within 10%, not within my 5%.

The wobble, step by step at the centre (sigma = 6): among the even steps the field goes 6.127, 6.084, 6.137,
6.080, 6.156, 6.079, 6.194, 6.088, 6.267 (x 1e-3), and the odd steps the same way. A ripple of period four
steps, growing. That is half the frequency of the alternation: a parametric resonance.
Worked through. The swing part of the amount is -/+ theta'(U) rho, which depends on the field. A small change
dU of the field changes the amount by (-1)^t |theta''| rho dU, so
    dU(t+1) + dU(t-1) = 2 avg dU(t) + 2 kappa (-1)^t dU(t),      kappa = g rho |theta''(U)| = g rho / (2 S^(3/2)).
The lattice has waves of period four steps (cos omega = cos k_x cos k_y cos k_z = 0: any wave with one
component of k equal to pi/2), and those with two such components do not move. For them avg dU = 0, and over two
steps the map has trace -(2 + 4 kappa^2): they grow, by asinh(kappa) per step, for any kappa above zero. A body
of finite size loses some of the ripple by spreading (of order 1/sigma^2 per step).

Prediction, written before the run (`compact1017.py ripple`).
C7. A ripple of period four sites and steps (cos(pi x/2) cos(pi y/2) under the body's bell, 1e-3 of the field)
    put in at step 90 grows at a rate between 0.5 and 1.0 times kappa at the centre: for sigma = 6, 8, 12
    (kappa 0.107, 0.078, 0.048) between 0.05 and 0.107, 0.04 and 0.078, 0.024 and 0.048 per step. With lambda = 0
    (no taking back) the same ripple does not grow.

Results, ripple (`res_ripple.json`, 192^3 sites so that the body's images in the periodic box are not felt before
step 156; the first try on 128^3 was spoiled by them from step 128 - 3 sigma, and my filter let smooth changes
through; both repaired).
  g = 0.3,  m = 0.3, sigma = 6     kappa 0.109   rate 0.067 per step   0.62 kappa
  g = 0.3,  m = 0.3, sigma = 8     kappa 0.082   rate 0.077            0.95 kappa
  g = 0.3,  m = 0.3, sigma = 12    kappa 0.053   rate 0.051            0.96 kappa
  g = 0.03, m = 0.3, sigma = 8     kappa 0.091   rate 0.088            0.97 kappa
  g = 0.3,  m = 0.3, sigma = 8, no taking back (lambda = 0): the ripple shrinks, -0.015 per step
C7 held.

So far the body was held fixed. Check with the walk itself (`walk1017.py`): the three-dimensional walk of run
1014, one body, flip angle 1.2, 7 sites wide, a uniform field of 3e-4 at the start, coupling 0.0275 (kappa about
0.09 once the own field has settled). 30 steps writing the clock part only, 30 steps in which the swing part
rises to full, the ripple put in at step 62, followed to step 104. Control: the same with the swing part left
out throughout.
Prediction, before the run.
C8. With the walk the ripple grows at 0.5 to 1.0 times kappa at the centre; in the control it does not grow.
    Reason for expecting the body's own answer to matter little: it enters with a further factor of about
    2 sqrt(S), which is small in a weak field.

Result, the walk itself (`res_walk.json`). Weight at the centre 1.66e-4 falling to 1.44e-4 (the packet
spreads), smooth field 1.2e-3, kappa 0.056 to 0.052.
  with the swing part      the ripple grows from 1.18e-6 to 4.05e-6 between steps 68 and 100: 0.050 per step,
                           0.93 kappa
  swing part left out      8.7e-7 to 6.9e-7: it does not grow (the fitted slope, +0.016, is noise on a wiggle)
C8 held. The ripple is not a product of holding the body fixed.

Without the taking back the ripple at the centre shrinks (-0.015 per step at sigma = 8): it spreads out of the
body. So there should be a threshold: growth only where kappa beats that loss.
Prediction, before the run (`compact1017.py threshold`: the body held fixed, a uniform field U0 added so that
kappa can be made small at a fixed width).
C9. Rate = kappa - loss to within 0.3 kappa, the loss being the shrinking measured without the taking back at
    the same width; the loss goes as 1/sigma^2 (sigma^2 x loss the same within a factor 1.5 at sigma = 6 and
    12). So the ripple grows only where kappa sigma^2 is above a number of order one.

A fault in my rate estimate, found on the weak cases and repaired: I had fitted the size of the ripple at every
step, but the ripple has two phases, one on the even and one on the odd steps, and where one of them is near
zero the fit is meaningless (it gave "growth" of 0.013 per step where the ripple in fact shrank). Now the size
is the root of the sum of squares of two successive steps. All ripple numbers below are with that estimate; the
table further up (C7) changes little: 0.60, 0.94, 0.93, 0.97 kappa, and -0.0065 without the taking back. The
walk: 0.046 per step, 0.86 kappa; control -0.007. C7 and C8 stand.

Results, threshold (`res_threshold.json`, 192^3, the body held fixed, g = m = 0.3, a uniform field U0 added).
  sigma = 6   without the taking back: -0.0130 per step
     U0 = 0       kappa 0.109   kappa sigma^2 3.9    rate +0.066
     U0 = 0.006   kappa 0.054                 2.0         +0.040
     U0 = 0.012   kappa 0.027                 0.96        +0.012
     U0 = 0.03    kappa 0.008                 0.29        -0.008
  sigma = 12  without the taking back: -0.0014 per step
     U0 = 0       kappa 0.053                 7.6         +0.049
     U0 = 0.003   kappa 0.021                 3.0         +0.015
     U0 = 0.006   kappa 0.0096                1.4         +0.004
     U0 = 0.012   kappa 0.0038                0.55        -0.0005
C9: the formula rate = kappa - loss holds within 0.3 kappa in five cases of eight and fails in the three
weakest; the loss does not go as 1/sigma^2 (sigma^2 x loss is 0.47 and 0.20; the shrinking is not exponential,
so the number depends on the window). The substance held: the ripple grows where kappa sigma^2 is about one or
more and shrinks below; the change of sign lies between 0.3 and 1.0 (sigma = 6) and between 0.55 and 1.4
(sigma = 12).

Lean (`Physics/Swing.lean`, added): `steady_swing_bound` (a steady swing below the smooth field S needs
(g rho)^2 <= (64/27) S^3); `ripple_grows`, `ripple_size`, `one_lt_growth` (for kappa the same at every site the
wave cos(pi x/2) with the signs 1, 1, -1, -1 in time solves the rule for a small change of the field and grows
by kappa + sqrt(1 + kappa^2) per step, for every kappa > 0).

Summary of run 1017.
- What "cannot take back any more" is: the field at the site at flat, the bit share down to the tick share. In
  a given smooth field a steady swing exists only for kappa = g rho / (2 S^(3/2)) up to 0.54 (proven: 0.77).
- A lone body does not come near that: the swing makes it write 2 to 5 times its mass, which deepens its field.
- What ends it is a ripple of period four sites and steps at the body, driven by the alternation at half its
  frequency. Proven for uniform kappa: growth for every kappa > 0. Measured under a body: 0.6 to 0.97 kappa
  where kappa sigma^2 is 2 or more, also with the walk itself (0.86 kappa); shrinking where kappa sigma^2 is 0.3
  to 0.55; shrinking without the taking back. Once it grows it grows until the field at the centre is flat (49,
  29 and 4 steps after full strength at widths 5, 4, 3).
- So there is no smallest size as such. There is a condition, kappa sigma^2 below about one, that is
  sigma S^(3/2) above about g W / 22 for a bell of weight W: wide enough or in a deep enough field. A lone body
  in a flat field never meets it (its own field would need sigma below about g W m^3 sites).
- Predictions: C3, C6, C7, C8 held; C1 within 10% and not my 5%; C4 held at sigma = 6 and I had not expected a
  factor two at sigma = 12; C2 and C5 failed; C9 held in substance and failed as a formula.
