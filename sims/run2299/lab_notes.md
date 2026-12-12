# Run 2299: the focus: each carrier fades with depth at its own rate; the observer sits at one depth
Asked (12 Dec) to build the focus; the modem as a photographic lens (collimator, elements, film).
Searched: runs 2290-2291 (the fish-eye's waves on Mercator's strip obey Poeschl-Teller; a wave with azimuthal number m
is sech^m(y) at row y, peaked on the focal circle y = 0; the window keeps m = 10 on the five-sub-screen's hidden
plane), 2297 (physics.membrane: carriers as day averages), 2298 (weights of order one do not separate: a hierarchy
needs strong, unequal suppression).
## The rule
- Each sub-screen's lowest surviving harmonic m_d: the smallest m >= 1 with sum over the 240 roots of e^(i m psi) != 0,
  psi a root's angle on that sub-screen (each plane of the five-sub-screen separately; on the two-sub-screen's line
  psi is 0 or pi). Computed, not chosen.
- The focus: carrier d reaches an observer at Mercator row y with amplitude sech(y)^(m_d) (its lowest wave, focused on
  the focal circle y = 0); the steady backlight with 1; a beat d | 30 with the product over its carriers.
  D_obs(y) = sum_{d | 30} (prod_{p | d} sech(y)^(m_p)) D_d.   y = 0: the machine's corner 30 M; y -> infinity: the day.
- Put in: that the observer sees each carrier through its lowest wave, the product rule for beats. y is the observer's
  depth, a dial; marked: the thirds (tanh y = 1/3, y = ln sqrt2, sech^2 = 8/9), one golden layer (ln phi), one tick of
  E12 (ln lambda_12).
## Predictions
- m_d = 2d: 2, 6, 10 (the two-, three- and five-fold turns with the sign).
- Old labels: the day (y -> infinity) has one massless copy (run 2297); the slowest carrier (2) lifts it, so the lightest
  mass falls like sech^2(y)^2 = e^(-4y) at depth: an exponential ladder for ONE state, set by the depth; the other three
  stay within a factor 4 (the day's 1 : 1.39 : 3.57). Tick frame: no zero mode, no hierarchy.
- At the thirds (y = ln sqrt2) everything is order one.

## Results (`out.txt`, `out_exact.txt`; module tests pass, CORE_SLOW included)
- HELD: the lowest surviving harmonics are m_d = 2d: 2, 6, 10 (computed; now a test).
- Old labels, heaviest/each against depth: y = 0 (no lens) all equal; E12 tick 1 : 1.04 : 1.11 : 1.12; thirds
  1 : 1.09 : 1.25 : 1.29; golden layer 1 : 1.17 : 1.47 : 1.59; y = 2: 1 : 1.33 : 2.9 : 11; y = 4: 1 : 1.39 : 3.55 : 537;
  y = 8: 1.6e6; y = 12: 4.8e9. Three states settle on the day's 5.005 : 3.602 : 1.403 (1 : 1.39 : 3.57); ONE state, the
  day's zero mode, falls exponentially with depth.
- Exact (sympy): the zero mode is left (e_4 - e_2)/sqrt2 (the crosswise pair of run 2297), right
  (-1, -1, 3, 3)/sqrt20 on -e^c; the two-carrier lifts it at first order, coefficient u^T D_2 v = -11 sqrt10/5:
     m_light -> (11 sqrt10 / 5) sech^2 y = (11 sqrt10 / 5)(1 - u^2) = (44 sqrt10 / 5) alpha omega,
  numerically 6.95701 cosh^-2 y at y = 8 and 12. Prediction said sech^4 (e^-4y): FAILED in the power; it is sech^2,
  e^-2y, because the lift is first order in the two-carrier's amplitude sech^(m_2) = sech^2.
- Tick frame: no zero mode, no hierarchy: from the machine's 1 : 1.03 : 1.03 : 4.35 : 4.35 to the day's
  1 : 1 : 1.31 : 1.31 : 3.28; at most 1 : 7.7 at the thirds.
## Verdict
The focus gives the first exponential hierarchy in this series that is set by one structural number, the observer's
depth: the lightest state's mass is (11 sqrt10/5)(1 - u^2), i.e. proportional to alpha omega, the observer's share
product, while the other states stay at the day's order-one values. It belongs to one state (the copies 2 and 4
crosswise pair, massless in the day) and only in the old labels. Not reached: the leptons' pattern (the three others
are 1 : 1.39 : 3.57, the leptons' tau : mu is 16.8); what fixes the depth. Guide only: e^-2y = lambda_12^-222 would put
the observer 111 ticks of E12 deep.

## Working pictures (readings, not results; moved here from the glossary on 12 Dec)
- A camera: the steady part as a backlight, Mercator's projection as a collimator, the sub-screens as elements, the
  observer as the film; a carrier as a wavelength (never the quarks' colour), focusing at its own depth.
- One job in three kinds of hardware (from a side discussion): a modem, a lens cascade and a software radio each do a Fourier
  transform plus a choice of frequencies. Multi-carrier modulation is an inverse transform and demodulation a forward
  one; a lens maps its front focal plane to the transform on its back focal plane, a cascade chains transforms and an
  aperture picks frequencies; a software radio does it with retunable filters. A lens works in space, a modem and a radio
  in time; ours does both (the carriers 2, 3, 5 in time; the sub-screens and the fish-eye in space). Run 2297's
  P_d = (1/30) sum_t c_d(t) W^t is the demodulation as a Fourier sum. The closest match is the radio: the focus acts as
  a receiver tuned by depth, which decides which carrier passes. "Modem" stays the papers' word for the whole device,
  with modulation, demodulation and projection.

## Note (12 Dec, run 2310)
This run used the old labels (the electron's four copies, Higgs_10_6). In the one label set (particles) no zero mode of the day is lifted by the two-carrier; the constant c^2 = 242/5 is retired. The interval law m = c (1 - u^2) stays as a tool with c given.
