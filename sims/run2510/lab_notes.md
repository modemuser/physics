# run 2510: five cells of the cheat sheet (distance: waves, lens, statistical; light: waves; energy: lens)

Searched first (registry.py find / seen.py, twice each, words: ruler lens depth; displacement boost screen; light waves
clocks; light heading energy clocks; ruler variance stream; energy cosh lens): nothing earlier on any of the five.
Read: the filled neighbours (distance/projection and /screen, velocity/lens, momentum/lens, energy/waves, velocity/statistical).

## Predictions, written before any test ran
1. energy/lens: an observer at depth y reads a chronon of rapidity phi with E = m cosh(phi + y), m = 2 sqrt(E_e E_o);
   by the screen boost (observer.boost_four_momentum) as well as by the seesaw; m kept. Expect to hold for all 240 roots.
2. distance/lens: the ruler is psi = e^y sech y = 1 + tanh y at the chronon's own depth, and a displacement on the screen
   (the move of a root over a window, modem.point) boosts as dx' = dx cosh y + dt sinh y, interval kept. Expect to hold.
3. distance/waves: the move over a window splits by clock, c = sum_d M_w P_d a; the steady clock moves along time only
   (windows that are a whole number of link orders, 8), so every bit of space distance comes from the clocks 2, 3, 5; at
   the year (120) those add to nothing. Expect: holds; some roots show space at w = 8.
4. distance/statistical: the ruler estimated from B ticks, psi_hat = 2 omega_hat, is unbiased with
   Var(psi_hat) = (1 - u^2)/B and relative variance N/B (N = alpha/omega). Expect exact on all 240 roots against a
   direct binomial sum.
5. light/waves: NO root has an empty side (views test: 240 of 240 have two nonempty sides), so no chronon is a light on
   the waves; u_waves = f s2 / 15E stays strictly inside (-1, 1). A light keeps its chronon's clock energy
   E = b1 + 15 b2 + 10 b3 + 6 b5 (test_light); its |u| = 1 is the heading's, on the screen. Expect: max |u_waves| < 1.
   Guess for the bound: steady + two clocks alone give |u| <= 1/sqrt(15) if b2 = s2^2/30 (not yet checked).

## Results (all five hold; no cell owed)
- energy/lens: test_CRY_NEW_330 (modem/test_momentum_lens.py). E' = m cosh(phi + y) = E cosh y + p sinh y, m kept, all 240
  roots, read through observer.screen_boost (lens.energy_seen, lens.mass_seen). Prediction 1 held.
- distance/lens: test_CRY_NEW_331 (same file). psi^2 = (e^y sech y)^2 equals the projection's (2 omega)^2 on all 240 roots at
  their own depth; a root's screen displacement over windows 1, 2, 3, 5, 8, 30 boosts as (dx cosh y + dt sinh y), perpendicular
  part and interval kept; one step stays null. Prediction 2 held.
- distance/waves: test_CRY_NEW_332 (modem/test_momentum.py). c = sum_d c_d exactly (durations.clock_moves); the steady clock has
  no space part for windows 8, 16, 40, 120; so space comes from the clocks 2, 3, 5; zero over the year; nonzero on some roots at 8;
  at window 30 the steady clock does leave space. Prediction 3 held.
- distance/statistical: test_CRY_NEW_333 (thermo/test_kinematics_stat.py). psi_hat = 2 omega_hat is unbiased, Var = (1-u^2)/B,
  relative variance N/B, by exact binomial sum (B = 6) on all 240 roots. Prediction 4 held. Put in: ticks independent draws.
- light/waves: test_CRY_NEW_334 (modem/test_light.py). b1 = f^2/30 and 15 b2 = s2^2/30 exactly, so
  u = 2 f s2/(f^2 + s2^2 + 30(10 b3 + 6 b5)); |u| = 1 would need f = +-s2 and clocks 3, 5 dark: no root; max |u| = 1/3 (exact).
  Prediction 5 partly failed: I guessed the bound 1/sqrt(15) from steady + two; the actual steady+two bound is |u| <= 1 (AM-GM,
  equality at f = +-s2), and the 1/3 is the roots' own maximum with the clocks 3 and 5 lit. A light keeps E and gets |u| = 1 from
  its heading (Places, all 240 roots, a year: energy [4E, 0, 0, 0], screen speed 1).

## Slips
- Test 332 first asserted the steady clock has no space for every window incl. 30: wrong (30 is not a whole number of link
  orders); the test was corrected to windows that are multiples of 8, and 30 is asserted as the contrasting case.
- Test 334 first asserted speed 0 for roots with zero day sum (move zero, speed undefined); restricted to f != 0.
- Order slip: the code of cell 333 (thermo.kinematics.ruler_variance) was written before its test was run, so it never
  showed a red first; the other four tests were seen failing (AttributeError) before the code.
- (Exploration printed the root counts of (f, s2, b3, b5) once before test 334 was written, to know b2 = s2^2/450.)
