# Run 2423: the energy levels of light nuclei in the observer's durations

(Runs 2420 to 2422 are another session's.)

**Searched first.** nuclei.force.day_product (runs 2361 to 2369: the force is the product of two days,
6 shared - 9/2 + 30 t3 t3'), nuclei.spin_isospin (ground pulls, s = 1/4, run 2367), nuclei.few_body (bindings;
kappa = m c^2/ℸ, CRY-NEW-174; runs 2368, 2371, 2388), nuclei.day_split (E, O; frequency overlaps, run 2346),
CRY-NEW-215 (the observer's durations; only a period cancels the clocks of three and five), CRY-1829.

**Where levels used machine durations.** The nuclear pair force (a sum over the machine day) and the walk's scale
kappa = m c^2/30 (a day's share of the rest energy). The particle mass tables and the stack's body levels also sum over
a day (not redone here). The hydrogen atom engine (atoms.on_the_net) uses no machine duration: a static net, g put in.

**Predictions.** (1) Over a period the hour's clocks cancel, so the force keeps only k0 and k15 of the day product.
(2) With the deuteron pinned, the observer's pulls change the triton by under one per cent.

**Results (tests/nuclei/test_period_product.py; exact unless said).**
1. On all 190 nucleon pairs: day product = 3/10 (steady) + 30 t3 t3' (clock of two) + 6 shared - 24/5 (clocks of three
   and five). All the slots' part is in the hour. Confirmed.
2. The period product (E12 link form of the two period moves) = 30 (k15 - 3 k0) = -27 + 900 t3 t3': 198 for pp, nn;
   -252 for pn; the slots drop out.
3. Spin-isospin ground pulls by the mean 900 (machine by 30): deuteron 39/25 (1.8), S = 1; pp 11/25 (0.6), S = 0;
   triton, helium-3, helium-4 exactly 1 (1.0175), S = 1/2, 1/2, 0; A = 5 0.612 (0.652); A = 6 13/25 (0.559), S = 1.
   In the observer's durations the three- and four-nucleon ground states are Wigner's SU(4) exactly.
4. Prediction 2 FAILED. Deuteron pinned at 2.2246 MeV, m c^2 = 938.92 MeV (passed in, measured), s = 1/4:
   machine pulls, kappa = m c^2/30: triton 8.173, helium-3 7.582; observer pulls, kappa = m c^2/60 (the period):
   8.853, 8.402; observer pulls, kappa = m c^2/30: 10.291, 9.685; m c^2/15: 12.320, 11.508 (measured 8.482, 7.718).
   The deuteron's pull falls more than the triton's (pull ratio 0.877 against 0.837), and binding near threshold is
   steep. bind.py has the run.

**Reading.** The fully observer-side pairing (its product, its period as the scale) is 4 % high on the triton and 9 %
on helium-3; the fully machine-side 4 % and 2 % low. s = 1/4 was tuned on the machine's pulls (run 2367), so this is
not yet a fair comparison. Not chased further numerically (one round).

**Limits.** One root per nucleon (the seesaw's), as in day_product. kappa's divisor in the observer's durations is a
choice among four, period, link share; the period was taken as the natural one, not derived. Mass tables and stack
levels not redone.
