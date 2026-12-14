# Run 2424: the spin-split share on the observer's side

**Searched first.** config 'nucleon_spin_split' (s = 1/4, put in, 'chosen from the table's need, not derived'),
CRY-NEW-151 (run 2367), CRY-NEW-186 (s = 0.24 loses the crystal's alternation), CRY-NEW-217 (run 2423),
nuclei.force.day_product.frame_day_product (the four renderings).

**What s is.** pull per pair = (1 - s) mean + s ground(A): how much of the spin-isospin split a pair feels around
Wigner's SU(4) mean. A put-in on the machine side.

**Plan, one round, a guide.** Fit s nucleus by nucleus (triton, helium-3, helium-4; deuteron pinned; measured values
passed in) on each side and scale; ask whether one s serves all, whether it is a pretty fraction, and look for a source.

**Predictions.** The observer side with the period's scale needs s > 1/4, near 1/3 for the triton, more for helium-3.

**Results (deuteron 2.2246, m c^2 938.92; triton 8.482, helium-3 7.718, helium-4 28.296 MeV, measured).**

| pulls | kappa | s triton | s helium-3 | s helium-4 |
|---|---|---|---|---|
| machine (day) | m c^2/30 | 0.2390 | 0.2451 | 0.2250 |
| observer (period) | m c^2/60 | 0.2747 | 0.2965 | 0.1909 |
| observer | m c^2/30 | 0.3326 | 0.3410 | 0.3131 |
| observer | m c^2/15 (link share) | 0.3638 | 0.3632 | 0.3786 |
| observer | m c^2/4 (four) | 0.3620 | 0.3545 | 0.3867 |

Prediction partly met: s > 1/4 for the triton and helium-3 with the period's scale, but 0.27 and 0.30, not 1/3; and
helium-4 wants less, so no one share there. With the link share's scale one share serves the triton and helium-3 to
0.0006 (helium-4 0.016 away, on a ball of R2 = 8). The machine side is tight around 1/4 (run 2367's choice).

**A source looked for.** The four renderings of the turn (frame_day_product): within one slot relation the average
scatters (e.g. -13 to -9 where the day gives -12); no clean quarter. Not the source.

**Reading (a lead, not a result).** The observer's two frames may be: the force read over the period (60), the energy
counted per link share (15, half a day on one link). s near 0.364 (4/11 = 0.3636 is near: a count match, a guide).
Not chased further numerically.

**Limits.** helium-4 on a ball of R2 = 8 (both sides); one root per nucleon; s still a put-in on both sides; the scale's
divisor chosen by which makes one share work, which is a fit.

**Slip and withdrawal (same day).** Fitting a new share and proposing it (4/11) as a second put-in was wrong: a put-in
is not added to make a fit work. Tested instead with the one share already in config (1/4): observer pulls, period's
scale: triton 8.853, helium-3 8.402, helium-4 25.898; a link share's scale: 12.32, 11.508, 41.09; machine's day 8.173,
7.582, 26.297 (measured 8.482, 7.718, 28.296). The observer's durations do not improve the bindings: thrown out of the
binding path. fit_share removed; the exact period product (slots drop out, SU(4) at A = 3, 4) stays.
