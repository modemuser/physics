# Run 1097: windings in time; the one-body count as one direction of size U (2026-11-20; probing)



## Part 1: a direction that swings in time (single waves, light, dwell 0.25)
The cell's direction b(t) = sum of parts d_k sqrt2 cos(2 pi t / T_k + phase_k). The same at every cell.
Energies from the product of the steps over one full period.
P1. Three parts at different rates (periods 64, 32, 16 steps... all dividing 64): the table is the time-mean
    of the single-direction tables, i.e. the three rank-one parts add, no cross terms, off by at most 5% of
    the parts (fourth order in the angles and 1/period^2); spin states together (1e-10).
P2. Two parts at the SAME rate: a cross term appears, proportional to the cosine of their phase difference;
    it vanishes when they are a quarter turn apart.
P3. Shorter periods (16, 8, 4): worse, as 1/period^2; at period 2 the split of run 1094 (0.2).

## Part 2: the count for one body, by hand, and for two
By hand, for U = M/r: 4 chi_ab = U^2 (delta_ab - r_a r_b / r^2). Check: the Laplacian of x_a x_b / r^4 is
-4 x_a x_b / r^6 + 2 delta_ab / r^4, and of 1/r^2 is 2/r^4. So the count is one direction along the slope
with size U (plus a part alike in all directions), at each cell, with nothing summed over distance.
Q1. Numerically (open grid, point masses, second differences, away from the masses): for one mass
    Laplacian(U^2 (delta - n n^T)/4) = d_aU d_bU to the differences' error (1e-2 relative), n = unit slope.
Q2. For two masses the same local form leaves a remainder: a share of d_aU d_bU that I guess is 0.1 to 0.5
    between and beside them and small near each mass.

## Results, part 1 (time1097.py, mean1097.py, fixed1097.py)
P1. FAILED. Three parts swinging at different rates: the table is off the time-mean of the single tables by
    9e-3 to 1.4e-2 where the parts are 4e-2 (a quarter to a third), and this does NOT fall with the period
    (64 to 256 steps). At half the sizes: 1.5e-3 of 1e-2. Two further looks did not remove it: comparing
    with the time-mean of the rate instead of the table (same), probing with a fixed momentum (same or
    worse; it depends on the phase the wave gathers per period). Spin states apart by 1e-3 (relative).
    I stop here (two looks at a remainder is the rule). A direction that varies in SPACE reads as the mean
    (run 1080); one that swings in TIME, the same at every cell, does not, as built.
P2. Held in form: two parts at the same rate give a cross term proportional to the cosine of their phase
    difference (with it: 4e-3, the same remainder as above; without: 2.9e-2, 2.2e-2, 3.8e-3, 2.5e-2 at
    phases 0, 1/8, 1/4, 1/2 turn). A quarter turn apart they do not mix.
P3. Shorter periods are worse (2.5e-2 at 16, 8, 4), as said; no clean 1/period^2.

## Results, part 2 (local1097.py)
Q1. Held: for one mass Laplacian(U^2 (delta - n n^T)/4) = d_aU d_bU: remainder over |slope|^2 median 1e-3,
    nine tenths of cells below 4e-3 (the differences' own error). So for ONE body the count is, at each
    cell, one direction along the slope with size U, plus a part alike in all directions. Exact by hand.
Q2. Two masses: the local form leaves a remainder of median 0.10 of |slope|^2, nine tenths of cells below
    0.23. My guess "small near each mass" FAILED: 0.37 at 8 to 11 from either mass. Between the masses the
    slope vanishes and its direction jumps, so the local form has no meaning there.

## What it means
- One body: nothing to sum, nothing to arrange. Direction = the slope's, size = U. The 1/distance snag is
  gone for one body.
- Two bodies: the local form misses a tenth to a third of the count, and breaks where the slope vanishes.
  That missing part is the pair's own.
- Windings in time do keep two parts apart when a quarter turn out of step, but the body does not read a
  swinging direction as cleanly as a direction varying in space.
