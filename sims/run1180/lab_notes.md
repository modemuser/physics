# Run 1180: matter pours its record onto the links

Question. With link amounts scattering at each cell (run 1179, adopted), let one matter cell pour
its whole record S(t) = w t onto its eight leaving links every tick, S(t)/8 on each. Read the field
as F(t, x) = P(t, x) + S(t) delta(x = c)/2. Does F obey the dynamic paper's rule with a steady source,
and does it settle behind the front to the static paper's field G = avg G + (w/2) delta?

## Set-up (what is implemented)
Box n^3, n = 48, periodic (np.roll), all integer points; matter at c = (24, 24, 24); w = 0.01.
Links and indices exactly as run 1179: S = itertools.product((-1, 1), repeat=3), reverse of link i
is 7 - i; f[d][x] = amount that has just arrived at x along d (from x - d).
tick(f) is run 1179's: P = sum_d f[d]; g[e] = P/4 - f[7-e]; f_next[e] = roll(g[e], e).
One step, for t = 0, 1, ..., 40:
    f(t+1) = tick(f(t)) + pour(S(t)),   pour(S): add S/8 to f[e][c + e] for each of the 8 links e,
i.e. the poured amount sits on the link from c to c + e as "just arrived" at c + e at tick t+1;
f(0) = 0, S(t) = w t (so S(0) = 0 and f(1) = 0). P(t) = sum_d f(t)[d], F(t) = P(t) + S(t) delta_c / 2.

Hand check of one tick (the script compares the whole arrays):
 f(2): only f[e][c+e] = S(1)/8 = w/8, all eight e; everything else 0.
 f(3): at each c+e, P = w/8, g[-e][c+e] = w/32 - w/8 = -3w/32 goes to c: f[-e][c] = -3w/32 (8 links,
 P(3, c) = -3w/4); g[e'][c+e] = w/32 for e' != -e goes to c+e+e'; plus the pour S(2)/8 = w/4 on f[e][c+e].
 So F(3, c) = -3w/4 + S(3)/2 = 0.75 w.

## By hand
Rule for P with the pour. As in run 1179, P(x,t+1) = 2 avg P(t)(x) - sum_e f[-e](x-e,t) + pour at x.
Pour at x: S(t)/8 if x is a neighbour of c, i.e. S(t) avg delta_c (x).
f[-e](x-e,t) = g[-e](x,t-1) + (S(t-1)/8 if x = c); summed over e: P(x,t-1) + S(t-1) delta_c.
So  P(t+1) + P(t-1) - 2 avg P(t) = S(t) avg delta_c - S(t-1) delta_c      (t >= 1).
Add the half record, F = P + S delta_c/2:
    F(t+1) + F(t-1) - 2 avg F(t) = delta_c [S(t+1) + S(t-1)]/2 - S(t-1) delta_c = delta_c (S(t+1) - S(t-1))/2 = w delta_c.
Exactly the rule in time with the steady source w, for t >= 1, at every cell (the periodic box does
not spoil a local identity). Without the half record the residual is -w(t-1) at c and +w t/8 at each
of its eight neighbours, 0 elsewhere.

Parity: CORRECTION to the task's hand statement. A pour at tick t lands on the odd cells
(all three coordinates odd) at tick t+1. Pours at even t land where cell parity = tick parity
(call it half A), pours at odd t land where cell parity != tick parity (half B). Both halves are
filled, so F on a cell is NOT zero every second tick: it holds two interleaved solutions, each fed
by the source every second tick (A at even ticks at c, B at odd ticks at c). The cells with mixed
parity (not x = y = z mod 2) stay zero for ever. In each half the same steady state follows:
on even ticks at even cells F_e = avg F_o + (w/2) delta, on odd ticks at odd cells F_o = avg F_e;
with G = F_e on even cells, F_o on odd cells this is G = avg G + (w/2) delta on the cells
x = y = z (mod 2). So the static field to compare with is ONE G on both interleaved halves, and both
A and B should approach it. Read-out: even cells at even ticks (A) and even cells at odd ticks (B).

Static reference. A hop (+-1, +-1, +-1) with independent signs is three independent 1-D walks, so the
chance to be at x after t ticks is q_t(x1) q_t(x2) q_t(x3), q_t the binomial chance. Hence
G(x) = (w/2) sum_t q_t(x1) q_t(x2) q_t(x3), computed exactly to t = 20000 (no box needed), plus the
tail 8/((2 pi)^{3/2} sqrt(T)) per unit (about 3.6e-3 at T = 20000, a 0.3% correction at c).
At c the sum is Watson's body-centred integral 1.3932039: G(c) = 0.0069660. Far form: G ~ w/(pi r).

Ringing. Waves obey cos(om) = cos kx cos ky cos kz. The group velocity vanishes on whole lines where
two of the cosines are zero (om = pi/2): a point source rings with period 4 ticks, decaying slowly
(about log t / t). Ticks 30 and 34 are one period apart, so they see the ringing in the same phase;
the average of two successive even ticks (32, 34) cancels it to first order. The ringing does not fall
off with distance along the axis as fast as G ~ 1/r, so relative to G it grows with m.
Early ticks at c (by hand): half A: F(2) = w, F(4) = w/2, F(6) = 0.84375 w; half B: F(1) = w/2,
F(3) = 0.75 w. Deviation from 0.697 w about 0.6 w / t, so at t = 30 about 0.02 w.
At (2m, 0, 0), static G about 0.16 w (m=1) down to 0.032 w (m=5): the ringing is about 12% (m=1)
to 60% (m=5) of G, and between ticks 30 and 34 the envelope drops by about 10%.

Links. phi(t) = f[e](x+e, t) (the link x -> x+e, outward), beta(t) = f[-e](x, t) (the same link turned
round). From the scatter: beta(t+1) = P(x+e, t)/4 - phi(t)  (exact), and
phi(t) - phi(t-2) = (P(x, t-1) - P(x+e, t-2))/4. Once P stands still: phi grows by (G(x) - G(x+e))/4
every two ticks, beta by minus that, and phi(t) + beta(t+1) = P(x+e,t)/4 stands still.

Totals. tick keeps sum P; the pour adds S(t) at step t. sum_x P(t) = w (0 + 1 + ... + (t-1)) = w t(t-1)/2,
and sum_x F(t) = w t(t-1)/2 + w t/2 = w t^2/2: the field total grows as the square of the time exactly.

## Predictions (written before the run)
 R1  F(t+1) + F(t-1) - 2 avg F(t) - w delta_c = 0, max |.| over ALL cells < 1e-12, every t = 1..39.
     Without the half record (P instead of F): residual -w(t-1) at c, +w t/8 at each of the eight
     neighbours, 0 elsewhere, to 1e-12 (at t = 39: -0.38 and +0.04875).
 R2  |F(34) - F(30)| / |F(30)| at (2m,0,0), m = 1..5 (half A): below 2% for m = 1, 2; I expect the 2%
     to FAIL for the larger m (estimate about 0.1 x ringing/G: 1.5% (m=1) up to about 6-8% (m=5)).
     So R2 as stated (all m below 2%) predicted FAILED for m >= 3 or 4. Also measured, not a test:
     |F(32) - F(30)|/G, expected much larger (period-4 ringing, sign alternating with m).
 R3  (F(32) + F(34))/2 at (2m,0,0), m = 2..5, half A, equals the exact lattice G within 10% (HELD
     expected; residual mostly envelope change, about 3% at m = 5). Same for half B, ticks (31+33)/2
     at even cells: within 10%. Far-form numbers for orientation: G = w/(pi 2m) = 7.96e-4, 5.31e-4,
     3.98e-4, 3.18e-4 (the exact lattice G is computed in the run, few % from these at m = 2).
     Without averaging (tick 32 alone) I expect failures of 10% at m >= 4.
 R4  Two links: L1 inner c+(3,3,3) -> outer c+(4,4,4); L2 inner c+(4,0,0) -> outer c+(5,1,1);
     e = (1,1,1) (index 7), turned round index 0. Step per two ticks, (phi(40) - phi(20))/10, equals
     (G(inner) - G(outer))/4 within 10%; beta's step equals minus that within 10%; far form
     3.83e-5 (L1) and 4.58e-5 (L2). phi(t) + beta(t+1) - P(x+e,t)/4 = 0 to 1e-12 (exact) and
     phi(t) + beta(t+1) changes by less than 5% of |phi| over ticks 20..40 (stands still) while phi
     itself changes by about 10 steps.
 R5  sum_x P(t) = w t(t-1)/2 and sum_x F(t) = w t^2/2, relative error < 1e-10 for t = 2..40 (all cells).
 R6  Largest |F| over all cells and ticks 0..40 is exactly w = 0.0100, at c, tick 2 (F(2,c) = S(2)/2,
     nothing has come back yet). After tick 3 F(c) rings round 0.697 w = 0.00697 with shrinking swings,
     max over ticks 5..40 between 0.6 w and 0.9 w. Shares (1 -+ F)/2 stay in [0,1] while |F| <= 1:
     with this set-up the first peak F(2,c) = w is the largest, so w > 1 pushes a share out of range at
     tick 2; the settled value alone would allow w up to 1/0.697 = 1.436.

Control (code check, not a prediction): the same run in a box of 80 must agree with the box of 48 on
every cell and tick read in R2 to R4 (max difference < 1e-15), confirming those reads are clean.

By construction: R1, R5, and the exact link identity in R4 (algebra above); the run checks code and
indices. Measured: R2, R3, the R4 slopes, R6's later values.

## Results (log.txt; one run of the set-up, no change to it)
Hand check of one tick: f(1) = 0; f(2) and f(3) equal the hand pictures exactly (difference 0);
P(3,c) = -0.0075 = -3w/4, F(3,c) = 0.0075 = 0.75 w.
 R1  HELD. F: max residual over all cells, t = 1..40: 5.4e-17. Without the half record the residual
     is exactly -w(t-1) at c and +w t/8 at the eight neighbours (difference 1.1e-16); t = 39:
     -0.380000 and +0.048750, elsewhere 1.7e-18.
 R2  FAILED as the task stated it (all m below 2%), as predicted; my own finer split also partly wrong.
     |F(34) - F(30)|/|F(30)| at (2m,0,0): m=1 2.10%, m=2 1.96%, m=3 5.20%, m=4 2.52%, m=5 8.91%.
     (Predicted: below 2% for m = 1, 2 (m = 1 missed by 0.1%), rising to about 6-8% at m = 5 (8.9%);
     the rise is not steady in m.) The period-4 ringing is large: |F(32) - F(30)|/G = 37%, 58%, 76%,
     92%, 106% for m = 1..5, sign alternating with m as predicted (F32 > F30 for odd m).
 R3  HELD. Two successive even ticks averaged, (F(32)+F(34))/2, against the exact lattice G:
     m = 2..5: -0.6%, +0.8%, -0.9%, +1.0% (m = 1: +0.4%). Half B, (F(31)+F(33))/2 at the same even
     cells: +0.0%, -0.0%, +0.0%, -0.1% (m = 1: -0.0%). Tick 32 alone: off by 18% to 52% at every m
     (predicted 10% failures only from m = 4; they start at m = 1). Exact G(c) = 0.0069660 =
     Watson's 1.3932039 x w/2; G(2m,0,0) = 1.4545e-3, 7.740e-4, 5.236e-4, 3.949e-4, 3.168e-4
     (far form w/(pi r) 9% high at m = 1, 0.5% at m = 5). At c, mean of F over ticks 37..40 = 0.00697.
 R4  HELD. Step per two ticks over ticks 20..40, against (G(in) - G(out))/4:
     L1 (3,3,3)->(4,4,4): predicted 3.977e-5; phi +4.084e-5 (+2.7%), beta -3.985e-5 (+0.2%).
     L2 (4,0,0)->(5,1,1): predicted 4.225e-5; phi +4.209e-5 (-0.4%), beta -4.130e-5 (-2.2%).
     Exact identity phi(t) + beta(t+1) = P(out,t)/4: 5.4e-20. That sum moves by 2.3% (L1) and 3.3% (L2)
     of |phi(40)| over ticks 20..40 (below 5%), while phi roughly doubles (L1 4.44e-4 -> 8.52e-4).
     Extra read, not a prediction: over the odd ticks 21..39 (9 two-tick steps, not whole periods of 4)
     the ringing does not cancel: L2 phi +19%, L1 beta +6.9%.
 R5  HELD. sum P(t) = w t(t-1)/2 and sum F(t) = w t^2/2 to 2.2e-16 relative, t = 2..41
     (sum P(40) = 7.8, sum F(40) = 8.0).
 R6  HELD. Largest |F| over all cells, ticks 0..40: 0.010000 = w, at c, tick 2. Over ticks 5..40 the
     largest is 0.008437 = 0.84375 w (tick 6, as computed by hand); at c over ticks 5..40 F stays
     in [0.00578, 0.00844], swinging round 0.00697. So w > 1 pushes a share out at tick 2.
 Control (code check). Box 80 against box 48: on every link of the cells and ticks actually read
     (R2, R3 ticks 30..34; R4 ticks 20..41) the difference is 0.0. The first script line printed 4.1e-5
     because it also covered ticks not read: (10,0,0) differs from tick 39 = 49 - 10, (8,0,0) from tick 41,
     exactly when the wrapped signal can arrive. I added the per-cell first-difference line and the
     line for the ticks actually read, and ran the whole script again (same numbers otherwise).

## Limits
- By construction: R1 (the rule with source w, and the residual without the half record), R5, the
  link identity in R4, the hand tick and R6's peak F(2,c) = w. The run checks code and indices.
  Measured: R2, R3, the R4 slopes, R6's later values. Only one w, one box, 40 ticks.
- The field is NOT the static field at any single tick near the source: the period-4 ringing from
  the lines of zero group velocity (two of cos kx, cos ky, cos kz zero) is 37% to 106% of G at
  r = 2..10 around tick 30, alternating with tick and with m. Only an average over a period (two
  successive same-half ticks, or both halves) gives G, here to 1%. Whether the ringing dies fully
  was not followed past tick 40.
- The half record S/2 at the matter cell is a reading put in by hand to make the rule hold; P alone
  does not obey it (R1). The link amounts grow without bound (R4), and P at the matter cell runs to
  -w t/2 (since F(c) settles while S grows). Nothing here says what the record or those growing
  amounts are physically.
- The two halves A and B each carry the source only every second tick; their being equal at rest
  is shown (R3, B within 0.1%), not argued from a rule.
