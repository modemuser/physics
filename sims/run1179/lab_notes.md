# Run 1179: a scattering rule on the links gives the rule in time

Question. Is the dynamic paper's rule in time, U(t+1) + U(t-1) = 2 avg U(t), what the cell amounts
do under one plain rule on the eight links? Here: by hand first, then one run.

## Set-up
Periodic box n^3, n = 24, all integer points; eight links d = (+-1, +-1, +-1). In the code the links
are itertools.product((-1, 1), repeat=3), so the reverse of link i is link 7 - i (as in run 1178).
State f[d][x] = the amount that has just arrived at x along d (it came from x - d).
One tick:
  scatter  P(x) = sum_d f[d][x];   g[e][x] = (1/4) P(x) - f[-e][x]   (sent on from x along e)
  travel   f_next[e][x + e] = g[e][x]     (np.roll(g[e], e) moves the value at x to x + e).
The part that arrived along d came from x - d; turned round it leaves x along -d. So the link back
for a part f[d] is direction -d, and the outgoing amount along e loses f[-e]. Amounts are signed
real numbers (they can go negative), so they are not counts of things that hop.

Index check (run first, before the predictions are tested): one amount 1 on f[d0][x0]. After one
tick: P(x0) = 1, g[e][x0] = 1/4 for e != -d0 and 1/4 - 1 = -3/4 for e = -d0; so f[e][x0 + e] = 1/4
on the seven links onward and f[-d0][x0 - d0] = -3/4 on the link back; nothing else. The script
compares the whole array with this picture (max difference must be 0).

## By hand (these are the algebra of the rule)
Per cell the scatter is the 8x8 matrix M = J/4 - R (J all ones, R the reversal d -> -d).
JR = RJ = J and J^2 = 8J, so M^T M = M^2 = J^2/16 - J/2 + I = I: M is symmetric, orthogonal, and
its own inverse. Travel T only moves amounts. Hence:
 - the total sum_x P is kept (column sums of M: 8/4 - 1 = 1);
 - the sum of squares over all links is kept (M orthogonal, T a permutation).
Rule in time. P(x,t+1) = sum_e g[e](x-e,t) = (1/4) sum_e P(x-e,t) - sum_e f[-e](x-e,t)
 = 2 avg P(t)(x) - sum_e f[-e](x-e,t). The amount f[-e] at x-e at tick t arrived from x, i.e. it is
g[-e](x,t-1) = P(x,t-1)/4 - f[e](x,t-1); summed over e this is 2P - P = P(x,t-1). So
 P(t+1) + P(t-1) = 2 avg P(t)   exactly, for every t >= 1, every cell, any start.
At t = 0 there is no P(-1). With P(-1) = 0 the residual P(1) - 2 avg P(0) is
-sum_e f[-e](x-e,0) (the amounts at the neighbours of x that came from x): for a random start a sum
of eight standard normals at each cell (spread sqrt 8 = 2.83, largest |.| over 13824 cells about 11);
for the single link f[d0][x0] = 1 it is -1 at the one cell x0 - d0 and 0 elsewhere. Taking
P(-1)(x) = sum_d f[d][x+d] (what one tick run backwards gives) makes t = 0 exact too.

Turning round. The amount on the link from x - d to x, going to x, put on the same link going to
x - d: f'[-d][x - d] = f[d][x]; in code f'[7-i] = np.roll(f[i], -S[i]). As maps: K = R T^-1.
K^2 = I, and K (T S) K = R T^-1 T S R T^-1 = S T^-1 = (T S)^-1 (S = S^-1, RSR = S, R T^-1 R = T).
So 100 ticks, turn round, 100 ticks, turn round gives back the start exactly (rounding only).
(Turning round in place, f'[-d][x] = f[d][x], would NOT do it: it gives T^-1 S, not S T^-1.)

Ring, q = 2 links (+1, -1): g[e] = (2/2) P - f[-e] = f[e]: every amount goes straight on.

Signs (S5). g = P/4 - x = (others)/4 - (3/4) x, with x the amount that came along the link back.
Correction to the task's hand estimate: P ~ 8 is typical, but the first tick CAN give a negative
link: it needs x > (sum of the seven others)/3. With amounts uniform on [0.5, 1.5]: write
x = 0.5 + u, others = 3.5 + Y, Y the sum of seven uniforms on [0,1]; need Y < 3u - 2, so
P = (1/3) int_0^1 Y7-cdf(v) dv = (1/3)(1/8)(1/7!) = 1/120960 = 8.27e-6 per link.
With 8 x 13824 = 110592 links: expected 0.91 negative links at tick 1 (chance of at least one 0.60).
Later. The level 1 on every link is kept (g = 2 - 1 = 1). The deviation (mean 0, rms
sqrt(1/12) = 0.289) keeps its sum of squares, so its rms stays 0.289 and it does not grow; but each
link becomes a sum over many starting links, so the deviation turns roughly Gaussian with spread
0.289, and its tails go past -1 (3.46 spreads; one-sided chance 2.7e-4, about 30 of 110592 links
at a tick). So negatives appear within the first few ticks and stay present.

## Predictions (written before the run)
 S1  P(t+1) + P(t-1) - 2 avg P(t): max |.| over all cells < 1e-12 for every t = 1..199, random start
     (standard normal on all links, numpy default_rng(1179)) and single-link start.
     t = 0 with P(-1) = 0: random start max |.| between 7 and 15 (about 11); single link: -1 at
     exactly one cell (x0 - d0), 0 elsewhere. With P(-1) from one tick backwards: < 1e-12.
 S2  over 200 ticks, random start: |sum P - sum P(0)|
     < 1e-9 (sum of 13824 cells of size ~3, rounding ~1e-12 per step); |sum f^2 / sum f^2(0) - 1| < 1e-12.
 S3  forward 100, turn round (K above), forward 100, turn round: max |f - f(0)| < 1e-10.
 S4  ring of 64, two links, bump exp(-(x-32)^2/18) on the right-going links (left-going 0); after
     t = 1..128 ticks the right-going links equal the bump moved t cells (np.roll), left-going stay 0:
     max difference < 1e-14 (it is f[e] = (f[e] + f[-e]) - f[-e], a rounding of one ulp at most).
 S5  positive start uniform [0.5, 1.5] (rng 1179, after S1's draw): number of negative links at
     tick 1 in {0, 1, 2, 3} (expected 0.91); first negative at tick 1, 2 or 3; smallest link
     amount over 200 ticks between -0.8 and -0.1 (Gaussian tail of spread 0.289 over many ticks);
     rms of (f - 1) stays at its start value (about 0.2887) to 1e-12 relative (a check of S2, not new).
 S6  1 + 0.01 normal: YES, all positive for 200 ticks. Reason: linear, the deviation keeps its sum
     of squares so its rms stays 0.01, and a link going negative needs a deviation of 100 spreads.
     (Not a proof: the sum of squares alone allows one link up to 0.01 sqrt(110592) = 3.3.)
     Smallest link amount over 200 ticks above 0.9 (expected about 0.94-0.96).
     The cell deviation P - 8 obeys the rule in time to 1e-12 for t >= 1 (S1 for a linear rule
     with the level 8 kept: 8 + 8 = 2 x 8).
 S7  start P(0) = 1 at the centre c = (12,12,12), f[d][c] = 1/8 for all d, so g[e][c] = 1/4 - 1/8
     = 1/8 on each leaving link. First tick with |P| > 1e-12 at c + (2m,0,0): 2m for m = 2, 4, 6;
     at c + (m,m,m): m for m = 2, 4, 6. Before that P is exactly 0 there (nothing has arrived).
     At first arrival the value is the sum over paths that never turn back, all positive:
     (m,m,m): (1/8)(1/4)^(m-1) = 3.125e-2, 1.953e-3, 1.221e-4 (straight runs only, an exact number);
     (2m,0,0): (1/8)(1/4)^(2m-1) C(2m,m)^2 = 7.031e-2, 3.738e-2, 2.544e-2 (box 24: at m = 6 the point is
     also reached round the box, 12 = -12 mod 24, so that value is doubled: 5.088e-2).
     Match to 1e-12.

What is construction and what is measurement: S1 (t >= 1), S2, S3, S4 are the algebra above; the run
only checks the code and the indices. S5 and S6 (the signs) and the values in S7 are measurements
of this set-up (S7's arrival ticks follow from the links being body diagonals).

## Results (log.txt; one run, no changes to the set-up)
Index check: one amount on one link, one tick: the whole array equals the hand picture exactly
(max difference 0); 1/4 on seven links onward, -0.750 on the link back, 8 links nonzero.
 S1  HELD. Random start: max residual t = 1..199 is 5.8e-15; single link 2.8e-16. t = 0 with
     P(-1) = 0: random max |.| 10.64 (predicted 7..15), every cell nonzero; single link -1 at exactly
     one cell, (6,8,10) = x0 - d0. With P(-1) from one tick backwards: 3.1e-15 and 0.
 S2  HELD. Sum P drift 1.8e-12 absolute over 200 ticks (sum P(0) = -491.2; relative 3.7e-15; the
     1e-12 of the task is met relatively, the absolute bound I wrote was 1e-9). Sum f^2: 1.1e-16 relative.
 S3  HELD. Forward 100, turn round, forward 100, turn round: max |f - f(0)| = 6.2e-15. Control:
     turning round in place does not return (max difference 2.35), as worked out by hand.
 S4  HELD. Ring 64, 128 ticks: right-going links equal the moved bump exactly, left-going stay 0:
     difference 0.0.
 S5  HELD on all four numbers. Negatives at tick 1: 0 (predicted 0..3, expected 0.91). First
     negative at tick 2 (15 links). Smallest link amount over 200 ticks -0.384, at tick 2
     (predicted -0.8 .. -0.1). Sum (f - 1)^2 kept to 2.2e-16.
     The hand picture behind it was partly wrong: the deviation does NOT turn Gaussian. At tick 200
     its kurtosis is 2.29 (Gaussian 3, uniform 1.8), and there are 3.7 negative links per tick on
     average over ticks 101..200, not about 30. Negatives come and go (ticks 1..10: 0, 15, 3, 0, 0,
     11, 0, 0, 4, 5); the deepest was early, at tick 2.
 S6  HELD. All links positive for 200 ticks; smallest 0.9486 (start 0.9559; predicted above 0.9,
     expected 0.94-0.96). P - 8 obeys the rule in time to 4.7e-15.
 S7  HELD. First ticks: axis (2m,0,0): 4, 8, 12; diagonal (m,m,m): 2, 4, 6, exactly as predicted,
     P exactly 0 before. Values at first arrival equal the never-turning-back path sums:
     7.031250e-2, 3.738403e-2, 5.088902e-2 (m = 6 doubled round the box); 3.125e-2, 1.953125e-3,
     1.220703e-4.

## Limits
- S1 (t >= 1), S2, S3, S4 and S7's arrival ticks hold by the algebra of the rule (M = J/4 - R is
  symmetric and orthogonal; the link back of f[d] is the one that came from the cell itself); the
  run checks the code and the indices, it does not discover them. S5, S6 and S7's values are
  measurements of this set-up only (box 24, these seeds, 200 ticks).
- The amounts are signed: from a positive start links go negative at tick 2 (S5). So the link
  amounts are not counts of things that hop; near a level (S6, deviation 1%) they stayed positive
  here, which is a measurement, not a bound (the kept sum of squares alone would allow 3.3).
- The rule in time holds for the cell sum P only; the eight link amounts each are not shown to
  obey it. t = 0 needs P(-1) defined (one tick backwards) to be exact.
- No source term s is included; this is the rule in time with g = 0.
