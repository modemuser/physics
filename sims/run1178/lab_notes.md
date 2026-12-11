# Run 1178: things that never turn back, and a shaking charge under the rule in time

Two parts. Part 1 is BOTTOM (things hopping on the eight links, nothing else). Part 2 is RULE
(the dynamic paper's rule in time, U(t+1) + U(t-1) = 2 avg U(t) + 2 s(t), one field per table).

## Part 1, BOTTOM: set-up
Eight links d = (+-1, +-1, +-1), |d|^2 = 3. Plain hop: each tick any of the eight, evenly.
Never turning back: the first tick any of the eight, after that any of the seven other than the
reverse of the link just used, evenly. 200000 things, 400 ticks, each way; numpy generator seeded 1178.
For comparison a line: two links +-1, never turning back.

## Part 1: by hand, before the run
Plain hop. Steps are independent with mean 0 and mean square 3, so <R^2(t)> = 3t exactly in expectation.

Never turning back. Given the last link d, the next link d' is one of the seven others. The sum
of all eight links is 0, so the sum of the seven allowed ones is 0 - (-d) = d, and the mean of d'
is d/7. Hence <d'.d> = 3/7 = (1/7)|d|^2. The rule is linear in d, so going j ticks on, the mean
of the link is d/7^j and <d_s . d_(s+j)> = 3 a^j with a = 1/7. Then
  <R^2(t)> = sum over s, s' of <d_s . d_s'> = 3t + 6 sum_(j=1)^(t-1) (t-j) a^j
           = 3t (1+a)/(1-a) - 6a (1 - a^t)/(1-a)^2
           = 4t - (7/6)(1 - 7^-t)        exactly, for every t >= 1.
Checks: t = 1 gives 3, t = 2 gives 6 + 6/7 = 6.857 (two links: 3 + 3 + 2(3/7)). For large t the
growth is 3t (1 + 1/7)/(1 - 1/7) = 4t. At t = 400: <R^2>/t = 3.99708.
Statistical error: for a Gaussian in three dimensions the spread of R^2 is sqrt(2/3) <R^2>, so the
mean over 200000 things carries 0.18% relative error; the 1% tolerances are 5 such errors.

Shape. Each link has <d_i d_k> = delta_ik, and the correlations carry the same factor along each
axis, so the spread is the same along x, y, z: for large t the position is Gaussian with
mean square 4t/3 per axis. The mean distance of such a Gaussian is sqrt(8 <R^2>/(3 pi)) =
sqrt(8 x 1598.83/(3 pi)) = 36.84 cells. The front (all 400 links the same) is at 400 sqrt 3 = 692.8.
To be within one cell of the front (|R| >= 691.8) a thing needs nearly all of its 400 links equal,
chance of order 7^-399: none will be seen.

Line, never turning back: after the first tick there is only one allowed link, the one just used.
Every thing goes one cell a tick and never turns: R = +-t, R^2 = t^2 exactly. This is the wave.

Count rule (the companion Lean file). Let f_d(x, t) be the share at cell x at tick t that arrived
along d (came from x - d). What arrived along d' leaves along any d with d != -d', evenly; so what
arrives at x along d at t+1 left x - d along d, having arrived there along any d' != -d:
  f_d(x, t+1) = (1/7) [p(x - d, t) - f_(-d)(x - d, t)],   p = sum_d f_d.
Summing over d: p(x, t+1) = (8/7) avg p(t)(x) - (1/7) sum_d f_(-d)(x - d, t). The last sum is
everything that arrived at the neighbours from x at tick t, which is everything that was at x at
t-1 (everything hops): it is p(x, t-1). So p(t+1) = (8/7) avg p(t) - (1/7) p(t-1) for t >= 1,
exactly, with no randomness (the counts are the expectations).
At t = 0 -> 1 the rule has no p(-1). The start emits evenly on all eight links, so p(1) = avg p(0);
if one sets p(-1) = 0 the residual p(1) - (8/7) avg p(0) is -(1/7) avg p(0) = -1/56 = -0.017857
at each of the eight neighbours of the start, 0 elsewhere.
Done on a 24^3 periodic box on ALL integer points (np.roll); a thing started at the origin only
visits points whose three coordinates have the parity of t, so this is the same as the one-parity
lattice. 30 ticks; the front wraps round the periodic box after 12 ticks, which does not matter
for an exact local rule.

## Part 1: predictions
 L1  plain hop: <R^2>/t at t = 400 = 3.000 within 1%.
 L2  never turning back: <R^2>/t at t = 400 = 3.997 (exact formula; -> 4 for large t) within 1%;
     informative: the measured curve follows 4t - (7/6)(1 - 7^-t) within 1% at every t >= 10.
 L3  never turning back spreads: mean distance at t = 400 = 36.84 within 3%, against a front at 692.8;
     no thing within one cell of the front (share below 1e-6; with 200000 things "none seen").
 L4  line, never turning back: <R^2> = t^2 exactly (every thing exactly t from its start) at every t.
 L5  count rule residual |p(t+1) - (8/7) avg p(t) + (1/7) p(t-1)| below 1e-12 at every cell for
     every t = 1..29 (in fact rounding, ~1e-17); at t = 0 with p(-1) = 0 it is -1/56 at the eight
     neighbours of the start. Total share stays 1 to rounding.

## Part 2, RULE: set-up
Lattice as run 1177 but n = 48: cells are the points with all three coordinates of one parity,
centre c = 24, the cube's edge (cells with max |x_i - c| >= 22) held at U = 0. Two tables, one
field each, U+ and U-, each obeying on its own
   U(t+1) + U(t-1) = 2 avg U(t) + 2 s(t) [at the centre cell only],
   s+(t) = s0 (1 + eps sin(Omega t)), s-(t) = s0 (1 - eps sin(Omega t)),
   s0 = 0.01, eps = 0.5, Omega = 2 pi/16.
A third field Us is run the same way with the steady source s0.
Start: U = 0 at t = 0 and t = 1 for all fields; the source acts from t = 1 on (it first shows at t = 2).
The steady part therefore builds up behind an outgoing front; I do not settle it first.
60 ticks.

Edge timing (correction to the task's wording): a front leaving at t = 1 meets the held edge at
22 cells along an axis at t ~ 23 and the reflection is back at r = 14 by t ~ 31, at r = 6 by t ~ 39.
So 60 ticks is NOT free of reflections at the read-out cells. All Part-2 read-outs below are taken
before the reflection arrives: the first maximum at r = 14 comes at t ~ 18, well before 31. L6 is
exact at every tick regardless.

## Part 2: by hand, before the run
Linearity: the rule is linear and the two tables' sources add to 2 s0 at every tick. So
U+ + U- obeys the rule with source 2 s0 and the same start, and equals 2 Us exactly; the shaking
enters only U+ - U-. This is by construction, not a measurement.
The difference D = U+ - U- obeys the rule with source 2 (s+ - s-) = 4 s0 eps sin(Omega t), starting at 0.
Continuum: avg f - f = (1/16) sum_d (d.grad)^2 f = (1/2) laplacian f, so 2(avg - 1) = laplacian and
the rule is the wave equation d^2 D/dt^2 = laplacian D + 2 s(t) delta_cell. One cell has volume 4
(two cells per 2x2x2 cube), so delta_cell ~ 4 delta^3 and D = 2 (s+ - s-)(t - r)/(pi r)
= (4 s0 eps/pi) sin(Omega (t - r))/r. (The static case gives 2 s0/(pi r), run 1177's 2/(pi r) shape.)
So amplitude x r = 4 s0 eps/pi = 0.006366, the first maximum at t ~ r + 4.
Waves of the rule obey cos w = cos kx cos ky cos kz. Along the x axis cos w = cos kx: w = k,
phase and group speed exactly one cell a tick for every w. Along the body diagonal,
k = kappa (1,1,1)/sqrt 3: cos Omega = cos^3(kappa/sqrt 3). For Omega = 2 pi/16 = 0.392699:
kappa/sqrt 3 = 0.228735, kappa = 0.396181, phase speed Omega/kappa = 0.99121; group speed
dw/dkappa = sqrt 3 cos^2(kappa/sqrt3) sin(kappa/sqrt3)/sin Omega = 0.97350. The lattice is
different from the continuum only at fourth order in k, so at this Omega the diagonal is less than
3% slower; 1/r falls in the same way off the axis.
Reading the arrival: for a cell at distance r, take the largest D in the ticks r+1 .. r+10 (in the
continuum the first maximum at r+4 is inside, the first minimum at r+12 outside) and place it with
a parabola through that tick and its two neighbours.

## Part 2: predictions
 L6  max |U+ + U- - 2 Us| over all cells and all 60 ticks below 1e-12. By construction (linearity).
 L7  along the x axis, first maximum of D at r = 6, 10, 14: arrival times differ by 4 ticks each
     (r6 -> r10, r10 -> r14), within 1 tick. Informative: absolute times r + 4 within 1.5 ticks.
 L8  amplitude x r of that first maximum at r = 6, 10, 14 equal within 15% (max/min - 1 < 0.15);
     informative: each within 15% of 4 s0 eps/pi = 0.006366.
     Body diagonal, cells c + m(1,1,1), m = 4 and 8 (r = 6.93, 13.86): measured speed
     (difference of r)/(difference of arrival times) = 0.991 (the phase speed asked for) within 5%.
     Honest note: 5% also covers the group speed 0.974 and the axis speed 1.000, so this test
     cannot tell those apart; I report the number. Informative: amplitude x r on the diagonal
     within 15% of the axis value.

## Results
One run, 6 s, log.txt. No bugs fixed; nothing re-run.
 L1  HELD. Plain hop <R^2>/t at t = 400 = 2.9986 (3.000 within 1%).
 L2  HELD. Never turning back <R^2>/t at t = 400 = 4.0079 (exact formula 3.9971, 0.27% off; within 1% of 4).
     The curve follows 4t - (7/6)(1 - 7^-t) within 0.27% at every t >= 10; t = 1, 2 give 3.0000, 6.8654 (3, 6.857).
 L3  HELD. Mean distance 36.90 (36.84 predicted, +0.17%); the farthest of 200000 things is 123.8 cells
     out, against a front at 692.8; none within one cell of the front. Mean squares per axis 534.0,
     535.5, 533.6 (533.0): the spread is the same along the three axes.
 L4  HELD. On the line <R^2> = t^2 with zero deviation at every t; every thing is exactly 400 out at t = 400.
 L5  HELD. Count-rule residual at most 1.4e-17 over all cells, t = 1..29. At t = 0 with p(-1) = 0 the
     residual is -0.017857 = -1/56 at exactly the eight neighbours of the start, as predicted.
     Total share 1 to 2e-16.
 L6  HELD, by construction. max |U+ + U- - 2 Us| = 1.0e-17 over all cells and ticks. Linearity: the
     two sources add to 2 s0 at every tick, so the sum cannot see the shaking.
 L7  HELD. First maximum of D = U+ - U- on the x axis at t = 9.23, 13.21, 17.20 for r = 6, 10, 14:
     differences 3.97 and 3.99 (4 +- 1). The front itself arrives at t = r + 2 (source at t = 1,
     first seen at the centre at t = 2): exactly one cell a tick along the axis.
     Informative: absolute times r + 3.2, not r + 4 (within the 1.5 allowed).
 L8  axis: HELD. Amplitude x r = 0.00843, 0.00868, 0.00880 at r = 6, 10, 14: max/min - 1 = 4.4% (15% allowed).
     Informative, FAILED: these are 1.32 to 1.38 of the continuum 4 s0 eps/pi = 0.006366, not within 15%.
     The first maximum is a sharp spike right behind the front (D x r at r = 6, ticks 8..13:
     0.0045, 0.0083, 0.0069, 0.0045, 0.0049, 0.0045), not the smooth crest of sin(Omega(t - r)); the
     later crests on the axis are 0.0073 to 0.0080 (about 1.15 to 1.25 of the continuum value).
     The signal zigzags tick by tick: the rule splits into two halves (even cells at even ticks with
     odd cells at odd ticks, and the other half), both fed by the one source.
     body diagonal: FAILED. First maxima at t = 11.02, 14.81, 18.54 for m = 4, 6, 8 (r = 6.93, 10.39,
     13.86); speed m 4 -> 8 = 0.921, against the phase speed 0.991 (5% band 0.942 .. 1.041): 7.0% slow.
     It is also below the group speed 0.974. The read-out (first maximum) is set by the spike behind
     the front, which carries high k where the lattice's diagonal is much slower than at Omega; it does
     not measure the speed of the Omega wave. I do not re-run with another read-out (one round).
     Informative, FAILED: amplitude x r on the diagonal 0.00738, 0.00725, 0.00702 = 0.85, 0.84, 0.81
     of the axis mean (15% allowed), and falling with r, where on the axis it rises slightly.
Side reading: Us x r at t = 60 on the axis is 0.0022, 0.0050, -0.0024 (static 2 s0/pi = 0.0064):
by t = 60 the reflection from the held edge is in the read-out region, as said in the set-up; the
task's "60 ticks before anything reflected returns" was not true for r = 6..14 (reflection back at
r = 14 by t ~ 31). All L7/L8 read-outs are at t <= 19, before it.

What is by construction and what is measured: L4, L5 and L6 are exact by construction (one link
left on the line; the count rule is algebra on link shares; linearity). L1 to L3 test the by-hand
derivation against random things (statistical). L7, L8 are real measurements of the rule's waves.

## Limits
 - Part 1 is things hopping on links, nothing else; it shows that never turning back alone does not
   make a wave in three dimensions (it spreads as 4t), while on a line it does (t^2).
 - The count rule p(t+1) = (8/7) avg p(t) - (1/7) p(t-1) is not the rule in time
   U(t+1) + U(t-1) = 2 avg U(t) + 2 s: the weights are 8/7 and 1/7, not 2 and 1. This run does not
   connect them.
 - Part 2: one box n = 48 with the edge held at 22 cells; reflections limit clean read-outs to
   t < ~31 at r = 14; one Omega; source switched on abruptly at t = 1; read-out by first maximum,
   which on this lattice is dominated by the spike behind the front, not by the Omega crest.
 - The steady field was built up from zero, not settled; it is not settled by t = 60 at r >= 6.
