# Run 1181: the ringing round matter that pours its record

Question. Run 1180 found that with matter pouring its whole record S(t) = w t, the field
F = arrivals + half the record equals the static field G only when two ticks of the same half are
averaged; at a single tick it rings with a period of four ticks. Is the ringing "silent": a pattern
whose neighbours' mean is nothing, so each cell flips its own sign every two ticks and no cell is
told of it? How does it fade, where does it sit, what does it cost on the links?

## Set-up (what is implemented)
Exactly run 1180's step, pour and index conventions (record1180.py), only a larger box and more ticks:
n = 96 periodic (np.roll), matter at c = (48, 48, 48), w = 0.01, S(t) = w t,
f(t+1) = tick(f(t)) + pour(S(t)), F(t) = P(t) + S(t) delta_c / 2, ticks 0..95.
Memory: 8 link arrays of 96^3 doubles = 57 MB in all; F is kept at every tick (about 0.7 GB). Fine.
Clean reads (run 1180's rule, confirmed there): a cell at max-coordinate distance m from c is clean
up to tick n - m = 96 - m. The whole box is clean up to tick 48.
Exact static field G: G(x) = (w/2) sum_t q_t(x1) q_t(x2) q_t(x3) to t = 20000 plus the tail
8/((2 pi)^{3/2} sqrt(20000)), q_t the 1-D binomial chance (run 1180, matched Watson's number).
Words: "even cells" have all three coordinates (relative to c) even, "odd cells" all three odd; the
other cells stay zero for ever. Half A = even cells at even ticks and odd cells at odd ticks
(where all the pours at even ticks go); half B = the rest. Cells named below, like (2m,0,0), are
relative to c.

## By hand
Ringing obeys the free rule. R(t, x) = F(t, x) - G(x) on every cell of the two classes and every
tick. From F(t+1) + F(t-1) = 2 avg F(t) + w delta_c (run 1180, exact for t >= 1) and
G = avg G + (w/2) delta_c:   R(t+1) + R(t-1) = 2 avg R(t)   exactly, everywhere, t >= 1.
So the pair sum at one cell IS the neighbours' mean one tick between:
   R(t+2, x) + R(t, x) = 2 avg R(t+1)(x)                                         (*)
For an even cell x at even ticks (half A), avg R(t+1)(x) is the mean over its eight odd neighbours at
the odd tick t+1 (also half A). That is the quantity "that enters the rule" for x. Q1 and Q3 are
therefore the same fact read twice (by construction through (*)); what is measured is how small it is.

Which patterns ring. Waves: cos om = cos kx cos ky cos kz. Om does not move to first order (no
travel) at the points where all three sines vanish (om = 0 or pi: the approach to G and the A/B
difference, both isolated points, fading fast) and on whole LINES where two cosines vanish, e.g.
kx = +-pi/2, ky = +-pi/2, kz anything: om = pi/2, period four. Near such a line,
kx = pi/2 + a, ky = pi/2 + b: om ~ pi/2 - a b cos kz, a saddle; stationary phase over (a, b) gives
2 pi /(t |cos kz|), and the integral over kz is cut off near cos kz = 0 at about 1/t: a size of
about (log t)/t. My correction to the task's "about 1/t": I expect (log t)/t, i.e. a fitted power
p somewhat BELOW 1.
The source at c is symmetric under all reflections, so the four lines of one family add to
cos(pi x/2) cos(pi y/2) g(z, t), and the three families together give a pattern of the form
   R_ring(t, x) ~ cos(pi t/2 + phi) cos(pi x/2) cos(pi y/2) cos(pi z/2) [h(|x|) + h(|y|) + h(|z|)]
with h slowly falling (logarithmic, h(s) ~ log(t/(1+s))). Consequences:
 - it is zero on odd cells to leading order and lives on even cells; sign (-1)^((x+y+z)/2);
 - it is exactly silent: the mean of cos(pi(x +- 1)/2) over +- is 0, for any h;
 - it hardly falls with distance (only through h): NOT like 1/r; my correction to the task's
   "falls off roughly as 1/r or faster";
 - at the same distance it is largest on the axes (two coordinates 0 give two large h), then face
   diagonals, smallest on the body diagonal: rough ratios axis : face : body = 1 : 0.9 : 0.75.
Run 1180's numbers as prior (ticks 30..34): ring amplitude at (2m,0,0) about 2.7e-4, 2.2e-4,
2.0e-4, 1.8e-4, 1.7e-4 for m = 1..5 (factor 1.6 from r = 2 to 10, where 1/r would give 5), and the
pair sum about 4% of |R| at every m.

## Predictions (written before the run)
Amplitude used below: amp(t, x) = |R(t, x) - R(t+2, x)| / 2 (the ring flips, so this is its size).

 Q1. Pair ratio Q1(t, m) = |R(t+2) + R(t)| / |R(t)| at (2m,0,0), m = 1..5, even ticks t (half A).
     Task: below 10% by tick 40 and falling with time. Mine: at tick 40 between 1% and 6% for every m;
     falling roughly as 1/t (between 1/t and 1/t^2): at tick 80 (m = 1..5) between 0.3% and 3%,
     each m at least 1.5 times lower than at tick 40 (averaged over ticks 40..44 against 80..84 to
     smooth single ticks). Expect HELD.
 Q2. Fbar(t) = (F(t+2) + F(t))/2 at (2m,0,0), m = 1..5, even ticks, against G. Task: within 1% from
     tick 30 on. Mine: at m = 4, 5 tick 30 to about 34 it is near 1% (run 1180: +1.0% at m = 5 for
     ticks 32, 34), so the 1% may be missed narrowly at m = 4, 5 at the earliest ticks (up to 1.5%);
     from tick 36 on all m within 1%. Trend: the error falls roughly as 1/t^2 (pair sum of a ring of
     size (log t)/t is about 1/t of it, plus the fast approach at om = 0); at ticks 80..90 below 0.3%
     at every m. Also half B (odd ticks at the same even cells): within 0.5% from tick 30 on.
 Q3. Silence. Definition: at an ODD cell y and an EVEN tick t (half A), the neighbours' mean
     avg R(t)(y) over its eight even neighbours is what enters the rule for y; compare it with the
     root mean square of R(t) on those eight neighbours: Q3(t, y) = |avg R(t)(y)| / rms_d |R(t, y+d)|.
     (By (*) it equals |R(t+1,y) + R(t-1,y)| / 2 / rms, the ring left on odd cells.)
     Cells y at max-coordinate distance 3, 5, 7, 9: (k,1,1), (k,k,1), (k,k,k), k = 3, 5, 7, 9.
     Task: below 0.2 by tick 40 at distance 2 to 8. Mine: below 0.1 at all these cells at ticks
     40..44, typically 0.02..0.06 near the axis (k,1,1); larger off the axis, possibly up to 0.2 at
     (7,7,7), (9,9,9) where the ring on the even neighbours is weakest. Falls with time.
 Q4. Fading. Fit log amp(t, x) = const - p log t over even ticks t from 20 to the last tick with
     t + 2 clean, at (2,0,0) and (4,0,0). This is a rough expectation: (log t)/t gives a local power
     1 - 1/log(2t), about 0.75..0.8 on this window. Mine: p = 0.8 +- 0.2 at both cells. Task's band
     0.7..1.5: expect HELD but near its lower end (could narrowly FAIL below 0.7).
 Q5. Where it sits, tick 40 (amp(40, x)): axis (6,0,0) r = 6, face diagonal (4,4,0) r = 5.66,
     body diagonal (4,4,4) r = 6.93; also (6,6,0) r = 8.49, and along the axis (2m,0,0), m = 1..8.
     Report amp/G. Mine: axis largest; face/axis between 0.6 and 1.0; body/axis between 0.4 and
     0.9, body smallest. Along the axis from (2,0,0) to (16,0,0) amp falls by less than a factor 3
     (1/r would give 8): the task's "1/r or faster" predicted to FAIL. Odd cells (3,3,3), (5,5,5),
     (5,1,1): amp below 0.15 of the axis amplitude at the same distance.
 Q6. Links. L1: inner (3,3,3) -> outer (4,4,4); L2: inner (4,0,0) -> outer (5,1,1); link e = (1,1,1)
     (index 7), turned round index 0. phi(t) = f[7](outer, t) (arrived on e at tick t),
     beta(t+1) = f[0](inner, t+1) (sent back on the same link). Identity
     phi(t) + beta(t+1) = (2/8) P(outer, t): exact (algebra of the scatter), check to 1e-12.
     Two-tick average Q(t) = [phi(t) + beta(t+1) + phi(t+2) + beta(t+3)] / 2 (same half, one period of
     the ring cancels to first order). Steady: (max - min)/mean over ticks 30..last clean below 3%
     (mine: below 2%, and equal to G(outer)/4 within 1.5%). phi itself grows without bound: by
     (G(in) - G(out))/4 per two ticks; from tick 30 to tick 88 it about doubles or more.
 Q7. Total content E(t) = sum over all links of the amount squared, ticks 20..48 (the whole box is
     clean only to tick 48). Rough expectation by hand: links at distance r settle at time ~ r and
     then grow by a step ~ w/(8 pi r^2) per two ticks, so their square ~ (t - r)^2 / r^4, and with
     ~ r^2 links in a shell the sum ~ t^2 * (convergent sum over r) - 2 t log t ...: dominated by the
     links next to the matter cell (amounts ~ w t / 16). Plus the ring: amplitude^2 ~ (log t / t)^2
     on ~ t^3 cells, t log^2 t, smaller. Mine: p = 2.05 +- 0.15 (task's band 2..4: expect HELD at its
     lower end; a value below 2.0 would FAIL the task's band).

Code checks (not predictions): R obeys the free rule R(t+1) + R(t-1) = 2 avg R(t) on all cells,
t = 1..94, residual below 1e-12 (inner cells only, away from the box's wrap, is not needed: the
identity is local). Control: box 112 against box 96 on the cells and ticks read in Q1, Q2, Q4, Q6:
difference 0 (confirms the clean rule).

## Results (log.txt; one run of the set-up, no change to it, no rerun)
Exact G(c) = 0.0069660 = Watson's 1.3932039 x w/2, as in run 1180. (numpy prints an overflow warning
from exp in the binomial table at entries that np.where then discards; harmless.)

Code check, free rule for R on |x_i| <= 12, t = 1..94: residual 1.8e-9, NOT below the 1e-12 I wrote.
Cause, worked out after the run: G is the binomial sum cut at t = 20000, which obeys
G - avg G = (w/2)(delta - q_20001(x)), not the exact equation; 2 (w/2) q_20001 = w x 8/(2 pi 20001)^{3/2}
= 1.8e-9, exactly the residual. So the code is right and G is good to about 1e-9 (relative 1e-6);
the bound I wrote ignored the cut. Control: box 112 against box 96 on every link of the cells read
(axis m = 1..5, the Q6 links), every tick up to 96 - m: difference 0.0 (the clean rule holds).

 Q1 HELD (task's and mine). |R(t+2) + R(t)|/|R(t)| at (2m,0,0), tick 40: 3.69%, 3.51%, 3.37%, 3.28%,
    3.15% (m = 1..5); max over 40..last clean is the tick-40 value. Mean of ticks 40..44 against 80..84:
    3.54/1.92, 3.37/1.85, 3.24/1.79, 3.14/1.76, 3.04/1.71 (falls by 1.78..1.85; 1/t would give 2).
    Smooth fall: m = 1 at ticks 20, 30, .., 90: 6.72, 4.76, 3.69, 3.02, 2.56, 2.22, 1.96, 1.76%.
 Q2 Task's statement FAILED narrowly at one read: m = 5, tick 30: -1.08% (all other m and ticks within
    1%; m = 4 tick 30 +0.96%). My prediction (narrow miss possible at m = 4, 5 earliest ticks, all within 1%
    from tick 36, below 0.3% at ticks 80..90) HELD: at tick 80 +0.086, -0.136, +0.175, -0.215, +0.239%.
    Trend: my "about 1/t^2" FAILED: from tick 30 to 80 the error falls by 5.2 (m = 1) to 4.5 (m = 5),
    a power of 1.5 to 1.7. The remainder itself flips sign with the four-tick period (ticks 30 and 40 opposite).
    Half B (odd ticks, same cells): within 0.052% from tick 31 on (predicted 0.5%): HELD.
 Q3 HELD (task: below 0.2 by tick 40; mine: below 0.1 at ticks 40..44). |avg R(t)(y)| / rms of R(t) on the
    eight even neighbours, odd cells y, ticks 40/42/44: (k,1,1): 0.005..0.017; (k,k,1): 0.016..0.056;
    (k,k,k): 0.008..0.072 (largest (5,5,5) at tick 40). Near the axis it falls steadily with time
    ((9,1,1): 0.017 -> 0.004 at tick 80); off the axis it does NOT fall steadily: (7,7,7) 0.046, 0.023,
    0.009, 0.046, 0.058 and (9,9,9) up to 0.112 at tick 60, where the ring on the neighbours is itself weak.
    My "falls with time" HELD only near the axis.
 Q4 HELD (task band 0.7..1.5, at its lower end; mine 0.8 +- 0.2). p = 0.760 at (2,0,0) over ticks 20..92,
    0.723 at (4,0,0) over 20..90; the early halves 0.737 / 0.696, the late halves 0.784 / 0.753 (p creeps up,
    as (log t)/t predicts). Fitting amp / log t instead gives a power 1.024 and 0.987: the fade is
    consistent with (log t)/t (a fit, not a proof).
 Q5 Partly FAILED. amp(40) / G: axis (6,0,0) 0.313, face diagonal (4,4,0) 0.084, body diagonal (4,4,4)
    0.079; (2,2,0) 0.102, (2,2,2) 0.020; (6,6,0) 9e-8, i.e. nothing.
    - Axis largest: HELD. Body smallest of the three: HELD.
    - face/axis 0.29 (mine 0.6..1.0) FAILED; body/axis 0.22 (mine 0.4..0.9) FAILED. At tick 80: 0.42, 0.16.
    - Along the axis amp falls only by 1.84 from (2,0,0) to (16,0,0) (mine: less than 3, HELD; the task's
      "1/r or faster" FAILED along the axis, where 1/r gives 8). By tick 80 the fall is only 1.10.
    - Sign on the axis (-1)^m: as in run 1180. My leading-order sign formula (-1)^((x+y+z)/2) is WRONG off
      the axis: (2,2,0) and (4,4,0) carry -1. My whole leading-order picture (three families adding with
      weights h(|x_i|), nearly the same everywhere) is wrong off the axes: the ring sits in tubes along
      the three axes through the matter cell, widening with time (face/axis 0.29 -> 0.42 from tick 40 to 80),
      and is nearly absent at (6,6,0). A guess, not tested: off the axes the stationary point of the (a, b)
      saddle carries the phase x y/(t cos kz), which cancels the sum when x y is not small against t.
    - Odd cells: (5,5,5), (3,3,3), (5,1,1) carry 0.008, 0.008, 0.005 of the axis amplitude nearby (mine
      below 0.15): HELD. The ring lives on even cells, at even ticks (half A); half B carries almost none (Q2).
 Q6 HELD. phi(t) + beta(t+1) - P(outer, t)/4: 1.1e-19 (L1 and L2). Two-tick average over ticks 30..89 (L1)
    and 30..88 (L2): (max-min)/mean 0.27% and 0.52% (below 3%), mean equal to G(outer)/4 to 0.00%.
    phi grows without bound: x2.78 (L1) and x2.73 (L2) from tick 30 to the last clean tick; its step per
    two ticks 3.965e-5 and 4.229e-5 against (G(in) - G(out))/4 = 3.977e-5 and 4.225e-5.
 Q7 HELD (mine 2.05 +- 0.15; task's band 2..4 at its lower end). E(t) = sum of squares over all links,
    ticks 20..48: p = 2.033; local 2.045, 2.028, 2.025 over 20..28, 30..38, 40..48; E/t^2 = 8.32e-6,
    8.44e-6, 8.53e-6 at ticks 20, 34, 48 (slowly rising: t^2 times a slowly growing factor).

## Limits
- By construction: the free rule for R (algebra from run 1180's exact rule), so Q1 and Q3 are the same
  fact through (*) (the pair sum at a cell IS twice the neighbours' mean one tick between); the link
  identity in Q6 and Q6's mean = G(outer)/4 (it is (P(t) + P(t+2))/8 at the outer cell, i.e. Q2's average).
  Measured: how small the pair sum and the neighbours' mean are (Q1, Q3), the fade (Q4), the place (Q5),
  the steadiness and slopes in Q6, the growth power in Q7.
- One box (96, checked against 112 on the cells read), one w, ticks to 95, so Q7 only to tick 48. The
  powers in Q4 and Q7 are fits over a factor of 2.4 to 4.6 in time; a log factor and a power cannot be
  told apart well on such a window.
- The ring is silent to 0.5%..7% at tick 40 and gets quieter on the axis with time, but it is not exactly
  silent; it fades (about (log t)/t at fixed cell) and does not travel along the axis fast. Whether it
  dies completely, or what of it is left at very late ticks, is not followed.
- Q5's off-axis picture (tubes along the axes, widening) is read from nine cells at ticks 40 and 80 only;
  why (6,6,0) carries almost nothing is not explained.
- The 1e-12 bound of the code check was wrong as written (G's cut at 20000 gives 1.8e-9, computed above).
