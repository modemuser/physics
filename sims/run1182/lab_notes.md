# Run 1182: is the ringing only the jolt of switching on?

Question. Run 1181: matter with record S(t) = w t, switched on at once at tick 0, makes a field
F = arrivals + half the record that rings round the static field G with a period of four ticks, only
in half A, fading about as (log t)/t. Is the ringing only the jolt of switching on? Test by switching
on gently (a rise of the rate of writing over T ticks) and by matter that writes every second tick.

## Set-up (what is implemented)
Run 1181's step, pour, index conventions and exact G (ring1181.py), unchanged: n = 96 periodic,
matter at c = (48,48,48), w = 0.01, f(t+1) = tick(f(t)) + pour(S(t)) (the whole record S(t)/8 on each
of the eight links out of c), F(t) = P(t) + S(t) delta_c / 2, ticks 0..95. Only the record changes:
S(0) = 0, S(t+1) = S(t) + r(t), with
 case 0: r = w (run 1181, control);  cases T = 4, 6, 8, 16: r(t) = w (t+1)/T for t < T, then w;
 case P: r = 2w at even ticks, 0 at odd;  case PT: r = 2w (j+1)/4 at tick 2j for j < 4, then 2w at even
 ticks, 0 at odd.
Memory: F kept only on the cube |x_i| <= 18 round c, every tick, each case (about 30 MB a case).
Cells read: (2,0,0), (4,0,0), (6,0,0), (16,0,0), (4,4,0), (4,4,4). R(t) = F(t) - G.
amp(t) = |R(t+2) - R(t)| / 2; half A: even ticks 40,42,..,48 and 76,..,84; half B: odd ticks 41,..,47
and 77,..,83; only ticks with t + 2 <= 96 - m (m the largest coordinate). So (16,0,0) is read at
76, 78 (A) and 77 (B) only in the late window. Two-tick average at tick 80: (F(80) + F(82))/2 against G
(half A) and (F(81) + F(83))/2 (half B); for (16,0,0) tick 82 is not clean, so there (F(78)+F(80))/2
and (F(77)+F(79))/2 are used instead.

## By hand (before running)
The source. From the scatter (as run 1180, with a general record): P(t+1) + P(t-1) = 2 avg P(t)
+ S(t) avg(delta_c) - S(t-1) delta_c, so with F = P + S delta_c/2:
   F(t+1) + F(t-1) = 2 avg F(t) + s(t) delta_c,   s(t) = (r(t) + r(t-1))/2,  for t >= 0 with F(-1) = 0.
(For r = w: s = w from t = 1, as in run 1180; s(0) = w/2.) So F is the causal response to the source
s(t) from a quiet start; G is the response to s = w for ever. The code checks this equation.

The ring. A mode with cos om = cos kx cos ky cos kz answers a step of the source at tick j with
sum_{m=1}^{t-j} sin(m om)/sin om; at om = pi/2 this is 1/2 + (1/sqrt 2) sin(pi(t-j)/2 - pi/4): a constant
plus a ring of period four. A source switched on through increments Delta s(j) rings with the complex
weight C = sum_j Delta s(j) e^{-i pi j/2}, ring = Im[(1/sqrt2) e^{i(pi t/2 - pi/4)} C]. Case 0:
Delta s = w/2 at ticks 0 and 1, C0 = (w/2)(1 - i): ring = -(w/2) cos(pi t/2), present at even ticks,
zero at odd ticks: this is WHY it sits in half A only (at an even cell half A is the even ticks).
The ring's size and fade come from the stationary lines om = pi/2 (two cosines vanish); its weight from
how the source was switched on. With a rise over T: Delta s = (w/T on ticks 0..T-1) smoothed by [1/2,1/2],
so C/C0 = (1/T) sum_{j<T} e^{-i pi j/2}: zero for T a multiple of 4, size 0.236 for T = 6.
I AGREE with the orchestrator's factor, with one correction: the size 0.236 splits between the halves.
For T = 6, C = -i w/6: the ring is (w/12)(sqrt2) sin(pi t/2 - 3pi/4) -> amplitude w/12 at even ticks AND
w/12 at odd ticks. So half A carries 1/6 = 0.167 of case 0 (not 0.236), and half B also 0.167.
What else survives. (a) Exactly at om = pi/2 nothing else; but the cancellation is only of the
leading term. A slow envelope A(t) ~ (log t)/t and a slow phase mean a rise acts like an average of
delayed copies; the remainder is ~ |D|/|C0| x |d ln(A e^{i phi})/dt| with D = sum_j j Delta s(j) e^{-i pi j/2}.
Numbers: |D|/|C0| = 0.71 for T = 4, 8, 16 (the same: to first order a rise over 4k ticks is a step
delayed by about 2k - 1/2 ticks, and the delay cancels), 1.41 for PT. With d ln A/dt ~ -0.75/t on the
axis (run 1181's fade power): remainder ~ 0.53/t: about 0.012 at ticks 40..48, 0.007 at 76..84; PT
about twice that. Off the axis the phase drifts (run 1181 guess: phase x y/(t cos kz)), so allow up
to three times more there, and at (16,0,0), where the ring is still arriving at tick 40.
(b) The points om = 0 and om = pi (all three sines vanish): om = 0 is the approach to G and is the same
in all cases after the rise (weight sum Delta s = w); om = pi has weight sum Delta s (-1)^j: 0 for case 0
and every rise (the [1/2,1/2] smoothing kills it), but w for case P. These are fronts that travel
out one cell a tick and fall fast behind them (1/t^2 class), not a ring of period four.

Case P (once per pair). r = 2w, 0, 2w, 0, ... gives s(0) = w and s(t) = w for t >= 1: the SAME source as
case 0 except one extra w/2 at tick 0. The extra is an impulse at c at tick 0, which lands in F(1) at c:
an even cell at an odd tick, half B. Half A is closed under the step, so in case P half A is EXACTLY
case 0 (the pours at even ticks are S(2j) = 2wj, the same as case 0). Half B gets the free answer to an
impulse w/2: ring weight C - C0 = w/2 (real): ring (w/2) sin(pi t/2), amplitude w/2 at odd ticks:
the same size as case 0's half-A ring. Answer to the orchestrator's question "which half gets the pours":
the pours that differ from case 0 are those at odd ticks (S(odd) = w(t+1), one w more), and they feed
half B. So writing once per pair does NOT kill the ring: it keeps half A's ring unchanged and adds an
equal ring in half B. PT: Delta s = w/4 at ticks 0, 2, 4, 6: C = (w/4)(1 - 1 + 1 - 1) = 0, killed in both.

## Task's predictions (orchestrator)
 P1 case 0 reproduces run 1181's amplitudes at (2,0,0), (4,0,0), (6,0,0) at tick 40 to 2%.
 P2 cases T = 4, 8, 16: amplitude below 1/20 of case 0 at every cell read, ticks 40..48.
 P3 T = 6: amplitude between 1/10 and 1/2 of case 0.
 P4 case P: amplitude within 20% of case 0 in half A.
 P5 case PT: below 1/20 of case 0.
 P6 every case: two-tick average at tick 80 equals G within 0.5% at all cells read.

## My predictions (ratios are case / case 0, case 0 always its half-A amplitude)
 M1 case 0 = run 1181 to round-off (same code): amp(40) at (2,0,0), (4,0,0), (6,0,0) = 2.161e-4,
    1.834e-4, 1.639e-4 to 0.1%. Source equation residual below 1e-15.
 M2 T = 4, 8, 16, half A, ticks 40..48: ratio 0.005..0.03 on the axis (2,4,6,0,0), about the same for
    the three T (T = 16 may be a little larger); up to 0.08 at (4,4,0), (4,4,4), (16,0,0). So P2 (1/20):
    HELD on the axis, at risk off the axis and at (16,0,0). Late window 76..84: about half the early
    ratios. Half B in these cases: also 0.005..0.08 of case 0's half A.
 M3 T = 6: half A ratio 0.167 +- 0.03, half B 0.167 +- 0.03 (of case 0's half A), on the axis; off the
    axis 0.1..0.25. P3 HELD.
 M4 case P: half A identical to case 0 (ratio 1.0000, difference at round-off, below 1e-12 relative);
    half B: amplitude 1.00 +- 0.1 of case 0's half A on the axis (off the axis +- 0.2), where case 0's
    half B carries almost none. P4 as written HELD (trivially); but the ring is NOT removed.
 M5 PT: ratio 0.01..0.06 on the axis at 40..48 (about twice M2), up to 0.15 off the axis: P5 (1/20)
    HELD on the axis but at real risk off the axis.
 M6 two-tick average at tick 80: case 0 within 0.25% on the axis to (6,0,0) (run 1181: 0.09, 0.14,
    0.18%), all cases within 0.5% at (2..6,0,0), (4,4,0), (4,4,4) in both halves; at (16,0,0)
    (window 78/80) possibly up to 0.6%: P6 at risk only there. Case P half A equal to case 0's.

## Results (log.txt; one run of the set-up, no change to it, no rerun; 3 s a case)
Code check: F(t+1) + F(t-1) - 2 avg F(t) = s(t) delta_c with s = (r(t) + r(t-1))/2 holds in every case,
ticks 0..94, residual at most 1.9e-16. Records S(1..8)/w as intended (log).

 P1 HELD (and M1). Case 0 amp(40): 2.1608e-4, 1.8335e-4, 1.6388e-4 at (2,0,0), (4,0,0), (6,0,0): run 1181's
    printed values to -0.010%, -0.026%, -0.011% (that is their rounding to four figures).
 P2 HELD at every cell, both windows. Ratio to case 0, half A, ticks 40..48: T = 4: 0.0008..0.0088;
    T = 8: 0.0014..0.0094; T = 16: 0.0042..0.0114 (largest at (2,0,0)). Ticks 76..84: 0.0024..0.0126.
    M2 HELD: 0.005..0.03 on the axis (0.007..0.011), the three T nearly the same, T = 16 a little larger;
    off the axis below 0.013 (I allowed 0.08). Late ratios about 0.55 of the early ones on the axis
    (0.53/t estimate: 0.012 at 44, 0.007 at 80; measured 0.008..0.011 and 0.005). Not halved at (4,4,4)
    (0.009 -> 0.011): there the case-0 ring itself fell by 2.1 while the remainder did not.
 P3 HELD; M3 HELD and sharper: T = 6 half A 0.166..0.170 at all cells (both windows, 0.168..0.171), half B
    0.165..0.182 of case 0's half A. Not 0.236: the 0.236 splits equally between the halves (1/6 each).
 P4 HELD as written (half A ratio 1.0000); M4 HELD: in case P half A equals case 0 to 1.7e-16 on the whole
    cube at every tick (exact, as the source equation says), and half B rings with 0.978..1.002 of case 0's
    half-A amplitude, where case 0's half B carries 0.001..0.022 of it. Writing once per pair keeps the
    ring and doubles where it is: it is NOT removed.
 P5 HELD; M5 HELD. PT, ticks 40..48: 0.0038..0.0197 (axis 0.015..0.020, about twice T = 4 as predicted);
    76..84: 0.0048..0.0236 (largest (4,4,4)); half B the same size.
 P6 HELD in every case, both halves: largest error 0.313% (case 0 and P at (16,0,0), ticks 78/80, half A);
    M6 HELD (I put (16,0,0) at risk; it stayed under 0.5%). New observation: in case 0 the two-tick average's
    remainder at tick 80 (0.09..0.31%) is itself mostly the ring: in T = 4, 8, 16 and PT it falls to
    0.001..0.005% on the axis (0.023..0.027% at (16,0,0)); T = 6 0.015..0.037%. Case P half B carries the
    same size of remainder with opposite sign.

What it means (P2 held): the ringing is what is left of switching matter on at once, not something that
matter which has always been there carries; a rise over a whole number of four-tick periods leaves under
1.3% of it, and that remainder falls with time.
Also: the half the ring sits in is set by the phase of the switching. Matter that writes once per pair
of ticks (a jolt every second tick, the jolt w/2 at tick 0 more than case 0) rings in both halves; with a
gentle rise (PT) it is quiet in both.

## Limits
- By construction: F is the causal answer to s(t) = (r(t) + r(t-1))/2 (checked to 1e-16), so case P's
  half A equal to case 0 and its half B being the free answer to one impulse are algebra, not findings.
  Measured: the sizes of the remainders (P2, P5), the T = 6 split (P3), the size of P's half-B ring.
- Ring weight factor at om = pi/2 is the by-hand reason; the remainder estimate 0.53/t used run 1181's fade
  power and is rough (measured 0.7..0.9 of it on the axis).
- One box, one w, ticks to 95; (16,0,0) late window only ticks 76, 78 (A) and 77 (B), and its two-tick
  average uses 78/80, 77/79. Six cells read.
- Not tested: rises of other shapes (a smooth rise would also kill the remainder's leading term faster),
  rises not a multiple of four other than 6, and whether any ring remains at ticks well beyond 95.
