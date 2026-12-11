# Run 1014: the walk in three dimensions joined to the field it writes (2026-11-18, overnight)

Run 1013 gave the walk a field. Here two bodies make the field themselves: the rule in time on the lattice,
T(t+1) = 2 avg T(t) - T(t-1) - g s(t), U = 2 - 2T, with s what the bodies write, and the walk of `Dirac3.lean`
with flip angles from U at each site. 128^3 sites, two bodies (m = 0.3, packets 7 sites wide) 30 sites apart, at
rest; 90 steps; g = 3.

Writing (the forced amount, locally): s = m x (flip overlap) / ruler + (-c'/c) x sum over axes of
(phase per site along the axis) x (current along the axis), c = clock over ruler. The flip overlap is
2 Im(P^dagger M), the expectation of the generator of the flip, which is dE/d(angle) (it is 1 per unit weight for a
body at rest). The current along an axis is P^dagger sigma P - M^dagger sigma M.
Momentum: of each body the mean of its Fourier transform; of the field -(1/(2g)) sum U_t grad U.

Two cases.
  clock   theta = 0 everywhere (the body feels the clock only), flat field at the start
  ruler   theta from the field, with a uniform field of 0.02 at the start
Rules for s: forced (as above); absorber, m x weight x (1 - U/2); plain, m x weight.

Expected sizes: U of one body at the other is g m/(2 pi r) = 0.0048; at its own centre about 0.016. Force
m U/r = 4.8e-5 per step once the field has arrived (30 steps): about 2.9e-3 of momentum by step 90.

Predictions, written before the run.
L1. clock: the bodies gain equal and opposite momenta towards each other, 2.9e-3 to within 20%.
L2. clock, forced rule: the total momentum (two bodies and field) is constant to 1e-3 of the momentum a body
    gains. Absorber and plain: off by 0.5 to 2%.
L3. ruler, forced rule: constant to 1%.

First run, discarded: two equal bodies. The total momentum came out constant to 5e-10, but the arrangement is its
own mirror image, so P_A = -P_B and the field's momentum is zero for any rule. The test says nothing. (The bodies
did attract: 2.32e-3 each by step 90, against my 2.9e-3: at the edge of L1's 20%.)
Changed before any further run: unequal bodies, m_A = 0.3 and m_B = 0.6. Predictions L1 to L3 stand, with the gain
now about 2 x 2.9e-3 for each body.

Results, clock case, unequal bodies (first version of the writing).
- L1 held: P_A = +5.46e-3, P_B = -5.64e-3 by step 90 (expected about 5.8e-3).
- L2 wrong for the forced rule: the total momentum is off by 6.2e-3 of the gain, not 1e-3. Absorber 4.1%, plain
  3.8%: the forced rule is six times better, but not clean.
Suspected cause, before the next run: in this walk a step is the move and then the flip (`Dirac3.step`), so the
flip at a site acts on the amplitudes after the move. I read the flip overlap before the move, which puts what is
written up to one site away from where the flip happens. In run 1011 (one dimension) the flip came before the move
and the overlap was read in the right place. Fix: read the overlap between the move and the flip.
Prediction for the fixed rule: total momentum constant to 1e-4 of the gain.

Results after the fix (overlap read between the move and the flip), clock case.
  forced    largest change of the total / gain 1.4e-3 (end 0.9e-3)     [was 6.2e-3]
  absorber  3.6e-2
  plain     3.2e-2
The fix removed most of the error; my "1e-4" was too optimistic, the original L2 (1e-3) is nearly met. An exact
gradient for the field's momentum (by Fourier transform) changes nothing (1.38e-3), so the rest is not there.

Results, ruler case (background 0.02), writing = flip overlap over ruler + phase per site x current.
  forced    9.4e-2 (end 5.3e-2)      absorber 1.3e-1      plain 1.4e-1
L3 wrong by a factor of five to nine. Suspected cause: "phase per site x current" is the momentum times the speed
of a packet that has a momentum. A packet at rest is a real bell shape: no phase gradient anywhere, yet its parts
move (spread of momenta 0.07 per axis), and run 1013 showed that this motion makes up a quarter of what the body
feels. The rule misses it.
There is an exact local form: at every step write -(d angle/dU) x (flip overlap), with the angle of that step,
mu + theta or mu - theta. In run 1012 I avoided it because the two terms are large and alternate, and I feared
they would drive the field's checkerboard apart. Worked through now: an alternating smooth source (-1)^t A gives
an alternating field of size g A / 4 that does not grow, here about 1e-4 against a field of 0.02. So the fear was
unfounded.
Prediction (before the run), rule `exact`, ruler case: total momentum constant to 2e-3 of the gain.

Results, ruler case, rule `exact` (minus d(angle)/dU times the overlap, at every step). Prediction wrong.
  exact     largest change of the total / gain 5.8e-2, at the end 1.8e-2
  forced    9.4e-2, 5.3e-2        absorber 1.3e-1        plain 1.4e-1
The exact rule is seven times better than the plain ones at the end and still not good. What I checked:
- Counting the field's momentum at half steps (from U(t+1) - U(t)) so that its alternating part is included gives
  the same total to five digits. So the two counts are the same quantity and the count is not what is wrong.
- The error appears in the first 20 to 30 steps, before either body has felt the other: it is in each body's
  dealing with its own field, while the field builds up from nothing under sources that alternate between about
  -8 and +10 (the smooth part is 0.9).
- In the clock case the same count is off by 1.4e-3 with a source of 0.85. With sources twelve times larger the
  ruler case would be off by about 1.7e-2, which is what it is at the end. So one small inconsistency, of the
  order of a thousandth of what is written, is common to both cases and is magnified by the alternating terms.
  I have not found it. Candidates: the continuum form of the field's momentum on a lattice where the field
  changes over 7 sites; the sudden start.

Summary of run 1014.
- Clock only: two unequal bodies attract through the field they write; total momentum constant to 1.4e-3 of the
  gain with the forced rule (read between the move and the flip), 3 to 4% with the other two rules.
- With the ruler: 2% at the end and 6% on the way with the exact rule; 13% with the other rules. Not closed.
- Two mistakes of mine on the way, both noted above: a mirror-symmetric test that could not fail, and reading
  the overlap on the wrong side of the move.
