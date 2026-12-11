# Run 1015: the count of momentum for the walk joined to its field (2026-11-17)

Runs 1012 and 1014 closed the loop only to 0.4% (one dimension) and 2% (three dimensions) once the ruler acts.
Reading the two scripts again, before any new run, I find that the count itself is off, and by how much.

One step of the joined system, in the order the scripts use (three dimensions; in one dimension the flip comes
first and the move after, which changes nothing below):
  psi(t+1) = flip(angle(U_t)) move psi(t),      U(t+1) + U(t-1) = 2 avg U(t) + 2 g s(t).
D is the derivative along one axis, taken by Fourier transform (antisymmetric, commutes with shifts).

Body. The move commutes with D, so only the flip changes the body's momentum P_b = <psi| -iD |psi>. The flip is
exp(-i angle(x) G) with G the generator and ov(x) = psi^dagger G psi at x after the move (the flip overlap). Then
  P_b(t+1) - P_b(t) = - sum_x (D angle)(x) ov(x) = - sum_x angle'(U_t) ov D U_t,
exactly, as long as the product rule holds for D, which it does for fields with no content near the edge of the
Brillouin zone.

Field. Put P_f(t+1/2) = -(1/2g) sum_x U(t+1) D U(t). Then, D being antisymmetric and commuting with avg,
  P_f(t+1/2) - P_f(t-1/2) = -(1/2g) sum (U(t+1) + U(t-1)) D U(t) = - sum s(t) D U(t),
exactly, on the lattice, for any source s.

So with s(t) = -angle_t'(U_t) ov (the per-step rule called `exact` in run 1014) the sum
  P_b(t+1) + P_f(t+1/2)
does not change at all: the body after the step, with the field's momentum counted between the two field values
on either side of that step.

What runs 1012 and 1014 counted. P_b(t) with -(1/2g) sum (U(t+1) - U(t-1))/2 D U(t), which is the mean of
P_f(t+1/2) and P_f(t-1/2). That is the conserved sum plus half of what the body gains in the step from t to t+1.
The "count at half steps" of run 1014 (field between t and t+1, body as the mean of t and t+1) is the conserved
sum minus that same half: which is why the two counts agreed to five digits, and why I wrongly took the count to
be cleared. With the clock alone one step's gain is tiny against the gain over 90 steps (hence 1.4e-3). With the
ruler the per-step gain alternates in sign with slopes of the angle 12 to 40 times larger, and the records were
all taken at even steps, so the same sign each time.

Predictions, written before the run.
M1. One dimension (the pulse passing through the body, as joined2 of run 1012), per-step rule, new count: the
    total is constant to 1e-6 of the momentum moved at every step, even and odd.
M2. The old count differs from the new one by half the body's gain in that step, to 1e-6 of the momentum moved.
M3. The pair rule of run 1012 (half the sum of the last two steps) with the new count: not exact; between 1e-4
    and 1e-2 of the momentum moved. I do not know which end.
M4. Three dimensions (run 1014's two unequal bodies), new count. Clock alone, forced rule: 1e-6 of a body's gain
    (was 1.4e-3). With the ruler, per-step rule: 1e-6 (was 5.8e-2).
M5. Three dimensions, the smooth rules (forced as in run 1014, absorber, plain) with the new count: still off at
    the per cent level; the absorber and the plain rule at 3% or more.

Results (`count1015.py`; `res_1d_g0.0001.json`, `res_1d_clock.json`, `res_3d_clock.json`, `res_3d_ruler.json`,
`res_3d_ruler_mean.json`). "moved" is the largest momentum a body gains or loses.

One dimension, clock and ruler, a pulse passing through a body (2400 steps, every step recorded):
  per-step rule   new count: largest change / moved 3.5e-13 (even steps), 4.1e-13 (odd steps)
                  old count: 5.4e-3 (even), 6.0e-3 (odd)
                  old count - (new count - half the step's gain): 5.8e-13
  pair rule       new count 5.5e-3 and 5.8e-3; old count the same
M1 held, by seven more digits than I asked for. M2 held. M3 held (5.5e-3, inside my wide bracket).

One dimension, clock only, run 1011 again (two bodies, 2500 steps):
  at rest    flip rule: new count 1.4e-12 (old count 5.3e-6)      absorber 5.1e-3      plain 1.1e-2
  in motion  flip rule: new count 4.1e-12 (old count 3.9e-4)      absorber 9.6e-2      plain 9.6e-2
So the 5e-6 and 5e-4 of run 1011 were the count as well.

Three dimensions, two unequal bodies, 90 steps (every step recorded):
  clock   forced (= per-step) 3.3e-13 (old count 1.5e-3)     absorber 3.5e-2     plain 3.2e-2
  ruler   per-step            2.6e-13 (old count 5.8e-2)
          mean of two steps   6.2e-2 on the way, 1.4e-2 at the end
          forced as in 1014   9.6e-2, 1.9e-2        absorber 13%, 9%        plain 14%, 9%
M4 held (3e-13 against my 1e-6). M5 held.

What the per-step rule writes with the ruler: +10.3 and -8.4 per step in turn (both bodies together; the mean
of two steps is 0.97, with the clock alone 0.85). So on every second step the bodies take back: the source is
negative. The mean of two steps, which is never negative, keeps momentum only to 0.5% (one dimension) and 1.4 to
6% (three dimensions). That is a finding about the model and not about the count: with a ruler carried by two
flip angles in turn, the forced rule asks a body to write and to take back in turn.

Lean (`Physics/Momentum.lean`): `flip_mom`, `move_mom`, `field_mom`, `loop_momentum` prove the balance above for
any derivative with the product rule (fields as a commutative algebra, amplitudes as a module over it, any
generator of the flip with square -1); `field_momentum_lattice` proves the field's half on the lattice itself
with the central difference along any lattice vector. No derivative on a finite lattice has the product rule, so
the body's half is exact for fields given at every position and, on the lattice, for the Fourier derivative of
fields with no content near the zone edge: the 3e-13.

Summary of run 1015.
- The 0.4% and 2% of runs 1012 and 1014 were my count: body and field half a step apart, which leaves out half
  of one step's gain. Counted on the same side of the step, the total momentum is constant to rounding in one
  and three dimensions, with clock and ruler, if and only if the body writes by the per-step rule.
- The other rules stay off: 0.5 to 10% (absorber, plain), 0.5 to 6% (mean of two steps).
- New open point: with the ruler the per-step rule changes sign from step to step.
- My mistake, recorded: in run 1014 I "checked the count" with a second count that had the same half-step
  offset with the other sign convention, saw the two agree to five digits and took the count to be cleared.
