# Run 1073: energy and momentum of body and field in three dimensions (19 Nov 2026)

Why: we chose three dimensions after run 1072 (one dimension: counted at one instant the energy of body and
field is constant to 5e-7 of what moves).

Setup: run 1066's "cell" run unchanged: the step with spin on 128^3, the dwell sign the parity of the site, the
body on both sublattices (m = 0.3, width 7), reading C V and writing C s with V = A U the arriving field (A the
mean over the 8 neighbours) and C = (1 + A)/2; U(t+1) = 2 A U(t) - U(t-1) + 2 g C s, g = 0.3; background 0.002;
a bump of the field 12 sites away along y. 80 steps.
Field energy through the mean (the body reads A U): Q' = sum [U(t+1) A U(t+1) + U(t) A U(t) - 2 (A U(t+1))(A U(t))],
which obeys Q'(t+1/2) - Q'(t-1/2) = 2 g sum w(t) (V(t+1) - V(t-1)) exactly (A symmetric). E_field = Q'/(4g).
Body: the phase per step, -arg <psi(t)|psi(t+1)>. Count at one instant: -(1/2) sum w(t) (V(t+1) - V(t)).
Momentum along y as in run 1066.

Predictions, before the run:
- H1. Momentum constant to 1e-12 of what the body gains.
- H2. Energy with the counting term constant to better than 1e-5 of the body's change.
- H3. Without the counting term: off by 1e-3 to a few 1e-2.

## Results (128^3, 80 steps)

- H1 held: momentum of body and field constant to 3.3e-13 of what the body gains (5.1e-5).
- Energy: the body's phase per step goes from 0.32177 to 0.32151 and back to 0.32157; the field's energy from
  2.1e-4 to 4.6e-4 and back to 4.0e-4. Body's largest change 3.79e-4, field's 3.70e-4.
- H3 held: body + field without the counting term changes by 9.9e-6, 2.6% of the body's change.
- H2 FAILED: counted at one instant the total changes by 7.0e-8, which is 1.9e-4 of the body's change, not below
  1e-5. The counting term improves it 140 times. What is left is not a wobble but a slow rise after an early
  dip: +3.1e-8, +5.0e-8, +4.8e-8, +5.8e-8, +6.6e-8 at steps 10, 20, 40, 60, 79 (about 2e-10 per step late on).
- Negative share of what is written through the box: 2e-4.
- Not looked into: where the slow rise comes from. In one dimension (run 1072) the body had mass x width = 8 and
  the remainder was 5e-7; here mass x width = 2.1, a packet that spreads fast, and the phase of a packet is the
  phase of a sum, not the mean of the phases of its parts. A bound body or a wider one would test that.

So in three dimensions, with spin: momentum to 3e-13 and energy to 2e-4 of what moves, in the same run.
