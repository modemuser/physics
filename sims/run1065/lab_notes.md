# Run 1065: the body with spin carrying its own tick-tock bit (19 Nov 2026)

Why: we chose "spin in the fours". The step with spin (ticking.tex, eq. step) takes its dwell angle +theta at
one step and -theta at the next: the lattice keeps count of odd and even steps for the body, an outside clock.
The step on the links has the two signs in its two fours, at the same step, but no spin.

Idea: the body carries one bit that flips at every step. It has two halves, Psi+ and Psi-. One step: Psi+ takes
the old step with +theta, Psi- the old step with -theta, and the two change places. The step is the same at every
tick. Each half by itself goes through the old step, so law and spin are untouched. With W+ and W- the old steps,
T(Psi+, Psi-) = (W- Psi-, W+ Psi+), T^2 = (W- W+, W+ W-); the states of definite phase e^{-iE} per step are
exactly those with Psi- = e^{iE} W+ Psi+: both halves, equal weight. Each site writes the sum of the two halves'
single amounts at every step.

Setup: run 1023's three-dimensional step with spin (128^3, m = 0.3, width 7), body reading the arriving field,
joined to the rule in time (g = 0.3), background 0.002, a bump of the field beside the body (50%, width 8, 12
sites away), 60 steps. "single": the old body, angle in turn. "double": the two halves as above, Psi+ the old
packet and Psi- = e^{iE(k)} W+ Psi+ momentum by momentum, total size one. Momentum counted as in run 1018.

Predictions, before the run:
- D1. single: momentum constant to 1e-11 of what the body gains; what is written changes sign or size from step
  to step, and single sites take back more than the total (negative share above 1).
- D2. double: momentum constant to better than 1e-9. The total written is positive and steady (step-to-step
  change under 5%). Negative share at single sites of the order of run 1060's pair numbers for this width
  (1e-3 at this field, give or take a factor of ten). Nothing grows at short wavelengths.
- D3. The two halves keep equal weight to 1e-3.
- D4. The body gains the same momentum from the bump in both runs, to 2%.

## Results (128^3, width 7, background 0.002, 60 steps)

| | single (angle in turn) | double (own bit) |
|---|---|---|
| total momentum changes by, of what the body gains | 3.0e-13 | 1.7e-13 |
| negative share at single sites, mean / largest | 2.9 / 8.1 | 1.8e-5 / 9.8e-5 |
| written per step after step 10 | 0.23 to 0.58 | 0.31 to 0.47 |
| weight of the first half | 1 | 0.500000 throughout |
| momentum the body gains | 5.39e-5 | 5.12e-5 |
| share at wavelengths under 4 sites | 2e-20 | 6e-21 |

- D1 held. D3 held (exactly). 
- D2: momentum held (1.7e-13); nothing grows (held); negative share 1.8e-5, fifty times less than my 1e-3 (held,
  better); "steady to 5%" FAILED: the total wobbles, 0.371 0.421 0.355 0.412 0.383 | 0.375 0.416 0.359 0.411
  0.382 ..., a pattern of five steps, about 8%, dying slowly. The single body shows the same pattern at late
  steps and so did the step on the links in run 1063. So it is not from the body's step. My reading, not
  checked: the ripple of the rule in time under a body (run 1018, `Swing.lean`).
- D4 FAILED: 5% apart (5.39e-5 against 5.12e-5), not 2%.

We, while the run was going: with the two tetrahedra in one quaternion, one was the in-between value, the
gradient, of the other and the other way round, so four numbers are enough and the other four can be calculated.
Here: Psi- = e^{iE} W+ Psi+ is computed from Psi+ (taken into account). Not taken into account: the two halves
as the two sublattices. The body always moves, so the part on the even sites is on the odd sites one tick later;
the second half can live on the in-between sites, with the dwell sign the parity of the site, the same at every
step, no extra index and no count of steps. That also fills the half of the events the body left empty (the
point (a) of the read of the old paper II). One sublattice then writes the "make" and the other the "undo":
single sites show large negative amounts, a site with its neighbours the true one (our rule: matter spans two
cells; one-cell failures are not defects). Run 1066.
