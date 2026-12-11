# Run 1025: checks after the hostile read of the rewritten section 7 (2026-11-18)

Two readers, neither given my conclusions: a referee for physics and logic, an auditor of every Lean citation
and number. Their claims that need a run, to be checked by me before the paper changes. `checks1025.py`.
  slope1d     referee: in a static field with a slope the SUM over a body alternates from step to step, by about
              slope x |theta''(U)| / (2 mu) per unit weight (about slope / (4 mu U^1.5)), whatever the width;
              in a steep field (U = 0.005, slope 1e-4, m = 0.2, width 10) the sum is negative at every second step
  time1d      referee: a uniform field that rises in time at the rate of the joined runs (2e-5 per step) makes
              the sum alternate by a fraction of a per cent only; so the wobble of run 1022 comes from the slope
              of the other body's field, not from its change in time
  spin3d      referee: in three dimensions the sum alternates when the slope is along the body's spin (0.455 and
              0.287 in turn for m = 0.3, width 7, U = 0.03, slope 5e-4) and hardly when it is across (+-0.007)
  sites1d     referee: my one-dimensional site numbers (47% and 64%) were read after 700 steps, when the field
              was 0.030 and 0.035 and the narrow packet had spread; at the start in a uniform field of 0.02 they
              are 56% (300 wide) and 409% (40 wide), negative share 0.08% and 74%
  light3d     auditor: "light never comes back to a site" is false in three dimensions: two moves of an
              amplitude on one site leave amplitude -1/2 on that site
  amounts3d   auditor: "each amount is -dE/dU to 2e-9 in three dimensions" has no source in the runs
  angle       referee: by the law a body at rest in a nearly flat field has inertia tan(mu) and writes
              2 tan(mu) - mu, so it accelerates at (2 - mu cot(mu)) times the slope: 1.013, 1.030, 1.123, 1.53 at
              flip angles 0.2, 0.3, 0.6, 1.2. Bodies of different flip angle do not fall alike.
I expect all of them to hold (the formulas I can follow; light3d surprised me).

Results (`res_*.json`). All claims hold.
- slope1d. The sum over a body in a static field with a slope alternates from step to step:
    m 0.2, field 0.02, slope 1e-5, width 80:   +-4.35e-3   slope |theta''| / (2 mu) = 4.43e-3   (sums 0.1975, 0.2057 in turn)
    m 0.2, field 0.05, slope 1e-5, width 80:   +-1.10e-3   1.12e-3
    m 0.1, field 0.02, slope 1e-5, width 80:   +-8.71e-3   8.86e-3
    m 0.2, field 0.005, slope 1e-4, width 10:  +-0.344     0.354    sums -0.099, +0.565 in turn: the body takes back
  (For width 300 the packet reaches beyond the stretch where my field has its slope; +-5.8e-3, not used.)
- time1d. A uniform field rising by 2e-5 per step: the sum alternates by at most 0.24% of itself. So the
  step-to-step differences of the joined runs of run 1022 (3%, 11%, 33%, 62%) come from the slope of the other
  body's field. My explanation in run 1022 ("the field changes fast") was wrong for those runs.
- spin3d. The packet's spin is along z (0.955). Slope 5e-4 at a field of 0.03, m = 0.3, width 7: along z the
  sums are 0.455, 0.287, 0.465, 0.287 (+-0.078; formula 0.080); along x or y +-0.007; uniform 0.3738 at every
  step; the mean over two steps 0.3734, 0.3733. In runs 1023 and 1024 every slope was along x, across the spin.
- sites1d, uniform field 0.02, at the start: one width from the centre the amount swings by 56% of its mean
  (300 wide) and 4.2 times its mean (40 wide); the negative sites add up to 0.08% and 74% of what the body
  writes. After 780 steps the narrow packet has spread: 69% and 13%. The numbers of run 1023 (47%, 64%, 0.04%,
  8%) were read late, in a field of 0.030 and 0.035, and hid the dependence on the width.
- light3d. One amplitude on one site: after two moves the amplitude on that site is -1/2 (weight 1/4), after
  four -1/16, after six +1/16. "Light never comes back to a site" was wrong in three dimensions. It was my
  reading of `light_moves_on`, which says only that a step is the move alone. Corrected in the paper, in the
  comment in `Dirac3.lean` and in the notes of 17 Nov.
- amounts3d. 400 random plane waves: the two steps' amounts agree to 4e-14; each agrees with a difference
  quotient of the law to 1.7e-9.
- angle. Flip angles 0.01, 0.1, 0.2, 0.3, 0.6, 1.2: amount over mass 1.0001, 1.007, 1.027, 1.062, 1.28, 3.29
  (2 tan(mu) - mu); momentum per unit of speed tan(mu); acceleration over the slope 1.0000, 1.0033, 1.0134,
  1.0302, 1.123, 1.53 (2 - mu cot(mu)). Bodies of different flip angle do not fall alike on the lattice.
