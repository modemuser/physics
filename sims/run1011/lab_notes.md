# Run 1011: body and field joined, in one dimension (2026-11-17)

So far the forced amount was tested with a field that acts at once (run 1008) and read off a body that feels no
field (run 1010). Here both are on one lattice and act on each other, with whole steps only.

The model in one dimension.
- Field: the rule in time, T(t+1, x) = T(t, x+1) + T(t, x-1) - T(t-1, x) - g s(t, x), with T the ticks (far value
  1), U = 2 - 2T, and s the bits written at x. Without matter this is the wave equation solved exactly, speed one.
- Body: paper I's walk, an amplitude R moving right and L moving left, flipped into each other by the angle
  m N(U) at each site: the body's beats run at the local clock N = (1 - U/2)/(1 + U/2). In one dimension with whole
  steps the ruler cannot act (a step is always one site), so the body's energy here is
  E = sqrt((m N)^2 + p^2): clock only. Light (m = 0) neither feels the field nor writes.
- The forced amount for this body is -dE/dU = m (dE/dm_eff) / L(U), L = (1 + U/2)^2. For the walk dE/d(angle) is
  the overlap of the two amplitudes, 2 Re(conj(R) L), exactly (the same argument that gives the speed as the net
  weight moving right). So the rule is local and needs one time only:
      s = m x (overlap of the right and left amplitude at the site) / (ruler at the site).
  One bit per flip, over the ruler. At rest and without a field the overlap is the weight, and s = m x weight.
- Momentum: of a body, the mean phase per site (from its Fourier transform); of the field,
  -(1/(2g)) sum U_t U_x with centred differences. Energy: phase per step of each body plus
  (1/(4g)) sum (U_t^2 + U_x^2).

`joined1011.py`: 16384 sites, two bodies with m = 0.1 and 0.2 (weight one each), packets 300 sites wide, 1500 sites
apart, at rest, the field flat at the start; g = 1e-4; 2500 steps. Rules for s:
- flip:      m x overlap / ruler            (forced)
- absorber:  m x weight x (1 - U/2)         (paper I's rule: half the potential, no dependence on the body's state)
- plain:     m x weight

Predictions, written before the run.
J1. The bodies attract after the field of each has reached the other (step 1500): each gains momentum at the rate
    g m_1 m_2 = 2e-6 per 1000 steps... precisely P_1 = g m_1 m_2 (t - 1500) to 10% at t = 2500 (2.0e-6), opposite for
    body 2.
J2. Flip rule: total momentum (two bodies plus field) stays below 1% of the momentum a body has gained.
J3. Absorber and plain: the total momentum drifts by a few per cent of a body's momentum (the potential on the
    bodies reaches about 0.05; the rules differ from the forced one by U/2 and U).
J4. Flip rule: the energy is constant to 1e-3 of the field's energy.

Results, bodies at rest (`res_joined.json`). (A slip in J1 above: g m_1 m_2 x 1000 steps is 2.0e-3, not 2.0e-6.)
- J1 held: P_1 = +1.926e-3, P_2 = -1.909e-3 at step 2500, against 2.0e-3 (4% and 5% low).
- J2 held by a wide margin: with the flip rule the total momentum stays below 5.3e-6 of the momentum gained.
- J3 held in kind, smaller than I said: absorber 0.5% of the gain, plain 1.1% (I wrote "a few per cent"). The
  potential on the bodies is 0.043 and 0.056.
- J4 held: energy constant to 3.4e-9, the field's energy being 1.5e-2. Absorber and plain: 1.9e-4 and 3.9e-4.
- The packets narrow from 300 to 212 and 191 sites: each sits in its own growing potential.

Second case, bodies in motion: the same with starting momenta +0.05 and -0.05 (speeds 0.45 and -0.24), so that the
overlap of the two amplitudes, m/E, is 0.89 and 0.97 of the weight.
Prediction (before the run). J5: flip rule: total momentum constant to 1e-4 of the momentum exchanged. Absorber and
plain: a drift of 5 to 15% of the momentum exchanged, since they write as if the bodies were at rest.
Check: for plane waves the overlap equals sin(angle) cos p / sin E, the slope of E in the flip angle, to rounding.

Results, bodies in motion (`res_moving.json`).
- Check: overlap minus dE/d(angle) for plane waves, largest over 15 cases: 5.5e-14.
- J5: flip rule: the total momentum changes by at most 4.7e-4 of the momentum exchanged (9.8e-4); I had said 1e-4.
  Energy constant to 5.2e-9. Absorber and plain: 12% of the momentum exchanged, as predicted (5 to 15%); energy
  changes 1.4e-3 and 1.7e-3. The bodies pass through each other (centres 7442 -> 8585 and 8941 -> 8327).

So in one dimension the loop is closed with whole steps only: a body whose beats run at the local clock, writing
one bit per flip over the ruler, and the field made of what it writes. Momentum and energy are conserved; with the
other two rules they are not. `Source.walk_flip_slope`, `clock_only_source`: the amount is -dE/dU for
cos E = cos(m N(U)) cos p.

What one dimension leaves out: the ruler (with whole steps a step is one site, so momentum cannot be rescaled),
hence the part "twice the momentum per site crossed" and everything about light; a static field (in one dimension
the potential of a source grows with time and distance); the label.
