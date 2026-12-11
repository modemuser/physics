# Run 1016: what the body takes back, and where it goes (2026-11-17)

Run 1015: with the ruler the amount a body must write changes sign from step to step. Work out what that is
in ticks and bits. Worked through before any run.

1. In the conversion of the model. The rule in time for the tick share is
   alpha(t+1) = 2 (1 - k) avg alpha(t) - alpha(t-1): a matter site hands on the share 1 - k of the mean of what
   arrives. With U = 2 - 4 alpha the amount s of the runs is k = g s / (4 avg alpha), about g s / 2. So a negative
   amount is a negative k: the site hands on more ticks than arrive, the surplus out of its bit share.

2. Which part alternates. Per step of the walk E is the phase, mu the mean of the two flip angles, theta half
   their difference; o_even = E_mu + E_theta and o_odd = E_mu - E_theta are the flip overlaps per unit weight
   (subscripts are slopes of E). The amounts are -(mu' + theta') o_even and -(mu' - theta') o_odd (primes: slopes
   in the field). So
       amount = -(mu' E_mu + theta' E_theta)  -/+  X,      X = theta' E_mu + mu' E_theta.
   The first part is -dE/dU, the forced amount. X is what is taken at one step and given at the next.
   - Light (mu = 0, so E_mu = 0 and mu' = 0): X = 0. Light does not take back.
   - A body at rest (E = mu, so E_mu = 1, E_theta = 0): X = theta'(U). The ruler does nothing to a body at rest,
     and yet the body must swing by the slope of the dwell angle. Near a flat field theta' goes as 1/sqrt(U).

3. Where it goes. The rule in time is linear. So the mean of two successive field values obeys the rule with the
   mean of two successive amounts as its source, and half their difference obeys it with half the difference of
   the amounts. A source (-1)^t A that is smooth in space gives the field (-1)^t (-g A / 2) at the same sites: it
   does not travel. So the swing should stay on the body, and the field outside should be that of the mean.

4. What the swing does to the body. The body reads the field with the swing in it. The flip angle at step t is
   mu(U) +/- theta(U) with U = mean +/- g X rho / 2 (rho the body's weight at the site), so the mean angle rises
   by (g/2) theta' X rho. At rest: (g/2) theta'^2 rho, about g rho / (2U) near a flat field. The body's phase
   per step rises where the body is dense: it repels itself.

`swing1016.py`, one dimension, a uniform field U0 at the start, coupling 1e-5, packets 150 sites wide, 1200 steps,
per-step rule and, from the same start, the rule that writes half the sum of two successive steps.
  light    m = 0, p = 0.1, U0 = 0.02
  rest     m = 0.2, p = 0, U0 = 0.005, 0.02, 0.08
  moving   m = 0.2, p = 0.1, U0 = 0.02

Predictions, written before the run.
S1. Light writes the same positive amount at even and at odd steps, -dE/dU per unit weight, to 1%.
S2. The body at rest writes m/L - X and m/L + X in turn with X = theta'(U): 14.0, 6.9 and 3.2 per unit weight
    for U0 = 0.005, 0.02, 0.08, to 2%.
S3. The moving body: mean -dE/dU and X = theta' E_mu + mu' E_theta of the walk's law, to 2%.
S4. The field at the body's centre swings by -g A / 2, A the swing of the amount at that site, to 1%.
S5. Four packet widths from the body the field is the same under the two rules to 1e-4 of its change.
S6. Body at rest: the phase per step is higher under the per-step rule than under the mean rule by
    (g/2) theta'^2 x (sum over sites of weight squared), to 10%. For U0 = 0.02: 5e-6 x 47.6 x 2.66e-3 = 6.3e-7.

Results (`swing1016.py`, `res_swing_g1e-05.json`, `res_swing_g1e-06.json`; `res_swing_first.json` is the first
version, kept because its faults are noted here). Amounts per unit weight, last 40 steps.

  case                    field at body   even      odd       mean (law)        swing X (law)
  light                   0.0220          +0.1902   +0.1902   0.1902 (0.1909)   0.0000 (0)
  rest, U0 = 0.005        0.0071          -11.618   +12.018   0.1997 (0.1986)   11.818 (11.743)
  rest, U0 = 0.02         0.0221          -6.364    +6.756    0.1960 (0.1956)   6.560 (6.548)
  rest, U0 = 0.08         0.0820          -2.983    +3.353    0.1847 (0.1846)   3.168 (3.167)
  moving                  0.0229          -5.538    +6.060    0.2612 (0.2612)   5.799 (5.773)

S1 held: light writes the same at both steps (0.4% from the law).
S2 wrong as I wrote it for the two weaker fields, right in substance. I gave X for the field at the start
   (14.0, 6.9, 3.2). By the time of the measurement the body's own writing had raised the field at the body from
   0.005 to 0.0071 and from 0.02 to 0.0221, and X is theta' of the field that is there: 11.82, 6.56, 3.17, within
   0.6% of the law. With a coupling ten times weaker the field hardly moves and X is 13.77, 6.87, 3.21 (law
   13.76, 6.87, 3.21).
S3 held: mean 0.2612 (0.2612), X 5.80 (5.77).
S4 held: the field at the body's centre swings by -g A / 2, ratio 1.0000 at rest and 1.009 in motion. In the
   first version I had a sign slip in the readout, and for the moving body I read the field at a site that moved
   with the body (ratio 2.0); now one fixed site.
S5 held at U0 = 0.02 and 0.08, failed at 0.005, after two repairs of my comparison. Field four widths off, the
   per-step rule (mean of two successive values) against the mean rule, difference over change: 8e-5, 5e-6, and
   1.2e-3 at U0 = 0.005; 5e-5 for the moving body; 1e-7 for light. Ten times smaller at a coupling ten times
   weaker (1.4e-4, 9e-6, 5e-7). So in the limit of weak coupling the field outside is exactly that of the mean;
   what is left is feedback: the amount depends on the field, and the field at the body has the swing in it.
   The repairs: (i) in the first version the mean rule wrote the full amount at its first step, half a swing too
   much, which went out as a one-off step of g X / 2 in the field (3 to 7% of the change): a sudden start of an
   alternating amount sends out half a swing, once. (ii) I then compared fields half a step apart (8.5e-4, the
   same at both couplings).
S6 held once the two rules are compared at the same smooth field. Phase per step, per-step rule minus mean rule,
   less mu' times the difference of the smooth field at the centre: 1.85e-6, 5.66e-7, 1.32e-7 (rest), 5.66e-7
   (moving), against (g/2) theta'^2 sum rho^2 = 1.78e-6, 5.56e-7, 1.31e-7, 5.46e-7: within 4%. Raw, the
   difference is smaller and for U0 = 0.08 negative, because the smooth fields of the two runs differ at the
   body by about 1e-6; I had not thought of that.
Conversion chance at the body's centre (coupling 1e-5): -1.2e-7 and +1.2e-7 in turn at U0 = 0.02.

The mean rule again, from the data of run 1015, with the count that suits it (the body averaged over the two
steps on either side of the field's half step): total momentum off by 7e-4 of the momentum moved in one
dimension; in three, 0.8% on the way and 0.25% at the end.

Lean (`Physics/Swing.lean`): `tick_as_source`, `chance_of_amount`, `takes_back_iff` (a negative amount is a
negative conversion chance: the site hands on more ticks than arrive); `swing_split` (the two amounts are the
forced amount minus and plus X); `mean_field_rule`, `swing_field_rule` (the mean of two successive field values
obeys the rule with the mean amount, half the difference with half the difference); `alternating_stays`,
`alternating_uniform` (a source (-1)^t A gives the standing field (-1)^t B with B + avg B = -g A).

Summary of run 1016.
- Taking back, in ticks and bits: at that step the matter site hands on more ticks than arrive, out of its bit
  share. A conversion chance below zero.
- Light never takes back. A body at rest does, by X = theta'(U): the slope of the dwell angle, which has nothing
  to do with its mass and grows as 1/sqrt(U) towards a flat field (3.2, 6.6, 11.8, 13.8 at U = 0.08, 0.022,
  0.007, 0.005).
- What is taken at one step is given at the next and stays on the body: the field there swings by -g A / 2, and
  outside the field is that of the mean.
- The swing acts back: the body's phase per step is higher by (g/2) theta'^2 rho, about g rho / (2U). It repels
  itself where it is dense.
- Writing the mean alone loses 7e-4 (one dimension) to 0.8% (three) of the momentum moved.
