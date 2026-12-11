# Run 1020: checks called for by the hostile read of paper II (2026-11-17)

The referee's report (17 Nov) is in the main lab notes. Three of its points can be settled by short runs.

1. Paper II adopts the rule that the body reads the field that arrives, but every one-dimensional run was made
   with the field at the site. Here the one-dimensional runs again with the arriving field (in one dimension the
   mean over the two neighbours), the amount -theta'(V) o, and the field's momentum counted through the mean.
2. The two-body run 1019 used one step size. Here with half the step.
3. The speed of the three-dimensional walk along a body diagonal, in both senses, from its proven law.

Predictions, written before the runs.
F1. One dimension, arriving field: total momentum constant to 1e-11 of the momentum moved, for the two bodies
    with the clock alone (at rest and in motion) and for the pulse passing through a body with the ruler.
F2. One dimension, arriving field, the body at rest in a field of 0.02 and the moving body: the two amounts
    follow the law of run 1016 to 0.6%; the field at the centre swings by -g A / 2 to 1e-3; the phase per step
    is higher than with the mean rule by (g/2) theta'^2 sum rho^2 to 5%, once the two are compared at the same
    smooth field.
F3. Run 1019 with half the step: the fitted coefficients (other mass, own mass) change by less than 1e-3.
F4. The referee's figures for the diagonal: group speed of light with theta = 0.3 at |p| = 0.5 along a body
    diagonal 1.08 in one sense and 0.71 in the other; along an axis 0.94 in both.

Results (`res_momentum.json`, `res_swing.json`, `res_step.json`, `res_diagonal.json`, `res_canonical.json`).
F1 held. Arriving field, one dimension, field counted through the mean: clock at rest 1.4e-12, in motion
   5.4e-12, ruler (pulse through a body) 4.5e-13. Counted as in run 1015 (without the mean): 1.5e-8, 2.0e-6,
   4.4e-6.
F2 held. At rest: written -6.3638 and +6.7558 (law: mean 0.1956, swing 6.5475; measured 0.1960, 6.5598); the
   field read swings by -g A / 2, ratio 0.9999; phase per step higher by 5.66e-7 against 5.56e-7. Moving:
   mean 0.2612 (0.2612), swing 5.799 (5.773), ratio 0.989, 5.66e-7 against 5.46e-7.
F3 held. 4000 and 8000 steps per r: other mass -4.00048 and -4.00048, own mass -4.98637 and -4.98637.
F4 held: light with theta = 0.3 at |p| = 0.5: axis 0.9431 in both senses, face diagonal 0.9129 in both, body
   diagonal 0.7050 in one sense and 1.0758 in the other (long waves 0.9553). With theta = 0: 1.0000, 0.9676,
   0.7451 and 1.1436.

Not predicted, run because the referee's first finding required it (`canonical`): the model's own momentum, the
sum of the two bodies' canonical momenta, for masses 4e-4 and 1e-4 after the news has arrived:
  label coefficient 2: rate -3.9e-7 of m1 m2 / r^2;  general relativity's expression +6.0e-4
  label coefficient 4:      -3.9e-7;                                                   +3.5e-6
  label coefficient 6:      -3.9e-7;                                                   -6.0e-4
So the model's own momentum is kept (to second order) whatever the coefficient, and the referee is right: what
I measured in run 1019 (T4, T5) was general relativity's expression, which is the model's own only at 4. My
conclusion there, that the 4 is forced by momentum, was wrong.
