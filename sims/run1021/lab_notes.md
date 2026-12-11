# Run 1021: the lone body that writes more than its mass (2026-11-17)

From the hostile read: a lone body with the ruler writes 2 to 5 times its mass (run 1017), and whether such a
body falls like any other was never tested.

Worked through before any run.

1. What the excess is. The body takes back -theta'(S + b) and gives +theta'(S - b) per unit weight in turn (S the
   smooth field at the site, b the swing). The field is lower when it gives, and theta' is larger there, so it
   gives more than it took: the excess per unit weight is (theta'(S - b) - theta'(S + b))/2, about
   g rho / (4 S^2) for a small swing (theta' = 1/sqrt(S), b = g rho / (2 sqrt(S))). Summed over the body:
   excess = g sum rho^2 <1/(4 S^2)>.
2. A lone body. S is its own field, 0.127 g A / w at the centre for a bell of width w that writes A in all. Then
   A^2 (A - m) = C / (g w) with C a number. Checked against the ten settled cases of run 1017 (before this
   run, from the stored results): C = 0.50 to 0.53 at widths 5 to 8 and 0.42 at width 12, where the run was too
   short (2.15 from the longer run gives 0.52). So C = 0.51, and for a small mass A tends to (0.51 / (g w))^(1/3):
   what a lone body at rest writes is then set by its width and the coupling, not by its mass.
3. In a field from elsewhere. If the field around the body is S0, much deeper than its own, the excess is
   g sum rho^2 / (4 S0^2) = 0.0056 g / (w^3 S0^2) for a bell. It falls as the square of the field around it.
4. What it does to the fall. The flip changes the body's momentum by minus the slope of the angle times the
   overlap times the gradient of the field; averaged over two steps that is (amount written) x (gradient of the
   smooth field). The body's own swing gives no net force on itself (a total gradient). The body's speed for a
   given momentum is that of the walk and does not change at this order. So a body with an excess gains
   momentum, and speed, faster than a body of its mass in the same field, by the factor amount over mass.
   That is not general relativity: there all bodies fall alike.

`lone1021.py`.
  ambient   the body held fixed (run 1017), width 6, g = 0.3, m = 0.3, in a uniform field U0 = 0.01 to 0.08
  fall      the walk of run 1017 (flip angle 1.2, width 7, coupling 0.0275, reading the arriving field) in a
            field given from outside, 3e-4 + 1e-4 sin(2 pi x / 128), with the body where the slope is steepest;
            its own field by the rule in time. 30 steps without the swing, 30 in which it rises, 45 at full.

Predictions, written before the run.
H1. ambient: the excess over the mass is 0.0056 g / (w^3 m S^2) with S the smooth field at the centre, to 30%
    (the field is not uniform over the body), and falls by a factor 3.5 to 4.5 for each doubling of S.
H2. fall: in both parts of the run the body gains momentum at (amount written, mean of two steps) x (slope of
    the field at the body), to 3%.
H3. fall: with the swing at full the amount is 1.3 to 2.0 times the amount without it, and the gain of momentum
    is larger by the same factor (to 3%).
H4. fall: the acceleration of the body's centre is larger by the same factor, to 15%.

Results (`res_fall.json`, `res_ambient.json`).

ambient (body held fixed, width 6, g = 0.3, m = 0.3; excess over the mass against 0.0056 g / (w^3 m S^2)):
  U0 = 0.01   S = 0.0124   excess / mass 0.192    formula 0.169   ratio 1.14
  U0 = 0.02   S = 0.0220                 0.058            0.053         1.08
  U0 = 0.04   S = 0.0419                 0.0157           0.0148        1.06
  U0 = 0.08   S = 0.0818                 0.0040           0.0039        1.04
H1 held: within 14%, and the excess falls as the square of the field (by 4.3, 4.1, 4.1 per doubling).

fall (the walk in a field from outside; steps 70 to 104, the swing at full strength).
- Step by step the body's gain of momentum equals the sum over sites of (forced amount of that step) x (slope
  of the field read there) to 1.4e-16, where the largest gain in a step is 2.7e-4. This is `Momentum.flip_mom`
  seen in the walk. The gain alternates in sign from step to step and is 40 times its mean.
- The same body with no field of its own (coupling 0): forced amount 1.2796, gain of momentum 5.87e-6 per step,
  acceleration of the centre 2.159e-6.
- With its own field (coupling 0.0275): forced amount 1.6879, gain 7.79e-6, acceleration 2.832e-6.
- Own field over none: forced amount 1.319, gain of momentum 1.327, acceleration of the centre 1.312.
So the body with its own swinging field falls about a third faster than the same body without one, in the
same field from outside, and by the factor by which it writes more.

H2 wrong as I wrote it. "Amount x slope at the body" needs two corrections: the slope has to be weighted over
   the body (the field from outside is a sine; over a body 7 sites wide its slope averages to 0.943 of the
   value at the centre), and the amount has to be the forced amount, not what is written while the swing is
   switched off. With both it is not 3% but exact, step by step.
   A fault of mine on the way: I first fitted the momentum over all steps. It jitters from step to step by 40
   times the mean gain, so a straight fit over a short window is off by a quarter. Even and odd steps are now
   fitted apart.
H3 wrong as I wrote it, right against the proper baseline. With the swing the amount written is 1.42 times the
   amount without (inside my 1.3 to 2.0), but the gain of momentum rose by 1.33, not by the same factor: the
   body without the swing in its field already has a forced amount of 1.28, not 1.19 (the spread of its
   momenta adds to it through the ruler). Against the same body with no field of its own: 1.319 and 1.327.
H4 held: acceleration 1.312 against 1.319.
In the first 30 steps (own field still building up) the fits are not steady and I do not use them.

Summary of run 1021.
- The excess is understood: g x (sum of weight squared) / (4 S^2) per body, S the smooth field at the body.
  For a lone body that gives A^2 (A - m) = 0.51 / (g w): what it writes is set by its width and the coupling
  when its mass is small. In a field from elsewhere the excess falls as the square of that field (19% at
  S = 0.012, 0.4% at S = 0.08, for width 6, g = m = 0.3).
- A body with an excess falls faster than the same body without, by the factor of the excess: 1.31 to 1.33
  measured for 1.32. In the model as it stands not all bodies fall alike.
- Why: with two flip angles in turn the amount is not linear in the field; the swing of the body's own field,
  read back by the body, raises what it writes (and with it the force on it) but hardly its inertia.
