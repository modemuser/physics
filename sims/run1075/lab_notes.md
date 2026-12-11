# Run 1075: the clean test of the energy: the body's energy from the step itself (19 Nov 2026)

Why: run 1074 left it open in three dimensions whether the remainder of the energy is my reading of the body's
energy off overlaps. Yes, the clean test; and keep in mind it may be something real.

Setup: one dimension, 384 sites, the adopted step with the dwell sign the parity of the site, m = 0.2, a packet
of width 20 on both sublattices, reading C U and writing C s (a site with its two neighbours), background 0.002,
g = 3e-7, a bump of the field (50%) 80 sites away, of width 30 (slow) and 10 (fast); 300 steps.
At every tick the step T(C U(t)) is built as a matrix and brought to diagonal form (Schur); H(t) = i log T with
phases in (-pi, pi]; the body's energy during tick t is eps(t) = <psi(t)| H(t) |psi(t)>.
Total: eps(t) + Q(t+1/2)/(4g) - a(t)/2, a(t) = sum w(t)(U(t+1) - U(t)).
The one approximate piece, measured by itself: r(t) = [eps(t) - eps(t-1)] + [a(t-1) + b(t)]/2 with
b(t) = sum w(t)(U(t) - U(t-1)): the exact change of the body's energy at the boundary of two ticks, against
minus the mean of the two ticks' amounts times the field's change. The total changes by the sum of r.

Predictions, before the run:
- X1. Slow bump: the total is constant to better than 1e-6 of the body's change.
- X2. Fast bump: the remainder is larger, by about ten (second order in time).
- X3. No steady drift: the sum of r comes back when the field stops changing.
- X4. The overlap reading differs from eps by a nearly constant amount (the third cumulant over six).
If the sum of r drifts steadily: something real in the count.

## First results (256 sites, 200 steps; the first try on 384 sites was cut off by the ten-minute limit)

| bump | body's change | total, energy from the step | total, overlap reading | weight in the other branch | reading minus energy from the step |
|---|---|---|---|---|---|
| slow | 5.80e-5 | 4.0e-7 (6.9e-3) | 2.1e-9 (3.6e-5) | 6.2e-6 | -1.4e-5 |
| fast | 5.45e-5 | 4.2e-8 (7.7e-4) | 4.1e-10 (7.5e-6) | 6.2e-8 | -1.1e-7 |

X1 FAILED: the energy "from the step" holds worse than the overlap reading. My definition was wrong: I took
H = i log T with phases in (-pi, pi]. The step with the sign by site has, for every phase E, also -e^{-iE}: the
same body in the other half of its tick (`tick_tock_eigen`: lambda and -lambda both solve lambda^2). The log
gives that part the phase E - pi, an energy of about -2.9, and the body has 6e-6 (slow) or 6e-8 (fast) of its
weight there (it was prepared for the uniform background; the tail of the wide bump reaches it). Its changes
swamp everything, and the two cases differ by the same factor of 100 in weight and in error.
Second attempt: the energy from two ticks, E = -arg(lambda^2)/2, which is the same for lambda and -lambda.
Predictions X1 to X4 unchanged.

## Second results (energy from two ticks, E = -arg(lambda^2)/2)

| bump | body's change | total, energy from the step | total, overlap reading | weight at negative energy | largest r in one step |
|---|---|---|---|---|---|
| slow | 5.78e-5 | 4.1e-7 (7.1e-3) | 2.1e-9 (3.6e-5) | 6.2e-6 | 2.5e-7 |
| fast | 5.46e-5 | 1.7e-8 (3.1e-4) | 4.1e-10 (7.5e-6) | 5.6e-8 | 1.6e-8 |

- X1 FAILED again: with the energy from the step the total changes by 7e-3 and 3e-4 of the body's change; the
  overlap reading holds 40 to 200 times better.
- The sum of r (slow): -8.6e-8, +5.7e-8, +5.3e-8, -8.9e-8, -2.2e-7, -3.4e-7 at steps 30 to 199: it goes back and
  forth and has not come back by the end. (fast): +5e-10, -1.5e-8, -3e-9, -6e-10, -6e-9, +7e-11: it comes back.
  X3 is open for the slow case.
- X2 FAILED in direction: the fast bump has the smaller remainder. What the two cases differ in by a factor 100
  is the weight of the body at negative energy (6.2e-6 against 5.6e-8; the body was prepared for the uniform
  background and the tail of the wide bump reaches it), and the remainders differ by 16 to 24: about the square
  root of that factor, the size of the amplitude there.
- X4: the reading minus the energy from the step is +4.7e-6 to +5.1e-6 (slow), a few 1e-9 (fast): the negative
  energies count in the mean with -E and hardly in the phase of the overlap.

What this shows, as far as it goes: the mean of H over the whole body and the phase of the overlap are two
different energies once the body has a part at negative energy. The count with the tick's amounts balances the
second to 1e-5 and the first only up to a term that goes with the amplitude of that part: the amount at a tick
boundary against the mean of the two ticks' amounts, which differ by the terms that mix the two signs of the
energy and go back and forth (in Dirac's equation: the trembling motion). Momentum uses the tick's amounts and
is exact; an exact energy would need the amounts at the boundaries. Not shown: that this term stays bounded;
whether a body with no part at negative energy keeps none in a changing field.

Per we (19 Nov, "is this the right approach?"): no more runs on this point. Next: the balance as a theorem,
with this term standing in it.
