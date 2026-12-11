# Run 1072: a conserved energy for body and field? (19 Nov 2026)

Why: on 19 Nov we : the gravity shortcut (Lovelock, or the bootstrap) needs conserved energy and momentum of
bodies and field. Momentum is exact. Energy: none for a step with a dwell flip (dynamics.tex, "What is not
built"). The step is now the same at every tick (the body on both sublattices).

Field: with A the mean over the neighbours and U(t+1) + U(t-1) = 2 A U(t) + 2 g w(t),
Q(t+1/2) = sum [U(t+1)^2 + U(t)^2 - 2 U(t+1) A U(t)] obeys Q(t+1/2) - Q(t-1/2) = 2 g sum w(t) (U(t+1) - U(t-1)),
exactly, for any w. E_field = Q/(4g).
Body, candidate: E_body(t+1/2) = -Im <psi(t) | psi(t+1)>. For a step T that does not change this is
-Im <psi|T|psi>, constant, and equal to sin(phase per step) for a state of one phase. Second candidate:
-arg <psi(t)|psi(t+1)>.

Setup: one dimension, the adopted step with the dwell sign the parity of the site, m = 0.2, a packet of width 40
on both sublattices; the body reads C U and C s is written, C = a site with its two neighbours; background
0.002; a bump of the field (50%, width 60) 200 sites from the body, which splits and passes over it; 3000
steps; couplings g = 1e-6, 3e-7, 1e-7.

Predictions, before the run:
- E1. E_body + E_field is constant to between 1e-3 and a few times 1e-2 of the largest change of E_body. Not to
  rounding: time comes in whole ticks, the body's energy follows the field's change over one tick and the
  field's energy the change over two.
- E2. The error falls with the coupling (roughly in proportion).
- E3. The arg form is no better than the Im form.

## Results (3000 steps; the body's energy changes by about 1e-4)

| g | Im form: largest change of the total / body's change | body's change over field's | arg form: largest change | body's change over field's | arg form: total at steps 750, 1500, 2250, 2999 minus start |
|---|---|---|---|---|---|
| 1e-6 | 2.0e-2 | 0.97995 | 3.6e-3 | 0.99995 | +7.2e-9 +6.4e-9 +6.5e-9 +6.4e-9 |
| 3e-7 | 2.2e-2 | 0.98015 | 4.7e-3 | 1.00017 | -5.8e-9 -6.1e-9 -6.1e-9 -6.1e-9 |
| 1e-7 | 2.2e-2 | 0.98086 | 4.7e-3 | 1.00094 | -9.6e-9 -9.6e-9 -9.6e-9 -9.6e-9 |

- E1 held for the Im form (2%). But the 2% is one factor: the body's Im-energy changes by 0.980 of the field's
  change, and cos(0.2) = 0.98000, the cosine of the body's phase per step. sin(E) changes by cos(E) dE. So the
  energy of the body is the phase E, not sin E. With the Im form the total also drifts steadily, in proportion to
  g (2.4e-6, 6.9e-7, 2.0e-7 over the run): the body's own field keeps growing in one dimension and energy keeps
  flowing.
- E3 FAILED: the arg form is five times better at its worst and far better over the run. With it the body's
  change is 0.99995 to 1.0009 of the field's, and after the first 750 steps the total sits still to 1e-10
  (6.4e-9, 6.5e-9, 6.4e-9): no drift. Its largest change, 0.4% of the body's change, happens in the first
  750 steps, while the bump splits and passes; after that it does not come back.
- E2: the steady drift of the Im form goes as g (held); its 2% does not (it is the cosine).
- Negative share of what is written through the box: 1.4e-8.

So: E_body = the phase per step, -arg <psi(t)|psi(t+1)>, plus E_field = Q/(4g), has no drift and comes back to
within 5e-5 of the body's change; it is not constant to rounding: 0.4% while the field changes quickly. Not
looked into: whether that 0.4% is the centring in time (body between t and t+1, field between t and t+1 with
the source of step t) or the phase of a packet not being the mean of its phases. One dimension; one body.

## Second part: the count at one instant (`count1072.py`)

Time comes in whole ticks, but picture a tick as once round a circle; the in-between values exist
for calculation. That is the generator of the step, T = exp(-iH): the body's energy is the phase per step (as
found above); the amount of a step is the mean over the tick of the instantaneous amount; and with the field
held during a tick the body's energy changes only at the boundaries of ticks, by
<psi| H(U(t+1)) - H(U(t)) |psi>, about -(w(t) + w(t+1))/2 . (U(t+1) - U(t)) summed over the sites.
The field's energy changes by w(t) . (U(t+1) - U(t-1))/2. With a(t) = sum w(t) (U(t+1) - U(t)) the two together
change by (a(t) - a(t-1))/2, so E_body + E_field - a(t)/2 should be constant. a(t) vanishes when the field does
not change, which is why the total came back.

Prediction, before the run: with -a(t)/2 the largest change of the total falls from 4e-3 of the body's change to
below 1e-4.

### Result

| g | body's energy changes by | total, largest change (of that) | with -a/2 (of that) |
|---|---|---|---|
| 1e-6 | 1.207e-4 | 4.3e-7 (3.6e-3) | 4.8e-11 (3.9e-7) |
| 3e-7 | 9.15e-5 | 4.2e-7 (4.6e-3) | 4.7e-11 (5.1e-7) |
| 1e-7 | 9.00e-5 | 4.1e-7 (4.6e-3) | 4.7e-11 (5.2e-7) |

Held, by far: the wandering falls by four orders of magnitude, to 4e-7 to 5e-7 of what moves (I said below 1e-4).
What is left is 5e-11 in absolute size, with the field's energy of order tens: close to rounding. It has a small
steady part (-2.0e-11, -8.3e-12, -4.9e-12 at the end for the three couplings), which I have not looked into.

So in one dimension, for one body joined to its field through a site with its neighbours:
  E = (phase per step of the body, -arg <psi(t)|psi(t+1)>) + Q(t+1/2)/(4g) - (1/2) sum_x w(t) (U(t+1) - U(t))
is constant to 5e-7 of the energy that moves. The last term is the count at one instant, as the half-step was
for momentum in run 1015. Not done: three dimensions; two bodies; a proof; whether the remainder is rounding.
