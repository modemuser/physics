# Run 1019: two bodies with retardation and the label (2026-11-17)

Box W20 (b): two bodies, the field with retardation and the vector label, against general relativity's
acceleration of body 1 released from rest, (m2/r^2)(1 - 4 m2/r - 5 m1/r) towards body 2 (harmonic coordinates),
and the conservation of momentum.

What is run. Two point bodies on a line, as in run 1008, but with the field that the papers give a moving body:
- the potential of body b at body a is the retarded one of section 4 of paper II, sigma/(R (1 - n.v)) taken at
  the retarded time (the form of Lienard and Wiechert), with sigma what body b writes;
- the label field is the same with sigma v in place of sigma (paper II, section 6), read as g_0i = -4 L_i;
- body a moves by paper I's energy with the label as the time-space part of the metric:
  H = N(U) E(p / psi^2) + 4 L p / psi^4, psi = 1 + U/2, N = (2 - psi)/psi, E = sqrt(m^2 + q^2);
- each body writes the forced amount, sigma = -dH/dU (section 7).
No self-field (point bodies), no radiation reaction. The bodies are held at rest until t = 0, so that the static
field is in place, and then released. Delay equations, integrated with a fixed step (r/4000) and the stored
history of both bodies; the derivatives of the retarded fields are taken in closed form.

What general relativity says for this set-up, worked out before the run. The formula with -5 m1/r holds once
body 1 feels the field of body 2 as it falls. For a time r after the release it does not: the news that body 2
has started to move has not arrived. Then the field at body 1 is the static one, and
   a1 = (N / psi^6) sigma2 / r^2 = (m2/r^2)(1 - 4 m2/r - m1/r):
the -m1/r is body 2 writing less in the potential of body 1. After the news has arrived, the label field of
body 2 changes in time at body 1; its velocity enters body 1's velocity as 4 L, and 4 dL/dt = 4 m2 a2 / r is
-(m2/r^2)(4 m1/r). On the line between the bodies the retardation of the potential itself adds nothing at this
order. So -1 - 4 = -5. And with the weights (1 - m_b/r) of the conserved momentum at this order, the two
accelerations balance exactly when the coefficient of the body's own mass is that of the other mass minus one.

Predictions, written before the run. a1 r^2/m2 - 1 = c_o m2/r + c_s m1/r, fitted over mass pairs with
m/r between 1e-3 and 4e-3.
T1. Before the news arrives (0.2 r < t < 0.8 r): c_o = -4 and c_s = -1, each to 1%.
T2. After (1.5 r < t < 2.5 r), compared at the positions and velocities of that moment: c_o = -4 and c_s = -5,
    each to 2%. The acceleration agrees with the full two-body formula of general relativity at this order
    (velocity terms included) to 1e-5 of the Newtonian value, which is the size of the next order.
T3. Without the label: c_s = -1 after as well.
T4. The conserved momentum of general relativity at this order, sum of m_a v_a (1 + v_a^2/2 - m_b/r), changes
    after the news has arrived by less than 1e-5 of m1 a1 per unit time (it is zero at this order); without the
    label by 4 (m1/r - m2/r) m1 m2 / r^2, which is not zero for unequal bodies.

Results (`res_twobody.json`). Coefficients fitted over six mass pairs at three scales.

With the label, after the news has arrived (1.5 r < t < 2.5 r, at the positions and velocities of the moment):
  m/r              other mass   own mass    |a1 - general relativity| / Newtonian   rate of the momentum
  1e-3 to 4e-3     -4.0036      -4.8654     9.3e-4                                  3.5e-4
  3e-4 to 1.2e-3   -4.0014      -4.9592     8.4e-5                                  3.2e-5
  1e-4 to 4e-4     -4.0005      -4.9864     9.3e-6                                  3.5e-6
The own-mass coefficient goes to -5 in proportion to the mass (0.135, 0.041, 0.014 short), and the difference
from general relativity and the rate of the momentum fall as the square: the next order.
Before the news has arrived (0.2 r < t < 0.8 r), with the distance to where the other body was held:
  other mass -3.961, -3.988, -3.996; own mass -0.9945, -0.9983, -0.9994: to -4 and -1.
Without the label, after: own mass -0.9815, -0.9944, -0.9981 (to -1); difference from general relativity
1.7e-2, 4.9e-3, 1.6e-3 and rate of the momentum 1.2e-2, 3.6e-3, 1.2e-3 (first order, not falling as the
square): for the pair 4:1 that is 4 (m1/r - m2/r), as predicted.

T1 wrong as I wrote it. Taken with the separation of the moment the own-mass coefficient before the news is
   -1.27, not -1: body 1 sees body 2 where it was held, and body 2 has meanwhile come closer by m1 t^2 / (2 r^2).
   Step by step the coefficient is -1 - (t/r)^2. With the distance to where body 2 was held it is -1 (-0.9994).
T2 held in the limit and not at the masses I named: at m/r of 1e-3 to 4e-3 the own-mass coefficient is 2.7% off
   (I said 2%) and the difference from general relativity 9e-4 (I said 1e-5); I had the size of the next order
   wrong by a factor of about thirty (its coefficients are large). At m/r of 1e-4 to 4e-4: -4.986 and 9e-6.
T3 held: without the label the own-mass coefficient stays -1.
T4 held at the smallest masses (3.5e-6) and without the label (4 (m1/r - m2/r)).

One more, predicted before its run (`twobody1019.py coefficient`): with a number lam in place of the 4 of the
label, the own-mass coefficient after the news is -1 - lam, and the momentum changes at the rate
(4 - lam)(m1/r - m2/r) m1 m2 / r^2. So momentum is kept at this order only for lam = 4.
T5. lam = 2 and 6 at m/r of 1e-4 to 4e-4: own mass -3 and -7 to 1%; rate of the momentum for the pair 4:1
    (m1/r - m2/r = 3e-4): +6e-4 and -6e-4 to 5%.

Result, coefficient (`res_coefficient.json`), m/r of 1e-4 to 4e-4, after the news has arrived:
  lam = 2    other mass -4.0014   own mass -2.9924   rate of the momentum, pair 4:1: +6.04e-4
  lam = 4               -4.0005            -4.9864                                   +3.5e-6
  lam = 6               -3.9992            -6.9799                                   -5.97e-4
T5 held: own mass -1 - lam, rate (4 - lam)(m1/r - m2/r).
Lean: `Source.two_body_balance`, `label_four` (the first-order rate of the momentum is (4 - lam)(x1 - x2); it
vanishes for unequal bodies exactly at lam = 4).

Summary of run 1019.
- Two point bodies with the retarded potential, the label and the forced amount fall as in general relativity
  at first post-Newtonian order once each has news of the other's fall: coefficients -4 (other mass) and -5
  (own mass), reached in proportion to the mass; the difference from the full formula falls as the square
  (9e-6 of the Newtonian value at m/r of 1e-4 to 4e-4).
- Before the news arrives the own-mass coefficient is -1 (with the distance to where the other body was held).
  Four of the five come from the label of the other body as it falls. Without the label: -1, and momentum is
  not kept at first order.
- The 4 of the label is the value that keeps the momentum of two falling bodies. In the papers it was fixed by
  asking that matter in uniform motion look like a boosted copy of matter at rest; this is a second, separate
  reason.
- What this run is not: bodies with an extent, on the lattice, with their own field. Point bodies, no self-field.
- Predictions: T3, T5 held; T4 held at the smallest masses; T2 held in the limit and not at the masses I named
  (I had the next order too small by a factor of about thirty); T1 was wrong as written (I compared at the
  separation of the moment; the body sees the other where it was held).

Correction (17 Nov, after the hostile read; see run 1020). The last conclusion above is wrong. The momentum I
followed in T4 and T5 is general relativity's expression. The model's own momentum, the sum of the canonical
momenta of the two bodies, is sum m v (1 + v^2/2 + (3 - lam) m_b / r) at this order; it is kept for every lam
(measured: rate -3.9e-7 at lam = 2, 4, 6) and equals general relativity's expression only at lam = 4. So the
run does not give a second reason for the 4. `Source.two_body_balance` and `label_four` are removed. And the run
as a whole is a check that the pieces fit: at this order they are those of general relativity in harmonic gauge
by construction, and only the two coefficients at rest are tested (the velocity terms are below the residual).
