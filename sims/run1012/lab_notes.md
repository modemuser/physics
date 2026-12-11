# Run 1012: a walk with whole steps that feels the ruler, in one dimension (2026-11-17)

Run 1011 had the clock only: with whole steps a step is one site, so the ruler cannot shorten it. The way out, known
for quantum walks (Di Molfetta, Brachet and Debbasch 2013): let the flip angle differ from one step to the next,
mu + theta at even steps and mu - theta at odd ones. The part theta flips and flips back; a share of the amplitude
goes there and back and is where it was after two steps. `Source.two_angle_dispersion`: the phase per step obeys
sin^2 E = sin^2 mu cos^2 p + cos^2 theta sin^2 p, for small values E^2 = mu^2 + cos^2 theta p^2: mass mu, light
at cos theta sites per step. With mu = 0 it is light slowed down and still without mass.

Paper I's body has E = N sqrt(m^2 + p^2/L^2). So: mu = m N (clock), cos theta = N/L (clock over ruler), with
N = (1 - U/2)/(1 + U/2), L = (1 + U/2)^2.

Two technical points, both decided before the run.
- theta = arccos(N/L) has an infinite slope at U = 0 (theta goes as 2 sqrt(U)). The run uses
  cos theta = c0 N/L with c0 = cos 0.05 = 0.99875, so that light in a flat field already runs at c0 sites per step,
  not at one. The field itself runs at one. This is a regularisation and a real open point: a field that is exactly
  flat leaves no room for the square root.
- The writing. For two steps together the forced amount is -dE_2/dU = -(theta_e' ov_e + theta_o' ov_o), with ov the
  overlap of the right and left amplitude before the even and before the odd flip. Taken step by step the two terms
  are large and of opposite sign, and since even and odd steps feed different colours of the field's checkerboard
  that would drive the two colours apart. So the body writes, at every step, half the sum of the last two steps.

`ruler1012.py`:
  free    no field, uniform angles: the packet's speed against dE/dp
  given   a given field with a constant slope, the body does not write: its gain of momentum against -dE/dU x slope
  joined  a pulse of light (p = 0.3) and a body at rest (m = 0.2), 3000 sites apart, the field made by what they write

Predictions, written before the run.
K1. free: the centre moves at dE/dp of the dispersion above to 1e-3, for (mu, theta, p) = (0, 0.3, 0.2),
    (0, 0.3, 0.5), (0.1, 0.3, 0.1), (0.1, 0.05, 0.1).
K2. given: the gain of momentum per step is -dE/dU x slope to 1%, for a body at rest (m = 0.1), a moving body
    (m = 0.1, p = 0.1) and light (p = 0.3). Light gains 2.0 x p x slope (to 3%, the field being 0.05): it falls
    twice as fast as a slow body of the same energy.
K3. joined: with the pair rule the total momentum (pulse, body, field) is constant to 1e-3 of the momentum
    exchanged, and the energy to 1e-4 of the field's energy. If the bodies write only the clock part (so light
    writes nothing but still feels the field), the total momentum changes by more than half of what the pulse gains.

Results.
- K1 held (`res_free.json`): speed over dE/dp = 1.00000, 1.00000, 0.99979, 0.99979. Light with theta = 0.3 runs at
  0.954 and 0.943 sites per step (cos theta = 0.955) and has no mass.
- K2 held (`res_given.json`): gain of momentum over -dE/dU x slope = 1.0007 (at rest), 0.9999 (moving),
  1.0000 (light). In units of slope x energy: 1.001 at rest, 1.47 for the moving body (speed 0.70), 2.03 for light.
- K3 (`res_joined.json`): held for the clock-only writing (the total changes by 100% of what the pulse gains: light
  feels the body and writes nothing). For the pair rule the total momentum is constant to 1.5e-3 of the momentum
  moved (I said 1e-3) and the energy to 1.5e-4 against a field energy of 0.115, that is 1.3e-3 (I said 1e-4).
  But the run did not test what I meant it to. The field of the pulse cannot outrun the pulse by much, so the body
  3000 sites ahead felt nothing before the end (its momentum: -0.0003). What the run shows is the pulse and its own
  field: the pulse loses a fifth of its momentum (0.300 -> 0.239) to the field it makes (+0.0615), slows to 0.8
  sites per step in a potential of 0.11, and the sum stays constant.

Second joined case (`joined2`): a weaker pulse (p = 0.1) starts 1000 sites behind the body and passes through it;
2400 steps. Prediction (before the run): pair rule: total momentum constant to 3e-3 of the largest momentum moved;
after the pulse has passed, the body moves after it, with a momentum of order 5e-3. Clock-only writing: the total
changes by about as much as the pulse gains or loses to the body.

Results, second joined case (`res_joined2.json`, and `res_joined2_g2.5e-5.json` with a coupling four times weaker).
- Pair rule: the total momentum changes by 5.7e-3 of the momentum moved (I said 3e-3); with the weaker coupling by
  9.3e-3. So the error does not fall with the field: it comes from the rule, not from the strength. The pair rule
  subtracts two large terms (the slope of theta is 20 to 40 near a flat field) taken one site apart.
- The body's momentum after the pulse has passed: -0.0026 at step 1600, -0.0014 at step 2400. It is being pulled
  after the pulse but has not turned positive within the run; my "+5e-3" was wrong for this length of run.
- Clock-only writing: 100% again.

A better rule, seen after these results. The energy depends on the ruler only through c p, with c = N/L the speed
of light. So c dE/dc = p dE/dp, and p dE/dp is the phase per site times the net weight moving right (run 1010).
The forced amount is then
    s = m x (overlap of the two amplitudes) / ruler            [one bit per flip, over the ruler]
      + (-c'/c) x (phase per site) x (weight right - weight left)   [per site crossed; -c'/c = 2 in a weak field]
This is "the mass per beat and twice the momentum per site crossed" of `Source.beats_and_crossings`, read locally.
It has no large terms and no infinite slope at a flat field, so light can run at exactly one site per step where
the field is flat (c0 = 1).
Prediction (before the run), rule `cross`, c0 = 1, second joined case: total momentum constant to 2e-3 of the
momentum moved at g = 1e-4, and better at g = 2.5e-5.

Results, rule `cross` (c0 = 1). Prediction wrong on both counts. Total momentum constant to 5.8e-3 of the momentum
moved at g = 1e-4 and 9.9e-3 at g = 2.5e-5 (second case), 2.3e-2 in the first case (p = 0.3). At p = 0.1 it agrees
with the pair rule to a few per cent of the error itself (5.7e-3, 9.3e-3). Energy: 4.7e-5 and 3.3e-5 against field
energies 3.4e-2 and 9.5e-3.

Reading. Two different ways of writing give the same error at p = 0.1, so the error is not in the writing. The
absolute drift goes as about the square root of the coupling (7.1e-5 at g = 1e-4, 3.7e-5 at g = 2.5e-5). The square
root is in the mechanism: dwelling slows light by the square of the angle (cos theta), so the angle has to go as
2 sqrt(U), and where the field is nearly flat (ahead of every front) the angle changes abruptly. The walk does not
respond smoothly there. At p = 0.3 the `cross` rule is worse than the pair rule (2.3e-2 against 1.5e-3) because it
uses c dE/dc = p dE/dp, which the lattice walk obeys only to order p^2.

Summary. The two-angle walk does feel the ruler with whole steps: light is slowed without mass (proven dispersion),
and in a given smooth field the gain of momentum is right to 0.1%, light falling 2.03 times as fast as a slow body
of the same energy. Joined to the field it conserves momentum to between 0.2% and 2%, not to 5e-6 as with the clock
alone, and not better for weaker fields. A whole-step walk that feels the ruler smoothly is not found. One way out
would be light that already dwells in a flat field (then the response is linear), but then light and the field run
at different speeds. Not pursued; for us.

## Added 18 Nov: is the square root the whole trouble? (`joined2` with a background field)

Diagnosis so far: the walk responds badly only where the field is exactly flat, because the angle goes as
2 sqrt(U) there. Test: the second joined case again, with a uniform field U0 = 0.02 everywhere at the start (a
uniform field is a solution of the rule in time), no regularisation (c0 = 1). Then the angle is smooth in the
field: theta(U0 + dU) = 0.28 + 3.5 dU.
Prediction (before the run): with the background the total momentum is constant to better than 1e-3 of the
momentum moved at g = 1e-4, and the error falls at least in proportion to the coupling (g = 2.5e-5: below 3e-4).

Results with the background field U0 = 0.02 (`res_joined2_g*_U0.02.json`). Prediction wrong.
  g          largest change of the total / momentum moved     at the end
  1e-4       4.4e-3                                           0.8e-3
  2.5e-5     4.8e-3                                           (about 1e-3)
  6.25e-6    5.0e-3                                           2.0e-3
The error does not fall with the coupling and is the same with and without the background (without: 5.7e-3 at
1e-4, 9.3e-3 at 2.5e-5). So the square root at a flat field is not the main cause; it explains at most the rise at
weak coupling without a background. Looking at the record in time: the total momentum is off by about 0.4% of
the momentum moved while the pulse overlaps the body (steps 600 to 1300) and comes back to within 0.1 to 0.2%
after the pulse has left. Three ways of writing give this to four digits: by pairs of steps, per flip and per site
crossed with the overlap averaged over two steps, and the same without the averaging (`cross1`). So it is not in
the writing and not a lag of one step, which I had guessed. A deviation that returns after the encounter points to
something left out of the count of momentum during the overlap, not to momentum lost. Not identified.
