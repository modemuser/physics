# Run 1022: another way to carry the ruler (2026-11-17)

Look for a way to carry the ruler that does not have the trouble of the two flip angles (the taking back
that grows as the field goes flat, the excess of a lone body, bodies that do not fall alike).

Where the trouble comes from. With the angles mu + theta and mu - theta in turn, the dwell part theta is a flip
about the same axis as the mass flip. A body at rest has the full overlap for that axis, so its amount per step
is -/+ theta'(U) x 1, and theta' goes as 1/sqrt(U). Light has no such term, because for light the overlap is
itself proportional to sin(theta) and changes sign with the step: theta' sin(theta) is the slope of the clock
over the ruler, which is smooth.

The candidate (found by trying, on plane waves in one dimension; exploratory, not predicted):
  one step = half the mass flip, the dwell flip, the other half of the mass flip, the move.
  - The mass flip is as before (it turns the two movers into each other), by the angle mu = m x ruler.
  - The dwell flip turns them into each other the other way round (about the second axis that the move leaves
    free; in the quaternion form of `Dirac3.lean`, with the imaginary unit), by +theta and -theta in turn, with
    cos(theta) = clock over ruler as before.
What the plane waves show (scratch calculations, repeated below as part of the run):
  - The law, one dimension, exact: sin E = cos(theta) x sin E0, with E0 the phase per step of the walk without
    dwell, cos E0 = cos(mu) cos(p). The dwell slows everything by the clock over the ruler. For small values
    E = (N/L) sqrt(m^2 L^2 + p^2) = N sqrt(m^2 + p^2/L^2), paper I's body.
  - The amounts of the two steps are equal, for a body at rest, a moving body and light, and stay finite as
    the field goes flat; each is -dE/dU. No taking back from step to step.
  - Two variants do not do this: the dwell about the mass axis (the present walk), and the dwell about the
    second axis but placed before or after the whole mass flip (then a moving body with mass still swings, by
    theta' m v).
Inside one step the mass flips do take (about m, since mu = m x ruler rises with the field) and the dwell flip
gives (about 2m); the step as a whole writes m over the ruler.

`carrier1022.py`.
  waves     plane waves, one dimension and three: the law, and the amounts of the two steps as the field goes flat
  joined    one dimension, the walk joined to its field (reading the arriving field, a uniform field of 1e-6
            under everything, coupling 1e-4): the pulse of light through a body; two bodies at rest; two in motion
  lone      one dimension, a body at rest in a field of 1e-3, coupling 1e-5, packets 40 sites wide, with the
            present walk and with the candidate: what it writes over m / ruler

Predictions, written before the joined runs (the plane-wave part was seen before).
K1. waves, three dimensions: the law is sin^2 E = cos^2(theta) (1 - cos^2(mu) r^2) with r as in `Dirac3`, to
    1e-12 at random momenta; and the amounts of the two steps are equal to 1e-9.
K2. joined: the total momentum (field counted through the mean) is constant to 1e-11 of the momentum moved in
    all three cases.
K3. joined: no body takes back: the least amount written in a step, over all steps and both bodies, is above
    zero; and from one step to the next the amount of a body changes by less than 1% of its size.
K4. joined: the field at the body's centre has no part that alternates from step to step: below 1e-4 of the
    change of the field there.
K5. lone: with the present walk the body writes more than m / ruler by a few per cent (formula
    g sum rho^2 / (4 S^2)); with the candidate by less than a thousandth.

Results, waves (`res_waves.json`). K1 held: the law to 6e-16 in one dimension and 9e-16 in three; the two
steps' amounts equal to 2e-15 in three dimensions. One dimension, per unit weight, the two steps:
  at rest, field 1e-2 / 1e-4 / 1e-6:   present walk -9.68 +10.08 / -99.8 +100.2 / -999.8 +1000.2
                                        candidate    +0.2033 +0.2033 / +0.2054 +0.2054 / +0.2054 +0.2054
  moving:                               present      -8.57 +9.11 / -89.0 +89.5 / -892 +893
                                        candidate    +0.2713 / +0.2756 / +0.2757, the same at both steps
  light:                                both         +0.196 / +0.2006 / +0.2007, the same at both steps

Results, joined, first set-up (a uniform field of 1e-6 under everything). K2, K3 and K4 all failed.
  pulse through a body      total momentum off by 0.83 of the momentum moved; amounts between -0.06 and +0.36
  two bodies at rest        0.72; amounts between -0.36 and +0.37, changing by thousands of per cent from step to step
  two bodies in motion      0.77
Why, worked through after the run. In one dimension the field of a lone source grows by g m per step for ever.
Started at 1e-6 it changes by twenty times its own value in the first step. The dwell flip enters with
sin(theta) = 2 sqrt(U), with the sign of the step. If the field is the same at the two steps of a pair the two
cancel, and only sin^2(theta), which is smooth, is left. If it changes between them, what is left over is
(change of sqrt U) per pair, a flip about the second axis that does not cancel: about (dU/dt) / sqrt(U). The
body's amplitudes follow it, the overlap for the dwell flip gets a part that does not change sign with the
step, and the amount gets a part that does: about (dU/dt) / (2 mu U) per unit weight. Here that is of order
one. Amounts went negative, the field at the body went below flat, the angle was cut off there, and from then
on the amount written was not the forced one. So the candidate is smooth in a field that stands still and not
in a field that changes by a sizeable part of itself within one step over the mass. (The run also shows that
my set-up was unfit: a field that starts at 1e-6 and grows without end is not a fair place to test anything.)

Second set of predictions, written before the second runs (`joined` with the uniform field as an argument;
`lone` now against the same walk without a field of its own, at the same field read).
K6. joined, uniform field 0.02: total momentum constant to 1e-11; the least amount written in a step above
    zero; from step to step the amount changes by less than 1%; the alternating part of the field at the body
    below 1e-4 of its change.
K7. joined, two bodies at rest, uniform field 1e-3: the amount of the heavier body changes from step to step by
    about (dU/dt) / (2 mu U) of itself, a few per cent near step 300 (dU/dt = g m = 2e-5, U about 7e-3 then:
    0.7%; at step 50, U = 2e-3: 2.5%). Momentum still to 1e-11 as long as no field read goes below flat.
K8. lone, against the same walk with no field of its own at the same field read: the present walk writes more
    by g sum rho^2 / (4 S^2 m) to 30%; the candidate by less than a thousandth.

Results, joined, second set-up (`res_joined_U0.02.json`, `res_joined_U0.001.json`).
  uniform field 0.02     total momentum: 8e-13 (pulse through a body), 4e-12 (two at rest), 5e-12 (two in motion)
                         least amount written in a step: +0.15 and +0.19; +0.09 and +0.19; +0.12 and +0.20
                         alternating part of the field at the body: 4e-7, 2e-7, 2e-7 of its change
  uniform field 0.001    total momentum: 1e-12, 2e-12, 3e-12; least amounts +0.16, +0.19; +0.08, +0.19; +0.10, +0.21
                         alternating part of the field: 4e-7, 2e-7, 3e-7
K6: momentum held, no amount below zero held, the field has no alternating part held. "From step to step the
    amount changes by less than 1%" failed in places: the body with flip angle 0.2 up to 3%, the lighter one
    (0.1) up to 11%, while the field at it is changing.
K7 failed in its numbers: at a uniform field of 1e-3 the amount of the heavier body changes from step to step
    by 0.8% near step 50 and 9% near step 300 (I had said 2.5% and 0.7%); the lighter body by up to 33%, and
    62% in motion. The wobble is there and grows as the field gets flatter and the body lighter, but it does
    not follow my simple estimate. In no run of this set did an amount go below zero.
Results, lone (`res_lone.json`), against the same walk with no field of its own at the same field read:
  present walk     writes 0.2007 per step (between -25.2 and +25.6); without a field of its own 0.2021; "excess"
                   -0.7%, where the formula of run 1021 gives +4.8%
  candidate        writes 0.207421 at every step; without a field of its own 0.207416; excess +3e-5
K8 held for the candidate. For the present walk it failed: in this one-dimensional set-up, where the body's own
    field grows without end, the present walk does not show the excess of the three-dimensional runs. I do not
    use this run to say anything about the present walk.

Third prediction, before its run (`fall3d`: run 1021's fall, the walk in a field from outside with and without
a field of its own, now with the candidate in three dimensions; no ramp is needed).
K9. Own field over none: forced amount, gain of momentum and acceleration of the centre all within 1% of one
    (the present walk: 1.32, 1.33, 1.31). Step by step the gain of momentum equals the sum of the forced
    amount times the slope of the field read, to 1e-14.

Result, fall3d (`res_fall3d.json`): the candidate in three dimensions, in a field from outside.
  no field of its own     forced amount 3.988 per step (3.96 to 4.01), gain of momentum 1.833e-5, acceleration 7.00e-6
  with its own field      3.929 (3.80 to 4.06), 1.809e-5, 6.76e-6
  own field over none     forced amount 0.985, gain of momentum 0.987, acceleration 0.966
  step by step the gain of momentum equals the sum of (forced amount x slope of the field read) to 1e-17.
K9: the step-by-step identity held. "Within 1% of one" failed by a little (1.5%, 1.3%, 3.4%), and in the other
    direction from the present walk (1.32, 1.33, 1.31): the body with its own field writes and falls slightly
    less, not a third more. For this heavy body (flip angle 1.2) the forced amount is 2 tan(mu) - m = 3.9, not
    m, and it falls by about 26 times the change of the field (a lattice effect of the large angle); the own
    field deepens the field read by about 1e-3, which gives the size seen. So no excess of the old kind. A
    lighter body would be the cleaner test and is not done (it spreads too fast on this grid).

Summary of run 1022.
- A candidate carrier: one step = half the mass flip, the dwell flip about the second axis, half the mass flip,
  the move; flip angle mu = m x ruler, cos(theta) = clock over ruler. Law (exact on plane waves, 1e-15 in one
  and three dimensions): sin E = (clock over ruler) x sin E0, with E0 the walk without dwell. For small values
  it is paper I's body.
- On plane waves it writes the same amount at every step, the forced amount, for a body at rest, a moving body
  and light, finite as the field goes flat. The present walk writes -/+ 1000 at a field of 1e-6.
- Joined to its field in one dimension (uniform fields 0.02 and 0.001 under everything): momentum to 1e-12; no
  amount below zero; no alternating part of the field (1e-7). From step to step the amount wobbles while the
  field changes: up to 3% and 11% (flip angles 0.2 and 0.1) at 0.02, more at 0.001.
- No excess: a lone body writes 3e-5 more than without its own field (one dimension); in three dimensions the
  body with its own field falls at 0.97 to 0.99 of the test body, where the present walk gave 1.31 to 1.33.
- What it does not cure. It is still not defined below flat. And where the field changes by a large part of
  itself within about 1/mu steps the amounts swing and can go negative: started in a field of 1e-6 that then
  grows without end (my first set-up) it failed outright. The square root is still in the dwell flip; it now
  matters only when the field changes, not when it stands.
- Not done: the law and the momentum of three flips in Lean; the ripple test; two bodies joined in three
  dimensions; fall and bending in a given field (the law differs from the present one at finite angles).
- Predictions: K1, K6 (three of four parts), K8 (candidate), K9 (identity) held; K2, K3, K4 failed in the first
  set-up, which was unfit; K7 failed in its numbers; K6's "below 1%" and K9's "within 1%" failed by a little;
  K8 for the present walk failed and I do not use it.

Corrections, 18 Nov (runs 1023 and 1025, and the hostile read of that day).
- "No amount goes below zero" and "no alternating part of the field at the body" were checked for the sum over
  the body and at its centre only. Site by site the amounts alternate, on the gradient of the weight.
- The step-to-step differences in the joined runs are not from the field changing in time, as I wrote above.
  They are from the slope of the other body's field: the sum alternates by slope x |theta''| / (2 mu).
- K7: "0.8% near step 50 and 9% near step 300" for the heavier body at rest is wrong; those two values belong
  to the heavier body in motion. From `res_joined_U0.001.json`: at rest 33% (flip angle 0.1) and 1.8% (0.2); in
  motion 62% and 10%; the body in the pulse run 11%.
- The comparison of the plane-wave amounts with -dE/dU in three dimensions was not recorded here; it is in
  run 1025 (`amounts3d`).
