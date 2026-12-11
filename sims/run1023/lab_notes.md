# Run 1023: the adopted step in a given field, and the ripple (2026-11-18)

We adopted the candidate of run 1022 (18 Nov): one step of a body = the move, half the mass flip, the dwell
flip about the second axis (+theta and -theta in turn), half the mass flip. Mass flip mu = m x ruler,
cos(theta) = clock over ruler. He finds the halves complicated and wants to come back later to the rule
underneath (noted in BOXES.md). Now proven in `Physics/Dwell.lean`: the law sin E = cos(theta) sin E0 with
cos E0 = cos(mu) r, in three dimensions; the step on the lattice is local and keeps the sum of squares in any
field; momentum is kept for a step of three flips if the body writes, per flip, minus the slope of the angle
times the overlap taken just before that flip.

This run repeats, for the adopted step, what runs 1011 and 1013 did for the walk with two angles, and the
ripple test of runs 1017 and 1018. `adopted1023.py`.
  slope1d   one dimension, a field given from outside with a constant slope: speed of a free packet, and the
            momentum gained, against rays of the law (rest, in motion, light)
  free      three dimensions, uniform field 0.022: speed and direction of packets against the law
  fall      three dimensions: a body (m = 0.3, 7 sites wide) at rest 30 sites from a mass 1 (U = 1/r), 60 steps
  bend      three dimensions: light (|p| = 0.8, 7 sites wide) passing the mass at 24 sites
  ripple    three dimensions, the walk joined to its own field as in run 1018 (flip angle 1.2, width 7,
            coupling 0.0275, uniform field 3e-4): a ripple of period four put in at step 62; reading the field
            at the site, reading the arriving field, and with no field of its own
  lone      three dimensions, one body (m = 0.3, width 7, coupling 0.3, uniform field 0.02) joined to its field:
            what it writes per step against the forced amount of the law at the field it reads

The forced amount of the law: E(U, p) = asin(c(U) sin E0), cos E0 = cos(m L(U)) r(p); the amount is -dE/dU.

Predictions, written before the runs.
L1. slope1d: a free packet moves at dE/dp of the law to 1e-3. In the field with a slope the momentum gained in
    200 steps is that of a ray of the law to 0.5%, at rest, in motion and for light.
L2. free: speed within 1e-3 of the group velocity of the law in all six cases; direction within 0.01 rad.
L3. fall: the momentum gained in 60 steps is within 3% of the mean of rays of the law (the walk with two
    angles: 2.5%).
L4. bend: the turn of light is within 2% of the rays of the law; for light the law is the same as for the walk
    with two angles, and the turn is within 1% of that walk's turn in run 1013 (change of p_y).
L5. ripple: with the arriving field the ripple shrinks at the rate it has with no field of the body's own, to
    0.001 per step. With the field at the site it does not grow; its rate is within 0.004 of that. (The walk
    with two angles: +0.046 at the site, -0.007 arriving, -0.007 with no taking back.) Reason for the caution
    at the site: there the body sees the ripple as a field that changes fast, the case in which the amounts
    wobble (run 1022); I estimate the feedback at a tenth of the old one or less.
L6. lone: the body writes the forced amount of the law at the field it reads (mean over the body) to 2%, and
    from step to step the amount changes by less than 2%.

Results, first pass (`res_slope1d.json`, `res_fall.json`, `res_bend.json`, `res_bend_0.25.json`,
`res_ripple.json`, `res_lone.json`; logs `log_a.txt`, `log_b.txt`).
- L1 held. One dimension: speeds within 2e-4 of dE/dp; momentum gained in 200 steps over the ray of the law
  1.0016 (at rest), 0.9992 (in motion), 0.9992 (light), 1.0016 (slow body). Light over a slow body, forced
  amount per phase: 1.955. (My first version did not divide the momentum by the number of sites; fixed.)
- L2 failed as written, by my old mistake of run 1013: I compared with the law at the central momentum. All
  eight speeds are 1.3 to 1.8% below it. A packet 8 sites wide has a spread of momenta; rerun below against the
  law averaged over the packet. Directions agree to 0.006 rad; the phase per step equals the law to six digits.
- L3 held: momentum gained in 60 steps over the mean of rays of the law 1.0022.
- L4 held: change of p_y over the rays of the law 1.0092; over the walk with two angles 0.9952.
- L5. Ripple per step: no field of its own -0.0073; arriving field -0.0062; field at the site -0.0048. The
  site value is inside my bound (0.004); the arriving value misses "to 0.001" by a hair (0.0011). No growth.
- L6 failed as written, the same mistake again: the lone body writes 0.3785 per step, steady (it changes by
  1.4e-3 from step to step), but that is 1.21 times the forced amount at rest. The packet's parts move
  (0.07 per axis in momentum, speed 0.4 for m = 0.3), and the forced amount counts that. Against the forced
  amount of the law averaged over the momenta of the packet (0.37899 at the field read) it is 0.9987.
  The same in `fall`: mean amount 0.37225, law averaged over the packet 0.37216.

Something I had not looked at (found in the `lone` output, "least amount at any site": -1.2e-4, as large as
the amount at the centre). Site by site the amounts are not all positive. In a uniform field of 0.02, for the
clean packet with no field of its own: the sum over sites is +0.379 at every step, but the sites with a
negative amount add up to -0.41 and those with a positive amount to +0.79. The negative sites are on one side
of the body along the axis of its spin at even steps and on the other side at odd steps: an alternating
pattern that is odd about the centre and sums to zero. In run 1022 I had checked the body's total, and the
field at the body's centre, where an odd pattern vanishes. So "no amount below zero" and "the field at the
body does not swing" were true of the total and of the centre only. To be measured now.
Where it comes from (worked out after seeing it). The overlap for the dwell flip is zero in a plane wave when
theta is zero, because the generator of the dwell flip turns the forward branch into the backward one. But
between two plane waves of different momenta it is not zero: the amplitudes of the forward branch change with
momentum. In a packet that gives an overlap proportional to the gradient of the weight, over a length of about
1 / (2 mu), with no factor sin(theta). Times the slope of the dwell angle, 1/sqrt(U), with the sign of the
step. It is the taking back of the old walk, but on the gradient of the weight instead of the weight: smaller
by about (1 / (2 mu)) / width, and zero in the sum.

Third set, written before the runs.
  sites1d   one dimension, a body at rest (m = 0.2, 300 sites wide, coupling 1e-4, uniform field 0.02) joined to
            its field: the amounts site by site, and the alternating part of the field one width from the centre
  lone U0   the lone body of above at uniform fields 0.005, 0.001 and 3e-4, with the negative part of the
            amounts and the amount over the forced amount averaged over the packet
L7. sites1d: the same odd alternating pattern exists in one dimension; the negative part is small against
    the total there, because the packet is 300 sites wide (ratio of order (1 / 2 mu) theta' / width = 0.06 or
    less); the field one width from the centre alternates by -g A / 2 with A the alternating amount there, to 20%.
L8. lone: the negative part of the site amounts grows as the field goes flat, as 1 / sqrt(field read):
    from -0.41 at 0.02 to about -0.7, -1.1 and -1.2 at 0.005, 0.001 and 3e-4 (the body's own field, about
    2e-3 at the centre, keeps the field read from going lower).
L9. lone: the body's total is above the forced amount of the law averaged over the packet by an excess of the
    old kind, smaller by about (1 / (2 mu))^2 / (2 width^2) = 0.02: +0.5%, +2.5% and +4% at 0.005, 0.001 and
    3e-4, to a factor of two. (The walk with two angles wrote two to three times its mass there.)

Results, second pass (`res_free.json`, `res_sites1d.json`, `res_lone_0.02.json`, `res_lone_0.005.json`,
`res_lone_0.001.json`, `res_lone_0.0003.json`; logs `log_c.txt`, `log_d.txt`).
- free, against the law averaged over the momenta of the packet: all eight speeds agree to 1e-9 (largest
  difference of a component 7e-10). Along a body diagonal the two senses run at 1.062 and 0.692 (light) and
  0.981 and 0.622 (m = 0.2), as the law says.
- L7 held. One dimension, a body at rest (flip angle 0.2, field 0.02): one width from the centre the amount
  alternates by 47% of its mean there (packet 300 sites wide) and 64% (40 wide); at the centre by 0.2% and
  0.9% of the amount one width out. The field read one width out alternates by 3.191e-9 and 3.256e-8, against
  g A / 2 = 3.195e-9 and 3.246e-8. The negative sites add up to -8e-5 (0.04% of what the body writes) and
  -0.0164 (8%).
- L8 failed in its numbers; the direction held. Lone body in three dimensions, steps 40 to 100 (the packet
  spreads meanwhile, so the start value -0.41 falls):
    uniform field   field read (end)   negative sites add up to   total / forced amount over the packet   change from step to step
    0.02            0.0206             -0.13                      0.9988                                   0.14%
    0.005           0.0056             -0.36                      1.0002                                   1.1%
    0.001           0.0016             -0.79                      1.018                                    13%
    0.0003          0.0009             -1.14                      1.165                                    99% (0.26 to 0.54)
  The negative part grows faster than one over the root of the field read.
- L9 failed where it matters. I had said +0.5%, +2.5% and +4%; the excess is +0.02%, +1.8% and +16.5%. Near a
  flat field the alternating pattern acts back on the sum: at a field read of 0.0009 the body's total swings
  between 0.26 and 0.54 from step to step and its mean is a sixth too high. (The walk with two angles: two to
  five times the mass in such fields.)

Summary of run 1023.
- The adopted step follows its law. One dimension: speed to 2e-4, gain of momentum in a field with a slope
  to 0.2% of a ray of the law, at rest, in motion and for light. Three dimensions: packet velocities equal the
  law averaged over the packet to 1e-9; the fall of a body within 0.2% of rays of the law; the turn of light
  within 0.9% (0.5% for a quarter of the mass), and within 0.5% of the walk with two angles.
- A packet a few sites wide is made of moving parts and writes the forced amount averaged over its momenta
  (1.21 times the amount at rest for m = 0.3, width 7); a lone body joined to its field in a field of 0.02
  writes 0.9988 of that, steadily.
- The ripple of period four under the walk shrinks with either reading: -0.0062 per step with the arriving
  field, -0.0048 with the field at the site, -0.0073 with no field of the body's own (one run each).
- New, and a correction to run 1022: site by site the body still takes back at every second step. The amounts
  have an alternating part on the gradient of the weight, odd about the centre, zero in the sum; in three
  dimensions the negative sites lie on one side along the spin at one step and on the other at the next. The
  field takes it up as a standing field, -g A / 2 (0.3%). It grows as the field goes flat, and near flat it
  acts back on the sum: +1.8% at a field of 0.0016, +17% at 0.0009 for the body tried, with the sum swinging
  from step to step. So the square root in the dwell angle is not gone; it has moved from the weight to the
  gradient of the weight.
- Predictions: L1, L3, L4, L7 held; L5 held but for 0.0001; L2 and L6 failed as written by an old mistake of
  mine (run 1013: comparing a packet with the law at rest or at its central momentum) and hold against the law
  averaged over the packet; L8 failed in its numbers; L9 failed near flat.

Corrections after the hostile read (18 Nov; run 1025).
- The sum over a body is steady in a uniform field only. In a field with a slope along the spin it alternates
  (run 1025). In `fall` the sum was between 0.332 and 0.418 (I had seen it and put it down to the start-up);
  there the slope is across the spin and the field differs by a quarter across the packet.
- sites1d was read at steps 700 to 800, in a field of 0.030 and 0.035 and with the narrow packet spread to
  about 100 sites. At the start in a uniform field of 0.02: 56% and 4.2 times the mean; negative share 0.08%
  and 74% (run 1025).
- The ripple rates with the body's own field (-0.0062, -0.0048) are straight lines through an envelope that
  beats by a factor of about four with a period of about eight steps (first and last values rise: 2.80e-6 to
  3.46e-6, 2.77e-6 to 3.69e-6). They are rough. No growth; the body feeds the ripple a little with either
  reading.
- The lone body's "the same at every step to 1.4e-3" is over steps 40 to 100; 1% in the first 40.
