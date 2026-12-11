# Run 1077: a reading of the tensor count on the lattice: flips with a direction, signed by the parity of the site (2026-11-19, night)

(the reading of the tensor count on the lattice).

What is known. The body's ruler is the dwell flip: one turn at each site, sign the parity of the site, the same
angle; the law is of second order in the angle (cos theta = N/L). It slows all directions alike. Run 1054: a
ruler per link direction holds the trace and xy, yz, zx, never xx - yy and 2zz - xx - yy (a number on each of
the eight links, for any use, never holds those two: all links have e_i^2 = 1).
In the code's terms the body is (P, M), the move is r - i a.q (a_i = tau_z sigma_i), the mass flip is a turn
about tau_y, the dwell a turn about tau_x. There are 16 turns at a site (1, tau, sigma, tau sigma).

The idea tested. Give the flip at a site a direction. By the rules of signs: a flip, signed by parity, slows
(at second order in its angle) exactly the parts of the step it anticommutes with.

Predictions (written before the run).
T1. The table of the 16 flips, each signed by parity, small angle th, long waves:
    tau_x: space and rest energy alike (the dwell). tau_y: space only, all directions. tau_z: rest energy only.
    tau_y sigma_n: space along n only, rest energy unchanged. sigma_n: the two directions across n, rest
    energy unchanged. tau_x sigma_n: along n and the rest energy. tau_z sigma_n: across n and the rest energy.
    Size: E^2 = M^2 + p^2 - sin^2(th) (parts slowed), to the accuracy of long waves.
T2. tau_y sigma.b (a direction b, angle |b|): E^2 = M^2 + |p|^2 - sin^2|b| (p.b^)^2: a ruler of rank one, the
    direction taken twice. Both spin states the same at long waves. Whether exactly the same at all momenta: I
    do not know; no prediction.
T3. Two such flips in one step (directions b1, b2, small): the slowed parts add, b1 b1 + b2 b2, up to fourth
    order. Likewise sigma.u with tau_y sigma.b: |u|^2 - u u + b b.
T4. Together with the dwell (tau_x, angle a) in one flip exp(-i s (a tau_x + tau_y sigma.b)): I expect a
    term that tells the two spin states apart, of size a |b| |p| (from the double commutator: sigma.(b x p)).
    If so, the two flips must be made one after the other in some order that cancels it; tried: dwell then
    direction; direction, dwell, direction (halves).
T5. The field. A weight 1 + s(x) e.b on the link e from site x, s the parity (it is the same from either end).
    Over two steps the law is cos^2 w = ccc^2 + (b.grad_k ccc)^2, at long waves w^2 = k^2 - (b.k)^2: the same
    rank-one ruler as the body's, including xx - yy. By hand; checked here by iterating the rule on a torus.

First results (`reading1077.py`, `res_reading.json`).
T1 held: the table of 16 is as predicted (sizes in sin^2 E exactly sin^2 th; in E^2 times E/(sin E cos E)).
T2 held and more: for tau_y sigma.b the law is exact at every momentum (3e-16 over 400 random momenta),
    sin^2 E = sin^2(mu) r^2 + |q|^2 - sin^2|b| (q.b^)^2   (the move is r - i a.q),
    and the two spin states are the same at every momentum (4e-16). Rest energy unchanged (1e-16).
T3 FAILED for two directions: b1 and b2 added in one flip are one direction b1 + b2 (rank one, not the sum);
    one after the other they tell the spin states apart (1.6e-2). Held for sigma.u with tau_y sigma.b in one
    flip (|u|^2 - u u + b b, spin states the same to 2e-16).
T4 FAILED: no order of dwell and direction tells the spin states apart (2e-16). But only "half direction,
    dwell, half direction" leaves the rest energy alone (3e-16), and then the slowing is exactly sin^2|b| cos^2 a
    in sin^2 E: the dwell multiplies everything, as before.
T5 held: the field's law over two steps is cos^2 w = ccc^2 + (b.grad ccc)^2 (residual 4e-16, four cases); a wave
    along x is slowed by b along x, a wave along y is not.

Second round, by hand before the run. The flips that leave the rest energy alone are those that commute with
the mass flip: on each of its two signs a turn of the spin, R+ and R- (a pair of unit quaternions,
R = a - i sigma.n). From the trace of two steps:
    sin^2 E = sin^2(mu) r^2 + q.K.q,   K = (1/2)(1 + a+ a- - n+.n-) 1 + (1/2)(n+ n- + n- n+).
Predictions.
V1. That law holds at every momentum for random pairs, spin states the same.
V2. The three principal values of K are cos^2((A-B)/2), cos^2((A+B)/2) and one between them
    ((1 + cos A cos B - sin A sin B cos g)/2), with A, B the two angles and g the angle between the axes. So
    every ruler by direction (any three slowings, any axes) is one pair: build the pair for a given K and check.
V3. With the dwell between two halves of the pair: sin^2 E = cos^2 a (sin^2(mu) r^2 + q.K.q)? I expect yes for
    a single direction (seen in T4); for a general pair I do not know (the dwell swaps the two signs).

Second round, results (`pair1077.py`, `res_pair.json`).
V1 held: the law with K holds for 200 random pairs at 5 random momenta each to 4e-16; spin states the same.
V2 held: principal values as predicted (9e-16); for 200 random rulers by direction (values 0.05 to 1, any
    axes) the pair built for each gives it back (8e-16) and the walk obeys it (6e-16). So WITHOUT the dwell
    every ruler by direction is one pair of quaternion flips, exactly.
V3: held for a single direction (halves round the dwell: 7e-16, rest energy exact). FAILED for the rest: with
    the dwell present, a turn across a direction (the same on both signs of the mass flip) or a general pair
    tells the two spin states apart, by up to 0.5 at angles 0.2 to 0.4, already at first order in the momentum.

Third round (`quat1077.py`, `res_quat.json`; no predictions written beyond "which survive").
(a) With the dwell, each of the 15 flips alone, in two halves round the dwell: both spin states alike AND the
    rest energy untouched only for tau_y and tau_y sigma_n. (tau_x is the dwell itself; tau_z and
    tau_z sigma_n keep the spin states alike but change the rest energy; sigma_n and tau_x sigma_n tell the
    spin states apart.) tau_y and tau_y sigma.b mixed in one flip tell them apart (0.23).
    So with the body's ruler present there is one flip with a direction, and its ruler has rank one:
        sin^2 E = cos^2 a ( sin^2(mu) r^2 + |q|^2 - sin^2|b| (q.b^)^2 ).
    In words: the half mass flip turns by mu/2 + s |b|/2 for spin along b and mu/2 - s |b|/2 for spin
    against it, s the parity of the site.
(b) A direction that changes from one pair of steps to the next (b1, b1, b2, b2) does NOT give the mean of
    the two rulers (off by 30% of their difference) and tells the spin states slightly apart (1e-4 at long
    waves, 2e-2 at momenta up to 1). So a count with more than one direction is not read by taking directions
    in turn. Open.
(c) The step written on a pair of quaternions (move r x + q x', flips by quaternions from the left, mass by a
    phase from the right) obeys T x + T^-1 x = kappa x with lengths one (3e-15): the model for a proof.
    My guess for the form with lengths not one was wrong (2.6); found by hand afterwards: the walk without
    the dwell has such a form (`lean1077.py`: 2e-15), and the dwell enters as 2 sin^2 a + cos^2 a (.).

By hand (now `Physics/Direction.lean`). The dwell's turn X takes the walk P = B~ S B into the inverse of
P' = B S B~ (S: half mass flip, move, half mass flip; B: half the direction flip). Then the loop
D~ P D P' plus its inverse is 2 sin^2 a + cos^2 a (P P' + inverse). And P P' is, up to where the loop is
started, m M (F m F~) M with F m F~ a move whose part along b is turned by twice the angle: the anticommutator
of the two moves is -2(q_o^2 + cos 2b q_p^2).

Summary.
- A reading of one direction of the tensor count exists on the lattice, with nothing new but a direction on
  the flip at a site: exact law, both spin states alike, rest energy untouched, sign by parity like the dwell.
  It holds xx - yy, which no number on a link holds.
- With the dwell present it is the only one among the turns at a site, and its ruler has rank one: a
  direction taken twice. Without the dwell a pair of quaternion flips gives every ruler by direction.
- The field: a weight 1 + s(x) e.b on its links gives the same rank-one ruler, exactly
  (cos^2 w = ccc^2 + (b.grad ccc)^2).
- The forced amount (by `loop_momentum_many`): the slope of E in sin^2|b| b^b^ is -p_i p_j / (2E) at long
  waves: the body's stress along the direction, with the weight 1/2 of the rule.
- Not built: the direction as a field with its own rule in time; a count with more than one direction at a
  site (the two-body ruler needs it: the solution of lap chi_ij = d_iU d_jU is a sum over many places, not of
  rank one); nothing run on the lattice with a direction that varies in space; whether the field's and the
  body's b are the same number (long waves: |b_field| = sin|b_body|, times the dwell's cos for the body).
- Failed predictions: T3 (two directions add), T4 (dwell and direction tell spin states apart), V3 beyond one
  direction, the first guess for (c).
