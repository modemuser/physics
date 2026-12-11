# Run 1283: edge states of the body in three dimensions on a slab where the flip angle changes sign (lead WAL-161, next test)

Exploration (26 Nov): findings go on the map as leads, never as results. One round. numpy only, no random numbers,
no comparison with measured values. The domain-wall picture (Jackiw-Rebbi, Kaplan) is a guide to where to look, not a source.

## Searched first

- `registry.py find`: "slab edge" (nothing), "bound mode" (MAT-107, MAT-108, MAT-122), "flip angle" (EIN-014, BOD-041,
  BOD-042, WAL-161, MAT-120), "domain wall" (MAT-107 only). `seen.py` "edge state", "Kaplan", "Jackiw Rebbi": only MAP.md
  lines for WAL-161 and MAT-107. So no earlier run puts the sign change of the body's flip angle on a slab in three dimensions.
- Read: WAL-161 and its second read (claim 5: states at 0 and pi at each edge, one hand per edge, any place where sin changes
  sign), MAT-119 to MAT-124 (the walk doubles: particle and one partner of the other hand at 0, two more at pi), WAL-160,
  WAL-088, run 1282 (run.py: line_step, weyl), DiracWalk.lean (`weyl`, `step`, `weylMove`, `weylInv`, `latticeStep`).
- The walk used is DiracWalk's own `latticeStep` (no new walk): hand 1 moves by `weylMove` (z, then y, then x, each by the
  amplitude's spin along that axis), hand 2 by `weylInv` (its inverse), then the two hands are turned into each other by the
  flip angle `a n` at the site n (`step`: [[cos a, -sin a],[sin a, cos a]]). x and y are plane waves (k_x, k_y); the problem is
  a ring of N planes in z. Quaternion amplitudes are written as two complex numbers (a + j b, the complex structure being
  right multiplication by i, which commutes with every move), so each plane holds 4 complex amplitudes.

## Tested

(1) Slab z = 0..l-1 of angle -theta in a ring of N planes (angle +theta elsewhere), for a grid of (k_x, k_y): the modes
bound to each of the two faces, their quasi-energy, fall-off, and hand. (2) Near the massless points (0,0) and the in-plane
point of the partner (pi/2, pi/2): E against |k|, in several directions. (3) The hand: the operator is Gamma, the exchange
of the two hands (the two chi) in the symmetric frame U_s = C^(1/2) D C^(1/2) (C the flip, D the two moves). It is an exact
chiral symmetry of the whole problem for every (k_x, k_y): Gamma U_s Gamma = U_s^-1, because hand 2's move is the inverse of
hand 1's and swapping the hands reverses the sign of the flip. So at quasi-energy 0 and pi each state has a definite
Gamma = +1 or -1 (checked in the run). Also the spin along z (the move's own axis) as a second label. (4) The same for: one
flipped plane; unequal turns of opposite sign; unequal turns of one sign; a change of angle with the sine unchanged
(0.4 to pi - 0.4). (5) Sizes: ring N = 120 (slab 40) against N = 240 (slab 80 or 40) and 360; results must not move.

## Predicted before (written before the first real run)

Lead's:
- S1 each face holds bound modes near quasi-energy 0 and pi at (k_x, k_y) = 0.
- S2 along the face they move like a massless handed particle in 2D: E linear in |k|, one sign of hand on one face and the
  opposite on the other.
- S3 (may fail) the partner binds to the same face too, so the hands on one face add to nought.
- S4 if S3 holds, something in the walk as it stands tells the particle's bound mode from the partner's.
- Plain comparison: the same for any stretch where sin of the turn changes sign.

Mine, by hand before running:
- P1 At k = 0 the spin along z is conserved and the problem is two copies of the line walk (sector Sz = +1 and -1, the
  second the mirror image in z). By WAL-161 each copy holds 1 state at 0 and 1 at pi at each edge. So at (0,0): 2 states at 0
  and 2 at pi on each face, 4 and 4 in all, with fall-off of |psi|^2 per plane (1 - sin theta)/(1 + sin theta).
- P2 Gamma anticommutes with the first-order velocity (Gamma H Gamma = -H), so a face's degenerate space can show a linear
  cone only if it holds Gamma = +1 and Gamma = -1 states. Since the two sectors are mirror images, I expect each face to hold
  one of each sign: the sum of Gamma over a face is 0. So S2's "one sign of hand on a face" FAILS in the sense of Gamma; the
  face carries a two-component cone E = +- v|k| (2D Dirac-like), the same on both faces.
- P3 Exact symmetry: the spectrum at (k_x + pi, k_y) is the spectrum at (k_x, k_y) shifted by pi (gauge (-1)^z on an even
  ring); at (k_x + pi, k_y + pi) it is the same. So E = pi modes at (0,0) come from the pi-shift partners; I scan the fundamental
  domain [-pi/2, pi/2]^2 and report E and E + pi.
- P4 S3: the in-plane point (pi/2, pi/2) also holds E = 0 face modes of the same mass (MAT-120: the partner has the same
  law at rest), with the same fall-off and the same speed up to reflection; S4: nothing tells them apart except the place in
  (k_x, k_y) and a reflection of one axis in the velocity.
- P5 One flipped plane: holds bound states at 0 and pi (WAL-161 claim c). Unequal turns of one sign: none. theta -> pi - theta
  (sine of one sign, cosine changes): none (sine decides).
- P6 Widening the plain regions moves nothing beyond 1e-10.

## Results (all computed, one round; nothing here is proven or by hand except where it says so)

Files: lib.py (the walk and operators), helpers.py, run.py (checks, k = 0 table, first scan), run2.py (second scan,
cones, dispersion, other profiles, widening), run3.py (widths, angle + pi, speeds); results.json, results2.json, results3.json.

Checks of the walk (run.py A): the step is unitary (2e-16); hand 2's move is the inverse of hand 1's (2e-17); the plain ring
gives cos E = cos a * r, r = cx cy cz + sx sy sz, DiracWalk.dirac3_dispersion, to 2e-15; Gamma U_s Gamma = U_s^-1 for every
(k_x, k_y) with the slab in (1e-16); the spectrum at (k_x + pi, k_y) is the spectrum at (k_x, k_y) shifted by pi, and at
(k_x + pi, k_y + pi) the same (2e-15). So the fundamental domain is [-pi/2, pi/2]^2 with E and E + pi.

The hand (the operator used). Gamma = exchange of the two hands (the two chi) in the symmetric frame U_s = C^(1/2) D C^(1/2);
it commutes with k_x, k_y and reverses E. At E = 0 or pi, each state has Gamma = +1 or -1. Sz = the spin along z (the
move's own axis, i*L_K on each hand). At a massless point the face's states are 2: Hx, Hy = i V^dagger (dU/dk) V (first
order degenerate perturbation theory). Omega = -i[Hx, Hy] / (2 vx vy) (the winding of the cone; Hx, Hy anticommute with Gamma,
so Omega commutes with it and Omega = +-Gamma on the face's two states). The map's hand of a face's cone is
s = Tr(Omega Gamma) / 2 = +1 or -1 (the same kind of quantity as MAT-119's sign of det dh/dk for the bulk points, one
dimension lower). Orientation: (x, y, z) as the walk's own axes; the sign convention is common to every number below.

1. S1 holds. Ring N = 120, slab z = 40..79, theta = 0.4: at (k_x, k_y) = (0,0) each face holds 2 states at E = 0 and 2 at E = pi
   (4 and 4 in all, as P1). At every one of the 285 grid points of [-pi/2, pi/2]^2 (step pi/16) off four lines, each face holds
   exactly 4 bound modes, E = +-E1 and +-(pi - E1), the two faces equal. The four lines' points (+-pi/2, 0), (0, +-pi/2)
   are the points where the plain walk's r vanishes for every k_z: 56 flat bulk states at E = +-pi/2 appear beside the face's 4
   (there r = 0 for all k_z, the walk's bulk band is flat); not face states.
2. The dispersion (computed to 5e-7 on all 285 points, theta = 0.4, a closed form read from the numbers, not proven; second read, own code: exact to 1e-15 at 40 random points over theta 0.25, 0.4, 0.7, 1.1, so the 5e-7 was the clustering tolerance; still not proven by hand):
   sin E1 = cos(theta) * sqrt(sin^2 k_x + sin^2 k_y - 2 sin^2 k_x sin^2 k_y) = cos(theta) * sqrt(1 - r_max^2), where r_max
   is the largest value r reaches over k_z. It vanishes only at (0,0) and (pi/2, pi/2) (and their images). Near both: E = cos(theta)|k| in
   the four directions x, y, diagonal, anti-diagonal (0.92105 q at q = 0.02; cos 0.4 = 0.921061), a 2D cone, isotropic at
   first order. At k = 0, v = cos(theta) to 6 digits for theta = 0.2, 0.4, 0.8, 1.2 (0.980067, 0.921061, 0.696707, 0.362358).
3. The fall-off of |psi|^2 per plane at k = 0 is (1 - sin theta)/(1 + sin theta) exactly (0.439451, 0.164581, 0.035176 at
   0.4, 0.8, 1.2, to 6 digits), the same on both sides of an edge; for a turn theta_out outside and -theta_in on the slab each
   side has its own local angle's value (checked for five pairs, 6 digits). At q = 0.6 from the point it is 0.374: FASTER, not slower (0.374 < 0.439). Second read: in general the ratio is exp(-2 kappa) with sinh kappa = tan(theta)/A, A = sqrt(cx^2 cy^2 + sx^2 sy^2) (0.37369 at (0.6, 0)), checked on eight points at two angles; the mode never nears the bulk band (cos^2 E - cos^2 theta A^2 = sin^2 theta).
4. The hand. At (0,0), at E = 0 and at E = pi: face z = 40: Gamma = +1 and -1 (one each), Sz = +1 and -1 paired with them
   as (+,+), (-,-); s = Tr(Omega Gamma)/2 = +1. Face z = 80: pairs (+,-), (-,+); s = -1. So the gamma index of each face's
   cone is 0 (it is a two-component cone, not a lone handed state) and the cone's winding relative to Gamma is of one sign on a
   face and of the opposite sign on the other (as S2 asked). Omega = Sz restricted to the face's states at (0,0) on both faces.
   At the partner's point (pi/2, pi/2) (and (pi/2, -pi/2)): the same Gamma pairs, the same speed 0.921061, the same fall-off and
   E(k) (identical to 5 digits), but s = -1 on face 40 and +1 on face 80, and Omega = -Sz: the sign of the winding is
   reversed relative to (0,0). The value Tr(Gamma Sz)/2 (+1 on face 40, -1 on face 80) is the same at both points; it does not
   tell the points apart.
5. Sizes: N = 120 (slab 40..79), N = 240 (slab 40..79 and 80..159), N = 360 (slab 60..119): the face energies at
   four (k_x, k_y), including (pi/2, pi/2) and (pi/2 + 0.2, pi/2), are equal to 9 digits (e.g. 0.324613254 at (0.3, 0.2));
   the k = 0 table of four angles equal to 6 digits at N = 120 and N = 360.
6. Other stretches (k = 0; outside 0.4):
   - slab -0.7 and slab -0.2 (unequal, opposite sine): 2 states at 0 and 2 at pi on each face, the same Gamma, Sz pairs and the
     same sign of the hand per face; speeds 0.862206 and 0.960133 (cos(0.4) is not that; my guess that v = cos(sqrt(theta_out theta_in))
     is off by 1e-4 to 6e-3: FAILED, withdrawn, not chased). Second read found v = (cot t_out + cot t_in)/(csc t_out + csc t_in), sines as |sin|, to 7 digits at five pairs (0.86220612 against 0.86220617 for (0.4, -0.7)); a reading, not proven.
   - slab +0.8, +0.1 (unequal, same sine sign), and pi - 0.4 (sine of one sign, cosine changes sign), and pi/2 + 0.3: no state
     within 1e-3 of 0 or pi at k = 0. At k = 0 only: second read finds that at generic (k_x, k_y) these stretches DO bind face modes in the common gap away from 0 and pi (+0.8 and +0.1: 8 in-gap states at three random k; pi/2 + 0.3: 8; pi - 0.4: flat bands at exactly +-0.4 and +-(pi - 0.4) for every k tried but 0). What the sine decides is the pinning at 0 and pi and the cone, as WAL-161 said for the line, not whether the interface binds anything.
   - slab pi + 0.4 (the sine changes sign and the cosine too; the slab is minus the plain): 2 states at E = 0 and 2 at pi
     on each face, with Gamma, Sz pairs as the control (the winding Omega is not defined there: the first-order velocities are zero); they sit
     at E = 0 (or pi) for every (k_x, k_y) tried ((0,0.3), (0.3,0.2), (1.0,0.5), (0.7,0.7), q up to 0.5 along x), to 1e-8:
     a flat band, no cone, zero speed. NOT like the control in its movement along the face (unexplained; not chased).
   - one flipped plane (z = 40 only): 8 states at k = 0, at E = +-0.30193 and +-(pi - 0.30193), not at 0 and pi. My prediction P5 FAILED
     for the plane: its two edges are one plane apart and the states of the two edges split. With the stretch l planes wide
     the splitting is 0.302, 0.190, 0.120, 0.078, 0.033, 0.0146, 0.0028, 1e-4 for l = 1, 2, 3, 4, 6, 8, 12, 20 (and 0 at 40 within 3e-8).
     So the states at exactly 0 and pi need two edges far apart in this walk; WAL-161's one flipped link (a flip on one link) is a
     different object, not built here (the body's link flips are not a separate piece of DiracWalk).

## Slips

- The first scan (run.py, results.json C and D) cut the cluster of states at +-pi in two (E = +pi and E = -pi sorted at the ends),
  so five points reported 2 per face instead of 4: fixed (largest-gap cut in helpers.modes_at) and rerun in run2.py (C2 in
  results2.json: 285 points with 4 per face, 4 points with the flat bulk band). results.json C and D are superseded; D's list of
  points is not to be read (its second flag was a bug).
- A first Gamma was wrong (U_s = C^-1/2 D C^1/2 instead of C^1/2 D C^1/2); caught by the check at once.
- The geometric-mean guess for the speed, and P5 for one flipped plane, failed (above).
- run.py's `decay` windows (+-8 planes, weight above 0.7) missed the thin-gap case (slab -0.2) in `modes_at`; the face counts for
  unequal turns were taken from `cone_at` (states within 1e-3 of 0 or pi, split by face weight above 0.5 in +-10 planes) instead.

## Limits

- The ring has one plain region (the two plain regions of the brief are the one ring's plain part, N - l planes wide: 80 to
  280 planes). Slab widths 40 to 120; angles 0.2 to 1.2; one set of k grids (pi/16 step, plus four lines in q). The closed form of the
  dispersion is a reading of 285 points at theta = 0.4 only.
- x and y are plane waves, so the problem is a line in z per (k_x, k_y); a slab of finite extent in x and y is not tried.
- No horizon: the angle -theta is put on the planes by hand. Whether the machine's horizon is such a stretch is not tested here.
- The hand is defined through Gamma and Omega (above); no other operator tried; the sign convention for x and y is the walk's own
  axes. How it compares with the bulk's hands of MAT-119 is not computed.
- The Wilson term (MAT-108) is not in the walk and not put in.

## What it is and is not

A computed one-round exploration for lead WAL-161's next test. Tried: the slab in three dimensions, face modes, their
quasi-energy over a grid, fall-off, hand (Gamma and the cone's winding), the partner's point, other stretches, widths and sizes.
Not tried: four links (WAL-160: no D there), the horizon itself, one flipped link, a body of two chi that does not double
(BOT-104), the effect of the field's own slow change, a real slab in x and y, any Lean statement. Next test: whether the
closed form of E1(k_x, k_y) and the speed cos(theta) hold for all theta (a proof by the line walk plus transverse term), why
a + pi slab gives flat bands, whether the partner's face cone can be told from the particle's by anything but its winding
(a hand angle, BOD-048, or a term of the body's pair of chi, BOT-104).
