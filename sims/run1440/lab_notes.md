# Run 1440: what the hand of the fixed order is (symmetry table of the body's walk)

Working premise BOT-339 (28 Nov): the three thirds of a tick come in one fixed order. Exploration; one round.

## Searched first

- `registry.py find fixed order thirds` (39 records; BOT-339, BOT-165, QUA-127, QUA-129 on top), `registry.py find mirror walk parity time reversal`, `seen.py doubler Wilson hand`, `seen.py rotor ring three direction`.
- Read: BOT-339, QUA-126 to QUA-131, BOT-059, BOT-023, COS-042, COS-048, MAT-119, MAT-121 to MAT-124, MAT-132 to MAT-134, MAT-093, MAT-147, QUA-080, EIN-119, BOT-217, BOT-164, BOT-165, BOT-291, WAL-156, BOD-043; notes/nuts/order-of-thirds-2026-11-28.md; notes/second-read-lorentz.json; Lean headers of TopDown/Quantum/OrderOfThirds, LorentzOnNet, PalindromeWalk, Mixed/Particles/HandedSlab, TopDown/Rule/TwoFoursOrder, TopDown/Dynamics/Body/DiracWalk, MassLaw; sims/run1282 and run1283 lab notes; tower code runs 600, 619, 651.
- Already on the map and not redone here: the six orders give two half traces (OrderOfThirds.re_*); weyl(-p) = star(weylMirror p) (PalindromeWalk.weyl_neg); the doubler is the particle with one axis reversed, with the same mass (HandedSlab.doubler_is_reflected, doubler_same_mass, doubler_law_is_mirror); the second read of run 1282 computed that the doubler as a walk is j (mirror body)^dagger j^-1 and that the mirror body has the particle's hand at its own rest point; run 1283 found at W = 0 that the partner binds the same face with the same E(k) "identical to 5 digits" and reversed winding; the sign table of order and hop for the second chi (TwoFoursOrder.sign_table); the second read of the Lorentz file: the cubic is "inversion-odd and tetrahedral, not chiral".

## Tested

A. The half trace r = ccc + sss under all 48 signed permutations of the momentum (the cube's 24 turns and 24 mirrors), by sympy: which keep r, which give ccc - sss.
B. Quaternion identities at 20 momenta (fixed seed 1440, a choice of settings only): time reversal, inversion, a quarter turn of place and spin together, the doubler, and the same for the body with its flip (two hands).
C. In places, on a torus 8 x 4 x 4 (2 hands, 2 complex amounts each): does G = "multiply by i^(x+y+z), reflect y" commute with the body's step (DiracWalk.latticeStep built from its own move definition), with a flip angle that differs from plane to plane in x and z (seeded), and with one that is not even in y?
D. The other pairing of the two hands (second hand in the same order x, y, z with hops reversed, weyl(-p), instead of the map's star(weyl p)): its spectrum at p and -p, number of bands.

## Predicted before (written before the first run)

By hand:
- P1 r is kept by exactly 24 of the 48: all six permutations, each with an even number of sign changes: the 12 turns of a tetrahedron, the 6 diagonal mirrors and 6 quarter turns with a mirror. The other 24 give ccc - sss: among them 12 TURNS (6 quarter turns about an axis, 6 half turns about a face diagonal), the inversion, the 3 coordinate mirrors, and 8 sixth-turns with a mirror. So the term -2xyz is not kept by all turns and flipped by all mirrors: it is not chiral. It picks one of the two tetrahedra in the cube.
- P2 time reversal of the walk is exactly the mirror order: star(weyl(-p)) = weylMirror(p) (this is weyl_neg). Hand (sign of det of the linear part) unchanged by it.
- P3 a quarter turn about z of place and spin together turns the walk x, y, z into the walk y, x, z (an odd order): (1 - k) weyl(-y, x, z) = qy(y) qx(x) qz(z) (1 - k); and y, x, z is z, y, x started at another third. So the mirror walk is the walk turned a quarter turn: the two laws are not a left and a right hand, they are one walk on a net turned by a quarter.
- P4 the doubler is the walk's inversion image up to a fixed spin turn: weyl(Q + p) j = j weyl(-p), Q = (pi/2)^3.
- P5 inversion of the whole body (hands exchanged, p to -p) gives the body with the mirror order and flip angle -a: swap step(a, weyl(-p)) swap = step(-a, weylMirror p).
- P6 G commutes with the step for any flip angle that does not depend on y or is even in y (to 1e-12); fails for a profile not even in y. The plain reflections of x or of z with the same factor do not commute.
- P7 the other pairing has a spectrum even under p to -p (it is its own inversion image), but U + U^-1 is no longer a multiple of one, so two bands; I guess they split at relative order k. Rest gap still the flip angle.

## Results (computed, `run.py`, `results.json`; proven where it says so, in `Mixed/Quantum/FixedOrderHand.lean`, checked with `lake env lean -DautoImplicit=false`, no errors, no warnings, not registered)

A. P1 held. Of the 48: 24 keep r, 24 give ccc - sss. Kept: identity, 8 third turns about body diagonals, 3 half turns about axes (the 12 turns of a tetrahedron), 6 mirrors in diagonal planes, 6 quarter turns with a mirror. Not kept: 6 quarter turns about an axis, 6 half turns about a face diagonal (12 turns), the inversion, 3 mirrors in coordinate planes, 8 sixth turns with a mirror. Proven for all 48 at once: `r_perm_swap01`, `r_perm_swap12` (permutations) and `r_signs` (signs: the handed part takes the product of the signs); named cases `r_third_turn`, `r_half_turn_axis`, `r_quarter_mirror`, `r_quarter_turn`, `r_half_turn_face`, `r_inversion`, `r_coord_mirror`.
B. P2 to P5 held, all to 4e-16 at 20 momenta, and proven: `time_reversal` (star(weyl(-p)) = weylMirror p), `quarter_turn`, `another_third`, `mirror_is_quarter_turn`, `doubler_is_inverted` (weyl(Q + p) j = j weyl(-p)), `step_swap`, `body_inverted`, `second_hand_is_both`.
   Hand (sign of the determinant of the linear part) and cubic of each object, computed:
   | object | hand | cubic |
   |---|---|---|
   | the walk, weyl(p) (the body's first hand) | - | -2xyz |
   | the body's second hand, star(weyl p) | + | -2xyz |
   | the reversed order, weylMirror(p) = the walk time reversed | - | +2xyz |
   | the walk inverted, weyl(-p) | + | +2xyz |
   | the doubler, weyl(Q + p) | + | +2xyz |
   So the body's two hands carry ONE cubic; the cubic's sign separates particle from doubler, not one hand from the other.
C. P6 held. On the torus 8 x 4 x 4: G = "times i^(x+y+z), reflect y" commutes with the step to 0.0 (uniform flip angle), 0.0 (flip angle varying with x and z, seeded), 9e-17 (even in y); it fails (0.34) for a flip angle odd in y. The same with x or z reflected does not commute (0.33 to 0.71) for any profile. Check: hand 2's move is the inverse of hand 1's.
D. P7 held in part. The other pairing (second hand weyl(-p): same order, hops reversed) has a spectrum even under p to -p (to 9e-16) and rest gap exactly the flip angle; it has two bands. My guess "split at relative order k" FAILED: the split is of order k^2, about 1.15 k^2 on the body diagonal and nothing on the axes, for flip angles 0.3 and 0.8 alike (0.385 k^2 without flip, which is the two cubics). That is as large as the kinetic energy k^2/(2 tan a): at a = 0.8, k = 0.1 on the body diagonal one band lies BELOW the rest energy (0.79908 against 0.8). So the pairing that has no cubic gives a body whose inertia depends on spin and direction, and can be negative. The map's pairing (second hand = first hand undone) is the one with one band.

## Slips

- The first print of the cubic's sign used a confusing code (+1 for -2xyz); relabelled and rerun, numbers unchanged.

## Limits

- B at 20 momenta (seed 1440) beside the proofs; C on one torus (8 x 4 x 4), four flip-angle profiles; D at three flip angles, four sizes of momentum, three directions.
- G in places is computed, not proven in Lean (on plane waves it is `doubler_is_inverted` with `HandedSlab.doubler_is_reflected`).
- "Hand" is the sign of the determinant of the linear part (textbook, as MAT-119).

## What it is and is not

It is the exact symmetry table of the body's walk under the presumed fixed order (BOT-339). It is not a derivation of the order, and it does not say which of the two orders the machine takes: the two are one walk on nets a quarter turn apart.
