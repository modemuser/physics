# Run 1442: what the first-order term costs a body (sizes, drift, packets)

Working premise BOT-339. One round. Exact law used: sin^2 E = sin^2 mu + cos^2 mu (1 - r^2), r = ccc + sss (DiracWalk.dirac3_dispersion at theta = 0; LorentzOnNet.body_sin).

## Searched first

- `registry.py find fixed order thirds` (39 records; BOT-339, BOT-165, QUA-127, QUA-129 on top), `registry.py find mirror walk parity time reversal`, `seen.py doubler Wilson hand`, `seen.py rotor ring three direction`.
- Read: BOT-339, QUA-126 to QUA-131, BOT-059, BOT-023, COS-042, COS-048, MAT-119, MAT-121 to MAT-124, MAT-132 to MAT-134, MAT-093, MAT-147, QUA-080, EIN-119, BOT-217, BOT-164, BOT-165, BOT-291, WAL-156, BOD-043; notes/nuts/order-of-thirds-2026-11-28.md; notes/second-read-lorentz.json; Lean headers of TopDown/Quantum/OrderOfThirds, LorentzOnNet, PalindromeWalk, Mixed/Particles/HandedSlab, TopDown/Rule/TwoFoursOrder, TopDown/Dynamics/Body/DiracWalk, MassLaw; sims/run1282 and run1283 lab notes; tower code runs 600, 619, 651.
- Already on the map and not redone here: the six orders give two half traces (OrderOfThirds.re_*); weyl(-p) = star(weylMirror p) (PalindromeWalk.weyl_neg); the doubler is the particle with one axis reversed, with the same mass (HandedSlab.doubler_is_reflected, doubler_same_mass, doubler_law_is_mirror); the second read of run 1282 computed that the doubler as a walk is j (mirror body)^dagger j^-1 and that the mirror body has the particle's hand at its own rest point; run 1283 found at W = 0 that the partner binds the same face with the same E(k) "identical to 5 digits" and reversed winding; the sign table of order and hop for the second chi (TwoFoursOrder.sign_table); the second read of the Lorentz file: the cubic is "inversion-odd and tetrahedral, not chiral".

## Tested

1. The odd part of the energy, (E(p) - E(-p))/2, against -xyz/tan mu, for mu = 0.1, 0.4, 0.8, 1.2 and k = 0.02 to 0.3 along the body diagonal and a generic direction.
2. The sideways part of the group velocity on a face diagonal, at fixed momentum and at fixed speed.
3. Packets (weights in momentum, positive branch, law averaged over the packet's momenta): round; squeezed along the face diagonal x = y; squeezed along x. Mean velocity against -<ky kz>, -<kx kz>, -<kx ky> over tan mu.
4. One packet in places (48^3, 40 ticks, exact step applied in momentum, centre of the density read in places), both branches.
5. A pair with total momentum P shared equally: the cubic of the pair against the cubic of one body.

## Predicted before (written before the first run)

Brief's guess: "ratio of order k (direction factor) tan m: so heavy slow bodies feel it least?"
By hand, mine:
- P1 E - mu = (k^2 - 2xyz)/(2 tan mu) + O(k^4): kinetic energy k^2/(2 tan mu), the term -xyz/tan mu, no correction at fourth order to the odd part (next odd term fifth order). Ratio of the term to the kinetic energy: -2xyz/k^2, the SAME for every mass at one momentum; largest size 2k/(3 sqrt 3) = 0.385 k on body diagonals.
- P2 at one SPEED v (k = v tan mu) the ratio is -2 nx ny nz v tan mu: it grows with mass. The brief's guess fails as worded: light slow bodies feel it least, heavy ones most (at one speed).
- P3 group velocity: v = (k - (yz, xz, xy))/tan mu. On the face diagonal x = y the body moves out of its plane along z with v_z/|v| = -k/2 = -(v tan mu)/2.
- P4 a packet that is even in each coordinate has mean velocity exactly nothing (the term does not move a round packet at rest). A packet even under p to -p but squeezed along a face diagonal creeps along the third axis: <v_z> = -<kx ky>/tan mu (within 5 per cent for widths up to 0.15). So p to -p symmetry does NOT average the drift away; the three coordinate mirrors do.
- P5 the negative branch drifts the opposite way.
- P6 a pair of equal bodies sharing P: cubic -PxPyPz/(4 tan mu), against kinetic P^2/(4 tan mu): ratio -PxPyPz/P^2, half the single body's at the same total momentum; at one speed the same as one part's. By hand; checked at a few numbers only.

## Results (computed, `run.py`, `results.json`; `results_first.json` is the first run before the branch slip was fixed; by hand where it says so)

1. P1 held. Odd part of E over -xyz/tan mu, body diagonal: 0.9997 (mu 0.8, k 0.02), 0.994 (0.8, 0.1), 0.947 (0.8, 0.3); 0.9988, 0.972, 0.809 (mu 0.4); 0.981, 0.708, 0.319 (mu 0.1: there k is not small against tan mu = 0.1, the body is fast). Odd part over kinetic energy against -2xyz/k^2: -0.007694 against -0.007698 (mu 0.4, k 0.02), -0.03841 against -0.03849 (mu 0.8, k 0.1): the same for every mass at one momentum.
2. P2, P3 held. On a face diagonal v_z/|v| = -0.0100002 (k 0.02) and -0.050021 (k 0.1) for all four masses (prediction -k/2). At one speed 0.02: v_z/|v| = -0.00100, -0.00423, -0.0103, -0.0257 for mu = 0.1, 0.4, 0.8, 1.2 (prediction -v tan mu / 2: the same to 4 digits); body-diagonal ratio of the term to the kinetic energy -0.00077, -0.0033, -0.0079, -0.0198 (prediction -2 v tan mu/(3 sqrt 3)). So at one speed the heavy body feels it most: the brief's guess failed as worded.
3. P4 held in sign and form, FAILED in my stated accuracy. Round packet and packet squeezed along x: mean velocity nothing (1e-13). Squeezed along x = y: creeps along z, mean velocity -0.00526, -0.0197, -0.0415 (mu 0.4; widths (0.08, 0.04), (0.15, 0.05), (0.25, 0.1)) against -<kx ky>/tan mu = -0.00568, -0.0237, -0.0621: 7, 17 and 33 per cent short, not "within 5 per cent"; for mu 0.8: -0.00229, -0.00925, -0.0224 against -0.00233, -0.00971, -0.0255 (2, 5, 12 per cent). Squeezed along x = -y: the same size, the other way. Squeezed along the body diagonal (not predicted): creeps along (-1, -1, -1), -0.0123 a component (mu 0.4). The mean momentum of every packet is nothing (1e-17).
4. In places (64^3, mu 0.8, widths (0.20, 0.08) along x = y, 40 ticks, the step applied exactly in momentum, density read in places): the centre moves by -0.01494 a tick along z (0.6 of a link in 40 ticks), nothing along x and y (3e-6); the law averaged over the packet gives -0.014942; the formula -<kx ky>/tan mu gives -0.0163. The other branch (exp(+iE)): +0.01493 a tick. P5 held. Single places after 40 ticks, first branch: density at (0,0,-1), (0,0,-2), (0,0,-3) against (0,0,1), (0,0,2), (0,0,3): 1.630, 1.576, 1.491 against 1.639, 1.593, 1.516 (units 1e-4); the centre's start is not at the origin (-0.11 along z), so single places do not show the creep cleanly; the centre does.
5. P6 held at the numbers tried: a pair sharing P on the body diagonal has odd part over kinetic energy -0.0192 (P 0.1) against the single body's -0.0380 (mu 0.4): half. By hand: N equal parts sharing P give -2 nx ny nz P/N; at one speed that is -2 nx ny nz v tan mu with mu the PART's mass angle. Binding is ignored; with a relative momentum q the cubic also has a cross term -(Px qy qz + Py qx qz + Pz qx qy)/tan mu, which averages to nothing for a round inner state (by hand).

## Slips

- First run: E was taken as arcsin of the square root, the wrong branch where r < 0; the packet in places (48^3, mu 0.4, widths 0.30, 0.12) wrapped round the box and its weight was not even in momentum. Fixed (E = arccos(cos mu r); 64^3; mu 0.8; widths 0.20, 0.08; each momentum's spinor normalised so the weight is the even Gaussian) and rerun once. Parts 1, 2, 3, 5 did not change (1e-13).

## Limits

- Free body only: no field, no second body, no binding. Packets are weights in momentum on one branch; a packet on both branches creeps less (the two branches creep opposite ways).
- The formula -<kx ky>/tan mu is the lowest order; it is good when the momentum spread is small against tan mu.
- Nothing is said of how a body comes to be squeezed along a face diagonal.

## What it is and is not

Sizes of the first-order term for a free body under the presumed fixed order, exact law, computed. Not a comparison with any measurement.
