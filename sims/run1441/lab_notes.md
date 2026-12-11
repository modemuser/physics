# Run 1441: the fixed order on a slab with no Wilson term (W = 0): particle against doubler

Working premise BOT-339. Reuses sims/run1283/lib.py (the map's body walk on a ring of planes in z, plane waves in x, y). One round.

## Searched first

- `registry.py find fixed order thirds` (39 records; BOT-339, BOT-165, QUA-127, QUA-129 on top), `registry.py find mirror walk parity time reversal`, `seen.py doubler Wilson hand`, `seen.py rotor ring three direction`.
- Read: BOT-339, QUA-126 to QUA-131, BOT-059, BOT-023, COS-042, COS-048, MAT-119, MAT-121 to MAT-124, MAT-132 to MAT-134, MAT-093, MAT-147, QUA-080, EIN-119, BOT-217, BOT-164, BOT-165, BOT-291, WAL-156, BOD-043; notes/nuts/order-of-thirds-2026-11-28.md; notes/second-read-lorentz.json; Lean headers of TopDown/Quantum/OrderOfThirds, LorentzOnNet, PalindromeWalk, Mixed/Particles/HandedSlab, TopDown/Rule/TwoFoursOrder, TopDown/Dynamics/Body/DiracWalk, MassLaw; sims/run1282 and run1283 lab notes; tower code runs 600, 619, 651.
- Already on the map and not redone here: the six orders give two half traces (OrderOfThirds.re_*); weyl(-p) = star(weylMirror p) (PalindromeWalk.weyl_neg); the doubler is the particle with one axis reversed, with the same mass (HandedSlab.doubler_is_reflected, doubler_same_mass, doubler_law_is_mirror); the second read of run 1282 computed that the doubler as a walk is j (mirror body)^dagger j^-1 and that the mirror body has the particle's hand at its own rest point; run 1283 found at W = 0 that the partner binds the same face with the same E(k) "identical to 5 digits" and reversed winding; the sign table of order and hop for the second chi (TwoFoursOrder.sign_table); the second read of the Lorentz file: the cubic is "inversion-odd and tetrahedral, not chiral".

## Tested

1. Whole spectrum of the step with a slab (flip angle -theta on planes 40..79 of a ring of 120, +theta elsewhere, theta = 0.4 and 0.9) at (kx, ky) against the spectrum at G's image (kx + pi/2, pi/2 - ky), at 12 seeded transverse momenta; and the bound modes' density per plane, plane by plane.
2. The face modes' law at (kx, ky) against (-kx, -ky), (kx, -ky): does the cubic leave an odd part on the face?
3. sympy: the expansion of 1 - r^2 about the doubler (pi/2)^3 to fourth order: sign of the cubic there.
4. The same slab with a flip angle that also depends on y is out of reach of lib.py (y is a plane wave): not run.

## Predicted before (written before the first run)

Brief's question: does -2xyz act as the Wilson-like term the machine was said not to supply (MAT-124)? Does the fixed order tell the particle from its doubler?
By hand, mine:
- P1 No. The step commutes with G = "i^(x+y+z), reflect y" (run 1440 C), and G carries transverse momentum (kx, ky) to (kx + pi/2, pi/2 - ky) and shifts kz by pi/2. So the whole spectrum at the two momenta is the same to 1e-10 and the bound modes have the same density on every plane: particle and doubler bind to the slab exactly alike with W = 0.
- P2 About the doubler 1 - r^2 = k^2 + 2abc - ...: the cubic there has the OPPOSITE sign (the doubler is the particle with y reversed, proven; so both its hand and its cubic are reversed, and "hand times cubic" is the same for both). A Wilson term must be unlike at 0 and at (pi/2)^3; nothing built from the walk alone is, because G is a symmetry.
- P3 On a face normal to an axis the cubic leaves no odd part: E(kx, ky) = E(-kx, -ky) = E(kx, -ky) to 1e-10 (run 1283's closed form, read from numbers, has only squares of sines).

## Results (computed, `run.py`, `results.json`; one round)

1. P1 held. At 12 transverse momenta and theta = 0.4, 0.9 (ring 120, slab 40..79, W = 0): the whole spectrum at (kx, ky) equals the spectrum at (kx + pi/2, pi/2 - ky) to 2e-15; 8 modes held at the faces at both (4 a face, as run 1283); their density plane by plane agrees to 1e-13. Particle and doubler bind exactly alike. The reason is the exact symmetry G of run 1440 C.
2. P3 held. The face modes' energies at (kx, ky), (-kx, -ky) and (kx, -ky) agree to 1e-15: on a face normal to an axis the cubic leaves no odd part.
3. P2 held (sympy): about (pi/2)^3, 1 - r^2 = k^2 + 2abc - (k^4 + Q4)/3; about 0, k^2 - 2abc - (k^4 + Q4)/3. The cubic has the opposite sign at the doubler; the quartic is the same. (Proven: `FixedOrderHand.doubler_re`, with `HandedSlab.doubler_law_is_mirror`.)

Answer to the brief's question: no. The term -2xyz does not act as a Wilson term. A Wilson term must differ between 0 and (pi/2)^3; the walk commutes with G, which exchanges them, so nothing built from the walk alone can. The fixed order tells particle from doubler only as a thing from its mirror image (their cubics are opposite, and so are their hands); it prefers neither.

## Slips

- First version chose the face modes by |E| below theta; at (1.0, 0.5) that picked none and the run stopped. Replaced by "more than 0.9 of the density within 12 planes of a face" and rerun.

## Limits

- One slab geometry (normal to z, the axis of lib.py), two angles, 12 momenta (4 fixed, 8 seeded with seed 1441). A slab normal to a body diagonal is not tried: there the cubic may leave an odd part on the face (G needs a flip angle even in y).
- The slab is a flip angle whose sign changes, put on the planes by hand (as run 1283); the tower's slab rule with W (MAT-122) is a different object and is not rerun.
- The four modes a face (two at 0, two at pi) and their hands are run 1283's; not redone.

## What it is and is not

A clean no on the map's own walk: with W = 0 the fixed order does not make a slab bind the particle and not its doubler. It does not say the machine cannot supply W some other way (MAT-123, MAT-124 stay open).
