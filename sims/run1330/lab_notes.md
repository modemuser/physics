# Run 1330: does the marking face pick a hand (or particle against doubler)? (MAT-122, MAT-121, WAL-133)

Exploration, one round, numpy only, no random numbers, no measurements. predicted.md was saved before the first real run (the body-diagonal prediction W1 stays there, marked withdrawn after the coordinator's message about the symmetry T of notes/nuts/second-read-fixed-order.json).

## Searched first
registry find "hand slab doubler Wilson", "absorbing wall marks"; seen.py "face marks hand", "doubler slab". Read MAT-119 to MAT-124, WAL-133, run 1441 and run 1283 (lib.py, helpers.py), fixed-order note, both second reads. Run 1441 is UNCHECKED: reused only the structure (lib.build, eig_unitary); every number here is recomputed. The diag builder is new; checked against the plain ring law cos E = cos a r(K), K = (kx+kn, ky+kn, kn): unitary 2e-16, dispersion 8e-15.

## Tested (all computed; run.py, results.json)
- The map's body walk (DiracWalk.latticeStep as in run 1283 lib): hand 1 by weylMove (z, y, x), hand 2 its inverse, the two turned by the flip angle. Ring N = 120, slab planes 40..79, equal angles +0.4 outside / -0.4 inside, and unequal 0.4 outside / -0.7 inside.
- Geometry z: normal to an axis (lib.build). Geometry diag: normal to (1,1,1), layers n = x+y+z, plane waves in x and y (new builder, all three moves shift n).
- Marking: after each tick one plane is emptied (WAL-133's absorbing wall, put in by hand; four placements: planes lo-1, lo (either side of face lo), hi-1, hi (either side of face hi)). Passing face: left alone (the slab binds as before).
- Face modes: modes with cos E > 0, |sin E| < 0.2 (all bound; bulk gap is 0.4), split by face (weight > 0.5 within 12 planes). Content: Re<psi|T2|psi> over planes 3..20 either side of the face, i.e. the mean of cos 2kn: > 0 particle-like (kn near 0, pi), < 0 doubler-like (kn near pi/2, 3pi/2). Only its sign is used (its size is not normalised to 1; 1.36 on z).
- Hand: the map's operators of run 1283, Gamma (exchange of the two chi, symmetric frame) and the cone's winding s = Tr(Omega Gamma)/2. s only where a massless cone exists (z geometry, at (0,0) and (pi/2,pi/2)). Per-mode Gamma and spin are in results.json but are basis-dependent inside degenerate pairs and are NOT used.
- Survival: norm squared left after T = 30 and 120 ticks of each face mode under the marked step (P U)^T. "Survives" = >= 0.5 at both T.

## Predicted before
See predicted.md (P1 to P5, W1 withdrawn).

## Results
1. z, equal angles (P1 held). Survivors are exactly the modes of the face that does not mark: norm 1.000000 at both T; the marking face's modes keep 0.174 (T 30), 0.150 to 0.163 (T 120) depending on the plane (plain side 0.150, slab side 0.163). Particle (0,0), (0.04,0.03) and doubler (pi/2,pi/2), (pi/2+0.04, pi/2+-0.03) have identical survival to 1e-5 or better (0.16329 both at q on plane lo). Every absorber plane.
2. Swap which face marks (lo or hi): the survivors swap faces, whole. Under the map's winding (z): particle s = +1 on face lo, -1 on face hi; doubler -1 on lo, +1 on hi, same speed 0.92106 (run 1283 recomputed). So with face lo marking, the survivors are the particle with s = -1 and the doubler with s = +1: both hands survive, one from each. No single hand survives in z. A hand-blind marking keeps the whole unmarked face: it follows the face only because s is already fixed by the face (run 1283).
3. Both Gamma signs are present on each face (degenerate pair); no single Gamma survives anywhere.
4. diag, equal angles. At in-plane (0,0) there is no massless cone: each face has 4 bound modes at |E| = 0.0993 (2 particle-like, 2 doubler-like by content), so s is undefined there (no cone) and was not computed. Survivors again the unmarked face, norm 1.000000; marked face keeps 0.088 (T 30), 0.045 to 0.057 (T 120). At exactly in-plane 0 particle-like and doubler-like are equal (0.05635 slab side, 0.04995 plain side). At in-plane q = (0.04, 0.03): particle-like against doubler-like on face lo, T = 120: slab-side plane lo 0.05191 against 0.05019; plain-side plane lo-1 0.04644 against 0.04646 (equal). On face hi: plane hi-1 0.05126 against 0.05083; plane hi 0.04686 against 0.04604. So a difference exists, odd in q, 0.4 to 3 percent of the survival, always particle-like >= doubler-like, same sign on both faces: it does NOT flip with the marking face. Exact identity found in the numbers: particle-like at q equals doubler-like at -q, same plane and same face, to 1e-5 (so the difference is the part of the survival odd in q).
5. diag, unequal angles (0.4 / -0.7). Face modes: 2 per face, |E| = 0.0045 at k = 0, 0.0245 at +-q (both faces, +q and -q alike); content c about 0 (-0.07 at q, +0.07 at -q): particle-like and doubler-like are not separable here, so (b) as worded (particle against doubler off the axes with unequal sizes) is not answered by this label. Survival: unmarked face 1.000000; marking face 0.093 to 0.105 (T 30), 0.068 to 0.080 (T 120). z with the same unequal angles: particle and doubler alike, exactly as equal angles.

## Failed predictions
- P2 as worded (survival of particle-like with the absorber on lo-1 equals doubler-like with the absorber on lo) FAILED: the data give particle at q = doubler at -q on the SAME plane. Not chased.
- P3 half failed: "both Gamma signs survive" is only a degenerate-pair statement; "the surviving s follows the face" holds in z.
- P4 not decided (content label ~0 in diag unequal; see 5).

## Slips
- First version normalised the face modes wrongly (speeds 10.85 instead of 0.921): replaced by the orthonormal eigenvectors of the content operator; rerun (run.log, results.json are the rerun).
- The 'E' lists in results.json are cos E (Rayleigh quotient of the symmetric-frame step), not E; |E| in the notes above is arccos of that.
- The content operator's size exceeds 1 (window weighting and decay); only its sign is used.

## Limits
- One ring (N = 120, slab 40 wide), angle 0.4 (and 0.7), one q = (0.04, 0.03); T = 30, 120; the marking is a single emptied plane. A marking region many planes wide, or one that marks only some of the four amplitudes, was not tried.
- Particle-like and doubler-like are told apart in diag by a Fourier-content sign, not by a symmetry; at exactly in-plane 0 the two classes are degenerate and equal.
- The step is the map's, the slab angle is put on the planes by hand (as run 1283), the absorbing plane is put in by hand (WAL-133): nothing here shows that the machine's horizon is such a face.
- Not tried: slab with the tower's W (MAT-122), a face that reflects fully versus passes, walls along (1,1,0) or (1,2,0), a diag slab with a massless cone (none at in-plane 0 with these angles).

## What it is and is not
A computed exploration. Plainly: a marking plane that empties everything arriving does not pick a hand or particle against doubler; it keeps the whole unmarked face, whichever it is. The map's hand (winding s) is a property of the face, so which hand is left follows the face by geometry, and particle and doubler leave opposite hands at the same face. The one thing that tells particle from doubler is a small (percent) q-odd difference in survival in the body-diagonal geometry, independent of which face marks.
