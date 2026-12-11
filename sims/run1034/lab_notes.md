# Run 1034: the body from the field's rule against the body of paper II (2026-11-18)

Compare them. Probing; nothing adopted.

The two bodies.
  A. Run 1033: the field's walk on the eight links, with the pattern "by direction" treated by an angle D
     differently from the pattern "all equal". Eight amplitudes at a site (one per link). Mass D/2.
  B. Paper II (`Dirac3.lean`, one flip angle): four amplitudes at a site, two for each handedness. In the move
     each handedness goes along every axis by +1 or -1 according to its spin along that axis; then the two
     handednesses are flipped into each other by the angle mu. Proven law: cos E = cos(mu) r,
     r = cos px cos py cos pz + sin px sin py sin pz. Its mirror image has the other sign.

## By hand, before the run

1. B's move also uses the eight links. The move is a sum over the eight steps e of a small spin matrix A_e times
   "come from the neighbour at -e"; the A_e add up to one. Summed over spin, half the trace of A_e is
   (1 - i e_x e_y e_z) / 8: an eighth on every link, which is the field's mean, plus a part on the pattern "by all
   three directions", with the other sign for the mirror image.
   So: half the trace of B's move is ccc + sss; of its mirror image ccc - sss; and their average is ccc, the
   field's step. The field's step is the body's move and its mirror image, summed over spin and averaged.
2. Along a lattice axis r = cos p, so B's law is cos E = cos(mu) cos p: the same as A's along an axis, with
   mu = D/2. At rest both turn by their mass per step; both have tan(mass) of momentum per unit of speed.
3. Off the axes they differ. B has its law exactly at every momentum and every mass. On a face of the cube
   (one momentum component zero) B's law is cos E = cos(mu) ccc, which is what I guessed for A in run 1033 and
   A does not obey. Along a body diagonal B has the extra sss, different for the two senses.
4. Long waves. A: the field's own law ccc is round to second order in the momentum; with a mass it stays round
   only while the mass is small. B: round at long wavelength for every mass, but the sss term makes the two
   senses of a body diagonal differ already at first order in |p|.

Predictions, written before the run.
B1. Half the trace of B's move = ccc + sss, of the mirror image ccc - sss, at random momenta, to rounding; and
    half the trace of each A_e is (1 - i e_x e_y e_z) / 8 (or with the other sign), to rounding.
B2. Along an axis A and B have the same E to rounding for masses 0.1, 0.3, 0.75 and pi/2.
B3. On a face diagonal B equals arccos(cos m ccc) exactly; A is below it by the amounts of run 1033 (0.3%, 2%,
    6% at |q| = 0.5 for masses 0.1, 0.3, 0.75).
B4. Massless, |q| = 0.5 along a body diagonal: A (the field) has one phase, 0.4930, in both senses; B has two,
    near 0.445 and 0.543.

## Results (`res_compare.json`)

B1 held. B's move is the sum over the eight links of A_e times "come from the neighbour at -e" (5e-16); the A_e
add up to one; half the trace of A_e is (1 + i e_x e_y e_z) / 8 exactly. Half the trace of the move is
ccc - sss with the spin matrices of my script and ccc + sss for its mirror image (2e-16 each; `Dirac3.lean`
writes the one with plus). Their average is ccc: the field's step. (My first print compared with the wrong
sign; the identities were right.)
B2 held: along an axis A and B agree to 6e-16 at all masses and momenta tried, including the heaviest.
B3 held: on a face diagonal B equals arccos(cos m ccc) to 4e-16; A is below it.
B4 held: massless, |q| = 0.5 along a body diagonal: A 0.4930 in both senses; B 0.5397 and 0.4418.

Phase per step, |q| = 0.5 (A = the field's walk with an angle; B = paper II's body; B' its mirror image):
  mass    direction      A        B        B'       arccos(cos m ccc)   sqrt(m^2 + q^2)
  0       axis           0.5000   0.5000   0.5000   0.5000              0.5000
  0       face           0.4947   0.4947   0.4947   0.4947              0.5000
  0       body           0.4930   0.5397   0.4418   0.4930              0.5000
  0.3     axis           0.5765   0.5765   0.5765   0.5765              0.5831
  0.3     face           0.5616   0.5720   0.5720   0.5720              0.5831
  0.3     body           0.5573   0.6102   0.5284   0.5706              0.5831
  0.75    axis           0.8735   0.8735   0.8735   0.8735              0.9014
  0.75    face           0.8216   0.8711   0.8711   0.8711              0.9014
  0.75    body           0.8076   0.8922   0.8480   0.8703              0.9014
  pi/2    axis           1.5708   1.5708   1.5708
  pi/2    face           1.3235   1.5708   1.5708
  pi/2    body           1.2821   1.5708   1.5708

Summary of run 1034.
- The two bodies are the same along the axes, exactly, at every mass and momentum.
- Without mass they are the same along the axes and on the faces; along a body diagonal the field's walk has
  one phase for both senses and paper II's body has two, one above and one below it. The mean of the body
  and its mirror image is the field: the field's step is the body's move and its mirror image, summed over
  spin and averaged.
- With mass, paper II's body keeps its law exactly at every momentum (the field's law times cos m, plus or
  minus the handed part), and the heaviest one cannot move at all. The field's walk with an angle keeps the
  law only along the axes; elsewhere it falls below, more the heavier it is, and its heaviest moves off the
  axes.
- What each has that the other lacks: the field's walk is the same for the two senses of a diagonal (no
  handedness) and uses only one number per link; the body of paper II has a handedness and a spin, and is
  exact in the mass.
- In the terms of run 1030: the handed part of the body's move sits on the pattern "by all three directions"
  of the eight links, with the imaginary unit; the even part is the field's mean.

## Added: is "the heaviest body cannot move" literal? (`heaviest1034.py`, `res_heaviest.json`)

We asked. The adopted step in one dimension, packets 80 sites wide, 400 steps. No prediction written; the law
says: in a flat field the phase per step is pi/2 at every momentum, so nothing moves; in a field the flip
angle is no longer exactly the largest, so it can move a little.
  flip angle pi/2, flat field, momentum 0.3:              moved 0.0000 sites (flip angle 0.2: 329.8)
  flip angle pi/2, uniform field 0.05, momentum 0.3:      moved 1.504 sites, the law 1.504 (flip angle 0.2: 289.8)
  flip angle pi/2, field 0.05 with a slope, at rest:      moved 0.47 sites and gained the momentum 0.177
                                                          (flip angle 0.2: 6.58 sites, momentum 0.0078)
So in a flat field it is literal: the body has momentum and does not move, and it does not spread. In a field
it creeps, about two hundred times more slowly than a light body with the same momentum, and it falls, about
fourteen times less far than a light body in the same time while taking up twenty times the momentum.
The largest mass is for one body, a single walk. Bodies made of many walks are not limited by it. With a step
of one Planck time the flip angle pi/2 is about one and a half Planck masses.
