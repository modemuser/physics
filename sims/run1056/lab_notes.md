# Run 1056: looking at the tensor (2026-11-18; exact symbolic; boxes W42, W46, W47)

Before finding where the tensor comes from, look at it. What is it, what does it tell us, how must it be
tweaked to fit and why? Is it a kind of stress tensor that conveys something between the octonions?

What paper I leaves over for bodies at rest (run 1055), with u the sum of the bodies' potentials:
     R_ij = -(3/2) d_iu d_ju + (1/2) delta_ij |grad u|^2 + (1/2) u d_id_ju.
Predictions (by hand before the run).
E1. Its trace is zero and its divergence is zero, for every harmonic u. So it is a symmetric tensor without
    trace: five numbers, with three ties: two are free.
E2. It is bilinear in the bodies: nothing from one body alone (zero for u = m/r), only from pairs. For two
    bodies it is m1 m2 times a fixed shape.
E3. Half way between two equal bodies the shape has one axis along the line joining them and is the same in
    the two directions across: values (lambda, -lambda/2, -lambda/2). I do not predict the sign.
E4. The tensor that cancels it, -4 chi_ij with the (1/2) u^2 delta_ij, is for one body only a relabelling of
    positions: there is a vector xi_i with -4 chi_ij + (1/2) u^2 delta_ij = d_i xi_j + d_j xi_i for u = m/r.
    Guess: xi_i = a m^2 x_i / r^2 for some number a.

Results (`look1056.py`, `res_look.json`). (The first version asked for a general simplification of two-body
expressions with square roots and did not finish in ten minutes; the two-body part is now done at points with
exact numbers.)
E1 held, exactly: trace 0 and divergence (0, 0, 0) for a general harmonic polynomial of degree 3 (16 free
   coefficients).
E2 held: one body alone: 0. Two bodies: m1 m2 times a shape that does not depend on the masses.
E3 held: for two bodies 2 sites apart, half way between them: m1 m2 x diag(4, -2, -2), the 4 along the line
   joining them. A quarter of the way: diag(256/27, -128/27, -128/27). On the plane half way, one unit up:
   diag(1/2, -1/4, -1/4). Always (lambda, -lambda/2, -lambda/2) on the axis and the plane of symmetry.
E4 held: for one body chi_ij = m^2 (delta_ij / r^2 - x_i x_j / r^4) / 4, and the whole correction
   -4 chi_ij + (1/2) u^2 delta_ij equals d_i xi_j + d_j xi_i with xi_i = -(1/4) m^2 x_i / r^2: for one body it
   only relabels positions, and changes nothing.

What the tensor is (reading, from these and from runs 1028, 1053 to 1055).
- What paper I leaves over is a symmetric tensor with no trace: five numbers. Three are tied by "no
  divergence", so two are free. Two is the number of ways a gravitational wave stretches space. For bodies at
  rest it stands still; when they move its changes travel.
- It belongs to pairs. One body has none of it; two bodies have m1 m2 times a fixed shape, stretched along the
  line between them and squeezed across, in the ratio 2 : -1 : -1.
- Its source is a stress: for bodies at rest the stress of the pull between them (slope of one field times
  slope of the other), for moving bodies also their momentum times their speed (run 1053).
- The three potentials are one, seen along a ray of light (run 1028, by hand): light going along n is slowed
  by 4 times the potential of what the source sends along n, m (1 - n.v)^2 = m - 2 m (n.v) + m (n.v)^2: the
  field U, the label, and this tensor. The 4 is the clock's 2 and the ruler's 2. So the "tweaks" (the 4, the
  weights of the label and of the tensor) are one rule and not three.
- What I cannot explain: why at second order the ruler's part that is the same in all directions needs the
  extra (1/2)u^2 while the clock needs nothing. It may be a matter of how positions are labelled.
