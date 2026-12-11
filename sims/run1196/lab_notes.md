# Run 1196: are the ten even cross meetings Einstein's ten, the six odd ones the field?

24 Nov 2026.

## Set-up
Frame: the forward half on line k goes (1; m_k); a table T[k,l] over the lattice's four lines is
the space-time table S with T[k,l] = S[mu,nu] l_k[mu] l_l[nu]. Two tables = fields of two bodies
of different shape; at one cell, forward half omega(x - a m)/2, back half alpha(x + a m)/2
(reading: the halves arrived from the two cells along the line). Cell sizes a = 0.04, 0.02, 0.01.

## Predictions (by hand, before)
 F1  the four directions independent.
 O1  odd time-space: slope of u+ - u- (first order only); bits alone: the exact flux.
 O2  odd space-space: grad u+ x grad u-; not a magnetic field.
 E1  even time-space: slope of u+ + u-.
 E2  even space-space: -u+u-/4 on the diagonal plus 1/8 of the cross term.

## Results
 F1  HELD (determinant -3.08).
 O1  HELD: (a/8) grad(u+ - u-) to 1e-5..2e-4 (falls with a^2); bits alone the exact flux to
     0.6% at a = 0.01 (falls with a), first order alone 8% off.
 O2  HELD: (a^2/8) grad u+ x grad u- to 1e-5..2e-4.
 E1  HELD: 1/4 and -(a/8) grad(u+ + u-).
 E2  FAILED as stated: the ticking part gives (a^2/8) cross term, the direction part -u+u-/4
     on the diagonal AND a term 1.97 times the cross term's size, from second slopes along the
     lattice's axes.
 First pass (frame1196.py): my factors were off by two and a sign (half the difference against
 formulas for the whole); second pass (frame1196b.py) has them right and splits the table.
 Sixteen free amounts: the odd part's E.B is not nothing; of the tickings alone it is.

## What it says
The frame is exact. The six are the electric field and what starts a magnetic one. The ten are
not Einstein's ten; they hold what the six equations at second order are made of.
Limits: one cell, one pair of fields; the reading of the halves is not derived from scattering.
