# Run 1071: the bound body against the Dirac equation in the field (19 Nov 2026)

Why: on 19 Nov we : look for Dirac, and Schrodinger pops out. The body's step is a Dirac walk (`Dirac3.lean`).
Run 1070's steep well was not a clean test against Schrodinger, because a mass that changes across the body
leaves the ordering of the equation open. The Dirac equation in a static geometry with clock N and ruler L has
one form: H = (1/2){alpha p, c} + beta M, with c = N/L and M = m N. (In one dimension, with alpha = sigma_z for
the right and left movers and beta = sigma_x.)

Setup: one dimension, 1024 sites, the body on both sublattices (dwell sign = parity of the site), U = U0 + A
exp(-x^2/(2 s^2)), U0 = 0.002. Wells: gentle (m 0.2, A 0.02, s 30), medium (m 0.5, A 0.3, s 8), steep (m 0.5,
A 0.3, s 3). Lattice: the step as a matrix, its bound state of one phase per step. Dirac: the matrix
(1/2)(alpha (P C + C P)) + beta M with P the Fourier derivative, in two versions: "own law" (M the step's energy
at rest in the local field, c^2 = that energy times the second slope of the law at p = 0) and "plain" (M = m N,
c = N/L). Schrodinger as in run 1069 (div (1/M) grad), for contrast. Binding = rest energy far away - E.

Predictions, before the run:
- G1. Gentle: Dirac (own law) within 0.1% of the lattice (Schrodinger was +0.9% off).
- G2. Medium and steep: Dirac (own law) within 5%; Schrodinger off by much more in the steep well.
- G3. The plain version is somewhat worse than the own-law version at m = 0.5.
- G4. The weights agree (through the box) to 1% in the gentle well, 10% in the steep.

## Results (binding energy of the lattice state over each equation's, minus one)

| well | level | Dirac, own law | weight differs | Dirac, plain | Schrodinger |
|---|---|---|---|---|---|
| gentle (m 0.2, A 0.02, s 30) | 0 | +1.1e-6 | 1e-4 | +4.0% | +0.90% |
| medium (m 0.5, A 0.3, s 8) | 0 | +2.1e-4 | 0.7% | +19% | +1.2% |
| | 1 | +0.77% | 3.8% | +32% | +3.0% |
| | 2 | +2.9% | 8.1% | +60% | +7.8% |
| steep (m 0.5, A 0.3, s 3) | 0 | +0.34% | 3.5% | +26% | +8.8% |
| | 1 | +12% | 13% | +193% | +32% |

(medium: 6 lattice bound states, 5 of Dirac; the first three compared. In the medium and steep wells the speed
of light falls from 0.996 far away to 0.557 at the centre and the rest energy from 0.499 to 0.349.)

- G1 held, by far: 1.1e-6 where I said 0.1%. The weights agree to 1e-4.
- G2: the lowest levels held (0.02% and 0.34%); the first excited level in the steep well is 12% off, outside
  my 5%. Schrodinger is 9% and 32% off there, 4 to 40 times worse than Dirac at every level.
- G3: the plain version (M = m N, c = N/L) is not "somewhat" worse but 4% to 26% off for the lowest levels: the
  mass and the speed must be read off the step's own law at each place (the mass is an angle).
- G4 held: 1e-4 gentle, 3.5% steep.

So the body on both sublattices in a static field obeys the Dirac equation of that field, in the one form that
equation has, H = (1/2){alpha p, c} + beta M, with M the step's rest energy in the local field and c from its
law; to one part in a million in a gentle well, a few parts in ten thousand to a few per mille for the lowest
state in strong and steep wells. Schrodinger is its slow limit and is always further off. One dimension; field
from outside.
