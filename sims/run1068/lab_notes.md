# Run 1068: towards the Schrodinger equation: a free body spreads as Schrodinger says (19 Nov 2026)

Why: The body's law for small
angles is E = N sqrt(m^2 + p^2/L^2); for small p that is N m + N p^2/(2 m L^2): a rest energy at the local clock
and Schrodinger's p^2/2m with the mass m L^2/N. In a weak field N m = m - m U: Newton's potential energy.
Run 1061 found that what a body still takes back is its spreading; that spreading should be Schrodinger's.

Setup: one dimension, the adopted step, uniform field U0 = 0.002, Gaussian packets at rest of width 10, 20, 40
with m = 0.2, and width 20 with m = 0.1, 0.4. 2000 steps. The width of the weight |R|^2 + |L|^2 against
Schrodinger's sigma(t)^2 = sigma0^2 + (t / (2 M sigma0))^2 with 1/M = E''(0), the second slope of the step's own
law at p = 0 (taken numerically from `E1`). And the whole profile against Schrodinger's Gaussian.

Predictions, before the run:
- F1. Width after 2000 steps within 1e-3 of Schrodinger's for width 20 and 40 at m = 0.2.
- F2. Worse for the narrow or light body (m x width = 2 or less: the next order of the law, p^4, shows): within
  a few per cent for width 10 at m = 0.2 and width 20 at m = 0.1.
- F3. The profile stays a Gaussian: the summed difference between the lattice's weight and Schrodinger's is
  below 1e-2 for m x width of 4 or more.
- F4. 1/M from the law equals N/(m L^2) to a few per cent at m = 0.2 (the mass is an angle, so not exactly).

## Results (2000 steps)

| m | width | m x width | 1/M from the law over N/(m L^2) | width off Schrodinger's at step 2000 | profile differs by |
|---|---|---|---|---|---|
| 0.2 | 10 | 2 | 0.986 | -8.1% | 0.105 |
| 0.2 | 20 | 4 | 0.986 | -2.6% | 0.028 |
| 0.2 | 40 | 8 | 0.986 | -0.68% | 0.0065 |
| 0.1 | 20 | 2 | 0.997 | -8.4% | 0.105 |
| 0.4 | 20 | 8 | 0.945 | -0.60% | 0.0069 |

- F1 FAILED: I said within 1e-3 for widths 20 and 40 at m = 0.2; it is 2.6% and 0.7%.
- F2: 8% for m x width = 2, more than the "few per cent" I said.
- F3: held for m x width = 8 (0.007), failed for 4 (0.028).
- F4 held at m = 0.2 (1.4% below), 0.3% at m = 0.1, 5.5% at m = 0.4: the mass is an angle.
- The departure depends on m x width only and goes as its inverse square: 8.1%, 2.6%, 0.68% for 2, 4, 8 (each
  doubling divides it by 3.1 to 3.8), always towards a narrower packet than Schrodinger's. That is the next term
  of the law, p^4: the body cannot go faster than light. So the free body obeys Schrodinger's equation with the
  mass of its own law, up to (1/(m x width))^2, the square of its own wavelength over its width.
- "width" in the table is the width of the amplitudes; the weight starts 1/sqrt(2) narrower (7.45, 14.36, 28.40).
