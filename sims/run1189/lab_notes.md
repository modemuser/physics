# Run 1189: held bodies, the line between them

23 Nov 2026. `Held.lean` proves: a count with the two tables' source and the mismatch
R = -2k n (p - q), plus H_ij = k (delta_ij - n_i n_j) Lambda with Lambda harmonic and of slope
q - p along n, closes the repair's bracket. Check that the real closed form meets the premises
with these signs.

## Prediction
 H1  Lambda = ln((r1 + r2 + d)/(r1 + r2 - d)) is harmonic off the line and slopes by
     1/r2 - 1/r1 along n (from body 2 to body 1).
 H2  Run 1187's count alone leaves 5e-3; the count plus H leaves nothing.

## Set-up
Run 1187's configuration and point; k = c/d^2, c = A1 B2 + A2 B1. Exact derivatives.

## Results
 H1  HELD (1e-140, 8e-143).
 H2  HELD: count alone 5.08e-3; count plus the line's piece 3e-142.
Limits: one configuration, one point, off the line. Nothing about the line itself.
