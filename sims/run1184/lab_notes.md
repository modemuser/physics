# Run 1184: two tables with two different shapes (bodies of any masses and charges, at rest)

23 Nov 2026. `ChargeEinstein` has the leftover only for two tables of ONE shape. Bodies with
different charge for their mass give two shapes. chi = 1 + u+, psi = 1 + u-, each harmonic;
ruler L = chi psi; clock N = (1 - u+ u-)/L; potential Phi = 1/psi - 1/chi.

## Predictions (by hand, before the run)
 P1  The energy equation (no second derivative in time) holds exactly for any two shapes:
     space's own curvature = 2 E^2 with E = (psi grad chi - chi grad psi)/L^2.
 P2  That E obeys Gauss's law exactly.
 P3  The space-space leftover has no trace.
 P4  The potential's field equals E only for one shape (unsure).

## Set-up
Exact derivatives (sympy), two bodies on the z axis at 2 and -3, one point off the axis, the
Ricci tensor from `ChargeEinstein.ricci_00_general`, `ricci_ij_general`. Five cases.

## Results
 P1  HELD: 0 to 1e-168 in all five cases.
 P2  HELD: 0 to 1e-167.
 P3  FAILED for two shapes: trace -3.2e-5 and -9.0e-5 (zero for one shape and for no charge).
     It is exactly minus the time-time leftover (which follows from P1).
 P4  HELD: the potential's field differs (to 2e-3) and does not obey Gauss (9e-5) for two shapes;
     equal for one shape.
 Sizes of the space-space leftover: 7e-4 (one shape), 1.3e-3 (no charge), 1.5e-3 (two shapes),
 0 (balanced).

## What it says
At a moment of rest, Einstein's four equations that hold whatever comes next (energy, three of
momentum) and Gauss's law hold exactly for any number of bodies of any masses and charges. They
need the ruler only. The other six say how the ruler changes next; they are not zero because
unbalanced bodies do not stay at rest. The field is the tables' cross slope, not the slope of
"half the difference of the clocks". Lean: `ChargeRest.lean`. Textbook: Brill and Lindquist 1963
(from memory, not looked up).
