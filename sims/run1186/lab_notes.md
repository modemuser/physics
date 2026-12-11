# Run 1186: the exact leftover for two tables of any shapes

23 Nov 2026. The ruler in time, "as fast as we can". First step: what do the six equations
that are left (run 1184) ask for, exactly?

## By hand, before the run
With bodies held, the rule in time changes nothing; with bodies let go the ruler chi psi stays
one number a cell. Einstein's leftover differs by direction, so one number a cell cannot follow
it: this is about the five ruler links, not the tables' rule in time. `Repair.lean` has the
repair for no charge, sourced by a product of two slopes of the field.

## Prediction
 C1  At second order the space-space leftover for two tables is the cross term
     u+ DiDj u- + u- DiDj u+ - 3 (Di u+ Dj u- + Dj u+ Di u-) + 2 delta (grad u+ . grad u-).

## Set-up
Symbols for u+, u- at a place, their slopes and their second slopes (no trace: harmonic). The
Ricci tensor from `ChargeEinstein.ricci_00_general`, `ricci_ij_general`; the field of
`ChargeRest`. Exact algebra (sympy).

## Results
 C1  HELD, and more: exactly,
       leftover_ij = ( C_ij - (2 X_ij - (1/2) delta tr X)/L ) / (1 - u+ u-)
       time-time (local frame) = (W.W + Delta.W) / (L^3 (1 - u+ u-))
     with W = u+ grad u- - u- grad u+, Delta = grad u- - grad u+,
     X_ij = 2 Wi Wj + Delta_i Wj + Delta_j Wi (read off the printed remainders by hand, then
     proven in Lean). W is zero exactly when the tables have one shape; what is beyond the cross
     term is third order.
Lean: `ChargeCross.lean` (the exact forms; the repair `repair_two_tables` by a tensor count
sourced by Di u+ Dj u- + Dj u+ Di u-; on a link the source is the product of the two tables'
steps along it).
