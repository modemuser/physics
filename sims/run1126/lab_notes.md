# Run 1126: the flow in a field as one statement in the clock and the ruler (2026-11-20)



What the papers have. A body's energy in another's potentials is -B, B the same with the two exchanged
(`coupling_is_metric`, `coupling_symm`); B of the potentials with themselves is
(Phi + tr W)^2 - 4 |L|^2 + 2 W:W - 2 (tr W)^2 (`weights`). In chronons (t, x): energy t, momentum x, stress
x x / t, and B is [4 (chi_1 . chi_2)^2 - 2 det chi_1 det chi_2] / (t_1 t_2), with chi_1 . chi_2 = t_1 t_2 - x_1.x_2
the product of the two (by hand from h = 4 Psi - 2 eta Psi). The flow's own weight there is -4: the same
minus four as its strength (run 1117, 1118). The cross part of run 1125's energy has the pattern
A:A^T - (tr A)^2 of the tensor count's weight.
By hand, from Einstein's equations for a field that does not change in time, with offsets F of the step
count (metric -N^2 (dt - F.dx)^2 + L^2 dx^2), to first order in F and at EVERY strength of the field:
      d_j [ (N^3 / L) (d_j F_i - d_i F_j) ] = 0 .
Only the curl of the offsets enters (a gradient is a relabelling, automatically), with one weight, the
clock cubed over the ruler. Its energy is (1/4) (N^3/L) |curl-part of dF|^2: one term.
Against run 1123's rule: there the numbers were 15/4 and 7/2 where this has 4 and 4, and a divergence term.
That rule was fitted to two fields, one of which (the moving body) is not steady; a steady rule cannot be
exact for it.

## Predictions
P1. The exact turning body's offsets, F = -4 F_1 / (L N^2) with F_1 = J x x / 2r^3 (from 2J/R^3), solve this
    to ALL orders: residual at 40 digits below 1e-25 of each term, at M = 0.1 and at M = 0.6 (strong field).
P2. Run 1123's rule leaves a remainder of third order on it (residual/M^2 ~ M), so it is not exact; this one is.
P3. With a different weight (N^2/L, or N^3/L^2) the residual is of second order, not zero.

## Results (exact1126.py, 40 digits)
P1. Held: with the weight N^3/L the exact turning body's offsets leave nothing: 0 at 40 digits, at M = 0.1 and
    at M = 0.6, where the single terms are 0.44 and 0.19.
P3. Held: with N^2/L or N^3/L^2 in its place 2% (M = 0.1) and 15% (M = 0.6) of a term is left; with no weight
    7% and 48%.
P2. From run 1123: its rule left a remainder of third order on the same field. So that rule was a fit of
    second order; this is exact.

## What it means
For a field that does not change in time, the flow in it obeys one statement at every strength:
   d_j [ (N^3/L) (d_jF_i - d_iF_j) ] = 0.
Only the curl of the offsets, weighed by the clock cubed over the ruler. In paper one's shares, N = alpha/omega
and L = (2 omega)^2, so the weight is alpha^3 / (4 omega^5).
Its energy is one term, (1/4)(N^3/L) x (curl part of dF)^2: the flow's own energy, the paper's weight -4 for
the flow, carried through the field by clock and ruler. That is the "two chronons interacting" of the
paper's B with the field's strength no longer small.
Runs 1123 to 1125 stand as computed, but their rule is superseded for steady fields: its 15/4 and 7/2 are 4
and 4 here, and its divergence term is a choice of labelling that this form does not need. They differ
because that rule also tried to cover the moving body, whose field changes in time; a steady rule cannot be
exact for it. What the moving body needs beyond this (terms with the field's change in time) is open.
Checked on the turning body only (the one exact steady field with a flow that we have). Not in Lean.

Lean (helper, `Physics/FlowInField.lean`): `turning_exact`: the identity holds exactly in the mass, as stated, no
correction. `weighted_curl`: the general form for any weight and factor; `weight_matters`: N^2/L leaves
2 m s^3 (u - 3) a^2 b^3 K.
