# Run 1090: all three tilts, and the field's own stress writing into them (2026-11-20; probing)



## The build

Body. Each part of the move goes along its own tilted direction: x towards y by phi1, y towards z by phi2,
z towards x by phi3, so that the three products of the directions are, to first order, phi1, phi2, phi3. A
tilted part is the plain part with a turn of the spin before and the turn back after, for the half of the
body that makes that part at that moment (the two halves take the axes in opposite orders). What the body
writes into a tilt at a site is the spin about the turn's axis there before that part less after.

Field. The field reads the tilts through weights on its eight links, the same seen from either end:
   weight of the link e from x = 1/8 (1 + sum over the three tilts of 1/2 (phi(x) + phi(x+e)) e_a e_b),
so that to first order its waves obey omega^2 = k.K.k with the same table K as the body's ruler.
By `FieldStress.field_must_write` the field must then write into the tilt phi_ab at x
   sigma_ab(x) = (1/16 g) U(x) sum over links of e_a e_b U(x+e),
a product of the field at the two ends of each link, for momentum of field and tilts to be kept.
Each tilt obeys the field's own rule in time with its own coupling g_phi.

By hand, for a field at rest: sigma_ab is U d_a d_b U / (2g), so with g_phi = 4g the tilt is
-4 x (inverse Laplacian of U d_a d_b U) = 4 chi_ab - 2 d_a d_b Lambda with Laplacian(Lambda) = U^2: the tensor
count of the repair, plus a term that is a relabelling of positions (a gradient of a gradient).

## Tests and predictions
B1. Body, uniform tilts (0.08, -0.05, 0.06), packet with momentum (0.2, 0.3, 0.25), width 5: what is written
    into each tilt per step against minus the slope of the law's phase in that tilt, averaged over the
    packet's momenta: within 1.5% each.
B2. Body growing all three tilts from nothing, 40 steps: momentum of body plus the three tilt fields constant
    along y and z to 1e-12.
F1. Field, uniform tilts: omega^2 of a long wave against k.K.k with K = 1 on the diagonal and the tilts off
    it: to second order in the tilts and fourth in k (a formula check, no lattice).
F2. Field and three tilts on the lattice, no bodies: a lump of the field set moving; momentum of field plus
    tilts constant to 1e-12 along all three axes (no parity sign here).
F3. A field at rest (two smooth lumps): sigma_ab against U d_a d_b U / (2g), site by site: within 2% where the
    field is not small (finite differences).

## Results
B1. Held. Written per step (-0.0862, -0.1146, -0.0715) against the packet average (-0.0864, -0.1135, -0.0720):
    ratios 0.998, 1.010, 0.993.
B2. Held along y and z (1.5e-15, 5.6e-15); along x 5e-5, the known special axis (the dwell's sign is the
    parity of x), not new.
F1. Held: omega^2 = k.K.k to 9e-5 at k ~ 0.03 (the grid's own k^2 term).
F2. Held: field's momentum alone moves by 1-3e-2; field plus the three tilts constant to 6e-14 on all three
    axes. So the field reading the tilts through its links and writing U(x)U(x+e) e_a e_b / (16g) is one
    closed system, as `field_must_write` says it must be.
F3. FAILED as predicted (4%, 8%, 9% against a bound of 2%). `width1090.py`: the gap is the grid's
    coarseness, gap x width^2 = 1.35 to 1.49 for width^2 = 9 to 72, so it falls as one over the width
    squared; my bound forgot that. In the limit of a smooth field sigma_ab = U d_a d_b U / (2g).

## What it means
Body and field now read and write the same three tilts, each with exact momentum (body: y, z). For a field
at rest the tilt laid down is 4 chi_ab - 2 d_a d_b Lambda (Laplacian(Lambda) = U^2), by hand: the repair's
tensor count plus a relabelling of positions. Not shown: that the relabelling term leaves every reading
unchanged on the lattice; the three lengths (diagonal of the count); curvature; the flow; Lean.
