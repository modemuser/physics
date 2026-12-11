# Run 1138: the exact held pair against paper III's tensor count (2026-11-20)



Two descriptions of a pair held at rest: (W) the exact field (Weyl), run 1137; (T) paper III's second order,
space = [L^2 + U^2/2] delta - 4 chi_ij with Laplacian(chi_ij) = d_iU d_jU.
A test blind to coordinates and to anything alike in all directions: the Cotton tensor of space (zero exactly
when space is alike in all directions up to size). By hand: at second order the Cotton tensor of (T) is that of
-4 chi alone, taken with flat derivatives, and only the pair's part of chi contributes (run 1130). For (W) it
is computed from the full metric. If (T) is the second order of (W), the two agree as the masses go to zero,
the difference shrinking in proportion to the masses.
Closed form of k for two rods tried against run 1137's quadrature first.

## Predictions
X0. One body in Weyl's coordinates: Cotton tensor zero (1e-15 of its second slopes).
X1. Pair: Cotton tensor of (W) over that of -4 chi (pair's part), entry by entry at a place off the axis: tends to
    one; relative difference under 20% at masses (0.2, 0.15) and halving when the masses are halved.

## First result
Closed form of k for two rods confirmed against run 1137 (between the bodies -0.01342678 both ways).
X0. Held: one body: Cotton tensor 1.4e-14.
X1. FAILED: exact pair's Cotton tensor is larger than that of -4 chi (pair's part): largest entries 4.516e-6 against
    2.856e-6 at masses (0.2, 0.15), and the entry-by-entry difference is 65% at all three sets of masses. Both go as
    m1 m2; the difference does not shrink.

## What is missing (second prediction)
The exact pair is HELD: on the line between the bodies there is a push F = m1 m2/d^2 (to this order). Paper III:
a pair held at rest comes out right only if what holds it writes its stress (`pair_held`). A stress T_zz = s F on
the segment has the potential Psi_zz = s F ln[(r1 + r2 + d)/(r1 + r2 - d)], and by (eq:rule) it enters space as
4 Psi_zz on the zz entry (the rest is alike in all directions and does not count here).
X2. Cotton tensor of the exact pair = that of -4 chi (pair's part) + that of 4 Psi_zz zz, for one sign s, entry by
    entry within 5% at the smallest masses, the difference halving with the masses.

## Second result (strut1138.py)
X2. Held: with the strut's stress added as a PUSH (s = +1), the exact pair's Cotton tensor equals that of the tensor
    count plus the strut, entry by entry, to 0.02%, 0.01%, 0.00% of the largest entry at masses (0.1, 0.075),
    (0.05, 0.0375), (0.025, 0.01875): the difference halves with the masses. As a pull it is 82% off; without the
    strut 41% off (as a fraction of the exact pair's largest entry).

## What it means
The exact field of a held pair and paper III's second order are the same thing, once what holds the pair is
counted: space's shape for the pair = -4 chi from the field's own stress + 4 Psi from the stress of the strut
(a push m1 m2/d^2 along the line between the bodies), with the paper's own weight 4. Entry by entry, to parts in
ten thousand, improving as the masses shrink.
So three accounts of a pair now fit together: free at an instant (two shares, no shape part; run 1129, 1130);
held, to second order (tensor count + the holder's stress; this run); held, exact (Weyl; run 1137), where the
holder shows as the gap round the line between the bodies.
