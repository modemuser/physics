# Run 1124: the rule in field times flow with the lattice's differences (2026-11-20; probing; static)



In the lattice's variable, the offsets F = g_0i / N^2 (by hand from run 1123: only the link-weight number
changes with the variable):
   lap F - (15/4)(g.grad)F + (7/2) g_j d_i F_j - (7/2) g_i (div F) = source,     g = grad U.
The two cross terms are self-adjoint: they are what the energy  -(7/4) U [d_iF_j d_jF_i - (div F)^2]  gives
(by hand). The pattern A:A^T - (tr A)^2 is that of the tensor count's weights in paper III.
Static test, 64^3. Laplacian = 2 (mean over the eight corners - 1), as the lattice has it; slopes by
differences over two cells either way (which stay in the corner-mean's own class of cells). A lump of mass M
= 1, width 1.5, with U = M/r far from it (units: g = 2 pi; a constant added to U so that it matches M/r
between 6 and 14 cells, the box being closed).
(a) the lump moving at V: first order F1 = -4 U V. Second order from the rule. Exact: F2 = -(15/2) U^2 V.
(b) the lump turning rigidly about z: first order F1 from the lattice's static solution of its
    energy x speed with the strength -4g. Second order from the rule. Exact: F2 = + U F1.
Read between 5 and 13 cells from the centre, by fitting F2 against U^2 V (resp. U F1) with a free constant.

## Predictions
L1. (a): fitted number -(15/2) within 10%.
L2. (b): fitted number +1 within 10%.
L3. With the link weight alone (the cross terms left out): (a) unchanged, (b) 15/8 in place of 1 (by hand).

## Results
First fit (F2 against U^2 V, or U F1, and a constant only): +12.9 for -7.5 and -0.68 for +1, with large
scatter. Wrong fit, not a wrong rule: the exact fields are for a point body, where U is harmonic everywhere
outside. A lump has an inside, where it is not, and there the rule's second order picks up a part with the
FIRST-order shape (U V, resp. F1): the lump's strength counted anew because of its own field. I had not
allowed for it. Second fit, with that shape allowed as well:
L1. Held: (a) -7.10 for -7.5 (5% low), scatter about the fit 1.7%; with it 4.98 x U V of the first-order shape.
L2. Held: (b) 0.977 for 1 (2% low), scatter 11%; with it -0.24 x F1.
L3. Held: with the link weight alone (a) is unchanged and (b) gives 1.776 (by hand 15/8 = 1.875), scatter 3%.
Also: the turning lump's first-order flow is -0.0891 x (z x x)/r^3 against -4 J/2 = -0.0900 from its angular
momentum (1%); the lump's field is 0.9885/r (1%).

## What it means
With the lattice's own Laplacian and differences, a body of finite size, and a closed box, the rule gives
the second-order parts of both exact fields: -(15/2) U^2 V round a moving body and U F1 round a turning
one, to 2-5%; without the cross terms the turning body comes out at 1.78 instead of 1.
New and not in the exact fields: for a lump, second order also changes the size of the first-order flow,
by an amount that depends on its inside (here +5 U V and -0.24 F1 in these units). For a point body that
is hidden in what one calls its mass and angular momentum. It is the paper's open question of the strength
of the sources at second order, not settled here.
Static only. Not done: the rule in time; the balance of momentum with the cross terms (their energy is
-(7/4) U [d_iF_j d_jF_i - (div F)^2], so the flow must write into U); a body reading these offsets.
