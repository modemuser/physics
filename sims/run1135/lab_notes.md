# Run 1135: the next rung: do the solids close up? (2026-11-20; probing)



Space at one instant, bodies at rest. A lattice of n^3 cells, each cube cut into six solids of four cells
along one body diagonal (seven kinds of link per cell: three along the axes, three across the faces, one
through the body). Every link gets a length from the ruler: |step| x psi(one end) x psi(other end), with paper
one's ruler psi^2 = L, psi = 1 + u = 2 omega. Round every link the solids' angles are added; the gap is a full
turn less that sum. (This is Regge's way of reading curvature off link lengths.)
By hand, from the continuum: sum over links of gap x length = half the integral of the curvature scalar, and
for this ruler that is -4 x integral of psi lap(psi) = 8 pi x integral of psi rho for lap(u) = -2 pi rho.
So: no gaps where there is no matter; the gaps add to 8 pi (mass, weighed by psi).

Lump: density a bell of width 2.5 cells and mass 1.2 (u about 0.2 at the centre), box 32^3 closed on itself.

## Predictions
G0. Flat space (psi = 1): every gap zero to 1e-12, for all seven kinds of link.
G1. Paper one's ruler: the total of gap x length is 8 pi x sum(psi rho) within 5%.
G2. Outside the lump (beyond 9 cells): the gaps there add to under 3% of the total.
G3. A ruler right only to first order (psi^4 replaced by 1 + 4u): gaps in empty space, adding beyond 9 cells
    to more than three times what G2 finds.

## First pass
G0. Held: flat space closes to 5e-15 for all seven kinds of link.
G1, G2, G3: wrongly posed. In a box closed on itself the field of a lump comes with a thin uniform density of the
opposite sign everywhere, so "outside" is not empty. The gaps beyond 9 cells add to -27.416; the continuum's
half-curvature for that same region is -27.464 (0.2% apart); for the first-order ruler -25.053 against -25.106.
So the solids read off the ruler's curvature correctly; my three predictions were about a different situation.

## Second pass (prediction)
A ball of uniform density, radius 4, mass 1.2, with its exact field (inside (m/4R)(3 - r^2/R^2), outside m/2r), no
closed box: link lengths straight from the formula, sums taken within 13 cells of the centre.
G4. The gaps within 5.5 cells add to 8 pi x sum(psi rho) within 5% (the ball's edge is cut coarsely by the cells).
G5. Between 5.5 and 13 cells the gaps add to under 2% of that.
G6. With the ruler right to first order only: between 5.5 and 13 cells the gaps add to the continuum's
    12 x sum((1 + 4u)^(-3/2) |grad u|^2) within 5%, which is more than 10% of G4's total: gaps in empty space.

## Second pass: results (ball1135.py)
G0. Flat space closes to 5e-15.
G4. Narrowly failed its bound: the gaps within 5.5 cells add to 35.35; 8 pi sum(psi rho) = 33.38; ratio 1.059 (bound
    5%). The ball's edge is cut coarsely by the cells (radius 4).
G5. Held: between 5.5 and 13 cells the gaps add to +0.17, 0.48% of the inner total; shell by shell 0.099, 0.046,
    0.016, 0.010, dying away. (Single gaps there are up to 2e-2 of either sign, one kind of link against another;
    they cancel in the sum.)
G6. Held: with the ruler right to first order only, the gaps between 5.5 and 13 cells add to +3.82, the continuum's
    figure 3.69 (ratio 1.03), 10.8% of the inner total; shell by shell 1.16, 1.24, 0.83, 0.59 against 1.09, 1.20,
    0.81, 0.58.

## What it means
Laid side by side, the solids of four cells with paper one's ruler close up where there is no matter, and
where there is matter the gaps add up to 8 pi times it (weighed by psi), to 6% on this coarse ball. With a
ruler that is only right to first order they do not close in empty space, by the amount the continuum
gives, to 3%. So "the gap is the matter" holds for the ruler of paper one, read purely from link lengths.
This is space at one instant, bodies at rest: Einstein's equations reduce there to this one statement.
Not done: the solids of five cells in space and time, with the clock's and the flow's links, where the
gaps would give all of Einstein's equations; any motion; the pair's part.
