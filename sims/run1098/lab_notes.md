# Run 1098: parts a third of a turn apart (2026-11-20; probing)



By hand: three parts d_k sqrt2 cos(w t + 2 pi k/3). Each pair has cross term cos(third turn) = -1/2. If the
d_k are the three axes with equal size a, b(t) has constant length a sqrt3 and winds round the diagonal
n = (1,1,1)/sqrt3: sum of its components is zero, sum of squares 3 a^2. Time-mean of b b^T =
(3 a^2 / 2)(1 - n n^T): the two directions across the diagonal shortened alike.

## Predictions (single waves, light, dwell 0.25; run 1097's code)
R1. Three equal parts on the axes, a third apart, a = 0.2: table = cos^2(dwell) (1 - sin^2(a sqrt3) (1 - n n^T)/2),
    off by less than 1e-3 of... at most 2% of the part, for periods 12 to 96; spin states together (1e-6
    relative). I.e. the remainder of run 1097 (a quarter to a third) is gone, because the size never
    passes through zero. Unsure.
R2. Period 3 and 6 steps (a turn in thirds, step by step): worse than long periods, but I do not know how
    much.
R3. Two parts a third apart: cross term -1/2 (as run 1097's cosine rule), with run 1097's remainder still
    there (size not constant).
R4. Three unequal parts at any angles, a third apart: size not constant, remainder back.

## Results
R1. FAILED. The size is constant as said (0.3464 at every step), but the table is still off by 10% of the
    part at periods 24 to 96 (9% at half the size), not falling with the period. And the two spin states
    come APART: 0.3 relative to the energies probed (0.08 at half the size), far more than for the plain
    swing of run 1097 (1e-3). So zero crossings were not the cause of run 1097's remainder; my guess was
    wrong.
R2. Period 3: off by 150 to 180% of the part, spin states apart 0.8. Period 6: 29%. A turn in thirds step
    by step does not read as its mean.
R3. Held: two parts a third apart have cross term -1/2 (with it 4e-3, without 1.2e-2), the cosine rule.
R4. Held: three unequal parts: size 0.345 to 0.377, off by 16%, spin states apart 0.4.
Extra: a winding of constant size about z, x or a slanted axis: the same (12 to 14% off, spin states apart
0.2 to 0.3). Nothing special about the cube's diagonal.

## What it means
A direction that winds in time, the same at every cell, drives the two spin states apart by an amount
that does not depend on the period: it acts on the spin like a turning, on top of shortening. That is not
what the count needs. In space the helix of run 1080 kept the spin states together. So windings in time
are not, as built, how parts are kept apart. Not looked into: whether the split is the turning of a
rotating body's field (part 7) in another guise.
