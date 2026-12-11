# Run 1091: is the extra term in the tilt a relabelling? (2026-11-20; probing)



Run 1090: a field at rest lays down the tilts 4 chi_ab - 2 d_a d_b Lambda (a != b), Laplacian(Lambda) = U^2.
A relabelling x -> x + xi changes the whole table by d_a xi_b + d_b xi_a, lengths included. With
xi = -grad(Lambda) that is -2 d_a d_b Lambda for ALL a, b. Only a != b is built.

Reading used: the delay of a ray, to first order -1/2 of the sum of n.h.n along a straight line with
direction n, taken once round the box (64^3, two lumps), for many lines.

## Predictions
R1. Full table -2 d_a d_b Lambda (lengths included): the delay is zero on every line (below 1e-10 of the
    delay from 4 chi).
R2. Tilts' part alone: not zero, of the same order as the delay from the 4 chi tilts, on lines that are not
    along an axis. So the tilts alone are not the repaired ruler; the lengths are needed.
R3. Counting: the field's eight links can read only 4 of the 6 entries of a table (the three tilts and the
    sum of the lengths). Rank of the 4 link pairs' e_a e_b = 4.

## Results
R1. Held on the five lines that step to a neighbouring site (1e-17 to 1e-14 against delays of 0.1).
    FAILED my bound on the two steep lines: (1,3,0) 1e-10 (2e-9 of the chi delay), (3,1,5) 4e-6 (3e-4):
    those lines step over sites, so the sum samples the field coarsely; my bound forgot that. Not the rule.
R2. Held: the tilts' part alone gives delays 0.3 to 2.6 times those of the 4 chi tilts. So it is NOT a
    relabelling by itself, and the three tilts as built are not the repaired ruler.
R3. Held: rank 4. The eight links see the three tilts and the SUM of the three lengths; the two
    differences of lengths are invisible to the field as built (e_a^2 = 1 on every link).

## What it means
The extra term is a relabelling only together with lengths -2 d_a d_a Lambda. Their sum is -2 U^2, which
the links can read; the two differences they cannot. The same holds for the count itself: chi_aa is as
much part of the repair as chi_ab. So the lengths are not an optional next rope: without them the tilts
give wrong readings of order one. The body can read lengths (run 1087: an axis shortened by the spread of
its direction; the direction); the field on eight links cannot read two of them.
