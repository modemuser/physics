# Run 1096: the tensor count as a mean of one direction per cell (2026-11-20; probing)

Bodies are spread over many links, average over them; "a link that works in both regimes ... pull ropes."

By hand. Laplacian(chi_ab) = d_aU d_bU, so the table the count adds is
   T_ab(x) = -4 chi_ab(x) = (1/pi) sum over cells x' of g_a(x') g_b(x') / |x - x'|,     g = grad U.
A sum of one-direction parts g g^T, one from every cell where the field has a slope, weight 1/distance,
no cross terms. A body over many cells reads the mean of b b^T over the cells (run 1080). Same form.

## Tests and predictions
A1. Grid 64^3, one lump and two lumps: T is positive (smallest eigenvalue >= 0 everywhere, to rounding).
A2. One direction per cell holding ALL arriving directions summed can show at most a rank-one table beyond
    the dwell. Measure: with eigenvalues l1 >= l2 >= l3 of T, the dwell takes l3; share not reachable by one
    direction = (l2 - l3)/(l1 - l3). One round lump: 0 (by symmetry; unless the radial eigenvalue is the
    smallest, then 1). Two lumps: well above 0 between and beside them (I guess 0.2 to 0.5).
C1. Wave over cells, pattern along x, period 64 (run 1080's code; mass 0.3, dwell 0.25): each cell holds ONE
    of three directions (at random angles, sizes about 0.2), drawn afresh per cell. The table's change equals
    the mean over cells of the single-direction changes within 10%; spin states alike (1e-10). Unsure: run
    1080's sharp pattern failed.
C2. The same with each draw held for blocks of 4, 8, 16 cells: no better or worse than C1 by more than a
    factor 2.
C3. The same three directions carried by smooth cosines (run 1080's Q6, as the reference): within 3%.

## Results
A1. Held. Direct sum over cells at four points: smallest eigenvalue over trace 0.29 to 0.33. T is positive,
    and close to the same in all directions (1/3 would be exactly so): most of the count goes to the dwell.
A2. One round lump: share one direction cannot show: median 0.02, largest 0.12 (the box's corners): one
    direction is enough, as symmetry says. Two lumps: median 0.14, a quarter of the cells above 0.22, up to 1.
    Within my guess. So summed into one direction per cell, two bodies are not read right.
C1. FAILED badly. One direction drawn per cell: the table is off the mean of the single ones by 60 times the
    wanted change, rest energy shifted by -5e-2, spin states apart by 3e-2.
C2. FAILED: held for blocks of 4, 8, 16 cells the table is still off by 12 to 23 times the wanted change;
    rest energy -4e-3. Spin states come together for long blocks (1e-15 at 8 and 16, mostly).
C3. FAILED my bound: smooth cosines (periods 64, 32, 21) off by 24%, not 3%. In line with run 1080's
    1/period^2 at these short periods; my bound was careless.
So a jump of the direction between neighbouring cells acts at first order in the jump, far more than the
second-order shortening being read. Run 1080's sharp pattern said the same.

## What it means
- The count IS a sum of one-direction parts with no cross terms, and positive. Our averaging has the
  right form.
- But the cells cannot hold the parts side by side as sharply different directions. The direction must
  change smoothly, and the parts stay apart only if they ride on different smooth patterns (as the three
  cosines do).
- Open, by hand only: parts that arrive with different windings (each source's own phase) would be such
  patterns. But an arriving direction weakens as 1/distance, so its square goes as 1/distance^2; the count
  needs 1/distance. Not tested, and I do not see how to mend the weight.
