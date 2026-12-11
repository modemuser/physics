# run2138: the plate, phases 1 to 3 (notes/PLATE-PLAN.md)

**Searched first** (registry find + seen.py, two rounds): no record of a plate, a hologram, parallax or a kernel K_theta.
Mercator (CRY-1281/1312/1314/1556) and the observer's angle (BOT-119..134) act on one share at one place; the frame map
F (CRY-1512/1515/1520) maps one root to an E12 vector. An independent read-only check (subagent) agrees.

**Plate**: periodic L x L, L = 8, 16, 32; K = 4 chronons a pixel; every tick the tick T at every pixel (a permutation
of the 240 roots), then four link sub-steps (direction 1/2, even/odd), one event per link. Couplings from the records:
X2 (run2133's reflection, chronons stay), X2s (X2 and the pair exchange pixels), LIN (the adopted event of two on
amplitudes). Run's choices: K, L, start, greedy matching in slot order, sub-step order, the exchange in X2s.

## Predictions (given before running) against results
| prediction | result |
|---|---|
| X2 keeps the count, is not reversible | held, exact: 26,880 meeting pairs go to 480 distinct outcomes; every pair ends with product +-2 (barred) |
| X1 does not keep counts | by definition (one chronon born a meeting); not run |
| LIN reversible, norm kept, root-blind | held: norm 1 - 3e-15, backward run returns the start to 9e-15; root content is the same at every pixel to 5e-15 (channels never mix with place) |
| No K_theta in the records (phase 2) | held (and the subagent's check) |
| Phase 3: rays do not meet in one scene beyond a shuffled control | held: 30 tests of correlation between a chronon's plate displacement and its root's direction (5 plate planes x 6 runs), z-scores -2.3..+2.5 with random signs; ray-intersection residual of the centre's chronons at or above the control in 4 of 5 runs (one -1.6 sigma at L = 8; one run had no usable rays) |
| LIN: rays all parallel (flat picture, no depth) | held exactly: spread of ray directions 1e-15 |

Also seen: meetings 1.55 a chronon a tick (every arm); X2s moves chronons across the whole plate within 11 ticks
(mean-square displacement about L^2/3, then flat): transport is not diffusive; not chased.

## Phase 3 candidate (put in, not from the records)
A chronon's direction in space s(a) = sum_i f(C4^i a) t_i, the spatial part of v(a) (t_i the tetrahedron from E12's form,
|t|^2 = 3/4, t_i.t_j = -1/4); 27 distinct directions, 40 roots with s = 0; the plate's plane in that 3D is free (5 tried).

## Limits
One candidate K only; with no K_theta in the records the parallax test can only reject this candidate, not the plate.
What would be needed: a coupling that ties a link of the plate to something in E8 (e.g. the four links read as C4, the
turn of the four links, CRY-1512), so that root and place correlate. Slip: first run crashed (control drew s = 0 roots); fixed.
