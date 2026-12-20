# Run 2286: the electron's line in time: histories on the stack (alpha, n), marked by their frame level

## Searched first
`registry.py find "stack level" / "level after" / shear / "frame level"`; tick.level_after, tick.stack_level_after
(CRY-034, CRY-1348, CRY-056: on E9's stack a root steps frame to frame by its bit, level_(t+1) = level_t - g_t,
g_t = <W^t alpha, theta>; a day moves it by -f). Runs 2282-2285 (signed histories in one E8: no hierarchy).
New: histories carry their level; histories ending on different levels are marked (distinguishable) and do not
interfere; only those ending on one level add with signs.

## Rules (as run 2282, plus)
- Each tick the line with root a moves level n -> n - <a, theta>, then ticks a -> W a, then may take a mass corner
  with a vacuum root h at level 0 (the line keeps its level).
- A_k(N, n): signed sum over histories with k corners from e_L at level 0 back to e_L at level n; C_k(N, n) unsigned.
- The day's mass matrix by level: B_n, the signed first-order sums e_L (level 0) -> e_R (level n).

## Predictions
1. Sorting by level breaks run 2282's random-like cancellation: within one level |A| / C is much larger than 1/sqrt C.
2. The three mass levels (k = 0, +-1, +-2) sit on different frame levels after a day.
3. If their level differences are whole numbers, lambda_12 per level gives a hierarchy (guide: gaps ~ 23 and 12).

## Results (`out.txt`)
- Check: a free e_L drops 3 levels a day (tick.level_after agrees). Day sums: e_L 3, e_R (ebar) 6, vacuum Higgs +-3;
  the level a line drops per day is its day sum, -6Y: how fast a line climbs the stack is its hypercharge.
- Prediction 1 HELD: sorted by end level, the signed sums are a fixed share of the count, far above random:
  N = 240, k = 2: 0.063 (levels -23..-1) and 0.093 (-48..-25), against 1/sqrt C = 0.005-0.01; k = 4: ~0.003 against
  ~1e-5. The marks make the sum coherent. The end level records how long the line was right-handed (e_R drops twice as
  fast); level -24 (8 days x 3) is where the two corners close at once (ratio 0.16, opposite sign).
- Prediction 2 FAILS in the tick's frame: all five families of e_L (and of e_R) have the same day sum, so the frame
  level cannot tell the mass levels apart.
- Old labels (CRY-1535): the electron of copy g drops 7 - g levels a day (6, 5, 4, 3), its right partner (-e^c) 1 + g
  (2, 3, 4, 5). The left and right parts of a copy separate on the stack by 6 - 2g levels a day: 4, 2, 0, -2.
## Reading (a lead, not tested here)
If a mass zigzag between left and right is suppressed by how fast its two parts separate on the stack (they become
distinguishable: marked), copy 1 is lightest, copy 2 next, copy 3 heaviest (left and right climb together), copy 4
mirrors copy 2. That orders e < mu < tau with the copies 1, 2, 3. A rule linear in the gap gives equal steps
(lambda^2D each), while the measured steps are lambda_12^23 and lambda_12^12: not linear. Caveat: in the old labels the
mass corners through Higgs-shaped roots join different copies (runs 2271, 2280), so the same-copy zigzag needs two
corners; the actual level-resolved amplitudes per copy are the next computation.
