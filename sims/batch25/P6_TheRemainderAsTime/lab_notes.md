# P6: TheRemainderAsTime

Machine side (E8 and E9 stack, `FourSeats`, `DayOutFromHub`).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part P searches (`CRY-244`, `CRY-254`, `CRY-1468`, `CRY-1495`).

## Predictions (before running)
1. Under `Mc9^30` (`DayOutFromHub.thirty_is_shift_out`), `ofPair h n` maps to `ofPair h (n - daySum h)` (`betaC = -dayVec`).
2. Therefore, starting a matter quadruple `(copy 1, 2, 3, 4)` at frame `n`, after one 30-tick day `Mc9^30` their stack frames sit at `(n - F, n - F + 1, n - F + 2, n - F + 3)` (relative shifts `0, 1, 2, 3` along the stack), and for `n <= 5`, `R_n` shifts differ identically by `(0, 1, 2, 3)`.

## Results (all exact)
- Prediction 1 HELD: `Mc9^30 (ofPair h n) = ofPair h (n - daySum h)` on all `240` roots.
- Prediction 2 HELD: after one day of `W_E9`, copies `1..4` sit at relative stack levels `(0, 1, 2, 3)` (`-F, -F+1, -F+2, -F+3`), whereas static `C4_E9` (without ticking) places them at `(0, 0, 0, 1)` (`FourSeats.seat`).

## Slips and limits
- Sign convention matches `DayOutFromHub.thirty_is_shift_out` (`betaC = -dayVec`); reversing the day sign reverses `(0, 1, 2, 3)` to `(0, -1, -2, -3)`.
