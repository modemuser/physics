# P2: TheGenerationIsTheDaySum (with P3 and P4 calculations)

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part P searches (`CRY-1467`, `CRY-1468`, `CRY-253`, `CRY-254`).

## Predictions (before running)
1. All 12 `A3` roots have `p_1 = p_2 = p_3 = p_4 = p_5 = 0` (to storey 5), so `R_n(alpha) - R_n(beta) = F(alpha) - F(beta)` on copy differences for `n = 0..5`.
2. Over all 256 orientations, `b_ord` is regular on `A3` (`<r, b_ord> != 0` for all 12 `A3` roots), spacing the four copies by `1` in all 256 orders.

## Results (all exact)
- Prediction 1 HELD: `p_1..p_5 = 0` for all 12 `A3` roots (`p_6 in {-1, 0, 1}`).
- Prediction 2 HELD: `<r, b_ord>` over the 12 `A3` roots takes the exact sorted multiset `(-3, -2, -2, -1, -1, -1, 1, 1, 1, 2, 2, 3)` in all `256/256` orientations (never zero).

## Slips and limits
- None.
