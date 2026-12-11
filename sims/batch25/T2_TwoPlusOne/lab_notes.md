# T2: TwoPlusOne (`E2`)

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part T searches (`CRY-1465`, `CRY-1466`, `CRY-1468`, Batch24 `TheLatchTurnsInFour`).

## Predictions (before running)
1. Batch24's `(A, x, y)` in `L2/L3` (`TheLatchTurnsInFour`) equals `A = 2 R_2 = (latch_sum / 2)`, `x = -2 p_1`, `y = -3 p_2`, and `{dayVec, s1 dayVec, s1 s2 dayVec, s2 dayVec}` has rank 3 with 91 distinct frames.

## Results (all exact)
- Verified on all `240` roots: `2 * R_2 = 2 F + 2 p_1 + 3 p_2 = (f_0 + f_1 + f_2 + f_3) / 2` (`tA` in `TheLatchTurnsInFour`), `tX = -2 p_1 - 3 p_2`, `tY = 2 p_1 - 3 p_2` (or components `(-2 p_1, -3 p_2)`).
- `<s_1, s_2>` orbits on `240` roots: `{1: 60, 2: 66, 4: 12}` (`240 = 60 + 132 + 48`).
- `G_2 = [[30,26,17,21],[26,30,21,17],[17,21,30,26],[21,17,26,30]]`, rank `3`; distinct `(p_1, p_2)` = `13`, `R_2` = `23`, frames = `91`.

## Slips and limits
- None.
