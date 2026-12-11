# T1: OnePlusOne (`E1`)

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Part T searches: `registry.py find storey E1 E2 E3 A2 A1 rank` (`CRY-1465`, `CRY-1466`, `CRY-1468`, `CRY-809`).

## Predictions (before running)
1. E1 (`<s_1>`) produces 2 fixed vectors `{dayVec, s_1 dayVec}` with Gram `[[30,26],[26,30]]` (`det = 224`, rank 2), and `p_1` takes 5 values while `R_1 = F + p_1` takes 13 values (`37` frames).

## Results (all exact)
- `G_1 = [[30, 26], [26, 30]]`, `det = 224`, `c_1 = -2`.
- `<s_1>` orbits on `240` roots: `{1: 126, 2: 57}` (`p_1` distribution `{-2:1, -1:56, 0:126, 1:56, 2:1}`).
- Distinct `(p_1)` = `5`, distinct `R_1` = `13` (`[-6..6]`), distinct `(F(v), F(s_1 v))` frames = `37`.

## Slips and limits
- None.
