# B2: TriangleAndJoint

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part B searches (`CRY-1468`, `CRY-254`).

## Results (all exact)
- `W(E3) = <s_1, s_2, s_3>` (size `12`) and `W(A3) = <s_7, s_8, s_0>` (size `24`) commute elementwise (`<{a_1..a_3}, {a_7,a_8,-theta}> = 0`), generating `W(E3) x W(A3)` of size `288`.
- The `288` fixed vectors `{g dayVec}` have Gram rank `7` (spanning `span(dayVec, alpha_1, alpha_2, alpha_3, alpha_7, alpha_8, theta)`), missing the 1D vector `u_miss = (-2,-3,-4,-6,-15,0,0,0)` with `p(u_miss) = (0,0,0,10,-24,15,0,0)` (storeys `4, 5, 6`; Bourbaki node 5 `alpha_5` commutes with every generator of both groups).

## Slips and limits
- None.
