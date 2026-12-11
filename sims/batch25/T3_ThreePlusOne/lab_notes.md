# T3: ThreePlusOne (`E3 = A2 x A1`)

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part T searches (`CRY-1465`, `CRY-1466`, `CRY-1468`).

## Predictions (before running)
1. `W(E3) = <s_1, s_3> x <s_2>` has size 12, its 12 fixed vectors have Gram rank 4, and the variance `(1/12) sum (f_g - R_3)^2` gives the exact quadratic form on `(p_1, p_2, p_3)`.

## Results (all exact)
- `|W(E3)| = 12` (`S3 x Z/2`), `12`-vector Gram rank = `4`; orbits on `rl`: `{1: 30, 2: 21, 3: 30, 6: 13}` (`94` orbits); distinct `(p_1, p_2, p_3)` = `29`.
- Exact variance identity across all `240` roots:
  `(1/12) sum_{g in W(E3)} (f_g(r) - R_3(r))^2 = 4 Q_A2(p_1, p_3) + (9/2) Q_A1(p_2) = (8/3)(p_1^2 + p_1 p_3 + p_3^2) + (9/4) p_2^2`.
- Triangle turn of three `T3 = s_1 s_3` (order `3`) partitions `rl` into `72` fixed roots and `56` orbits of size `3` (`3 * 56 = 168`).

## Slips and limits
- Predicted one scalar ratio between `Q(p_1, p_2, p_3)` and `p^T C_3^{-1} p`; actually `E3 = A2 x A1` splits into two irreducible factors so `A2` gets factor `4` (`8/2`) and `A1` gets factor `9/2`.
