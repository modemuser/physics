# P1: ProductsAndRemainder

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- `.venv/bin/python scripts/registry.py find products remainder storey ladder` -> `CRY-1465`, `CRY-1466`, `CRY-1467`.
- `.venv/bin/python scripts/seen.py remainder copy difference six` -> `CRY-1468`.

## Predictions (before running)
1. `f(s_k alpha) = F - c_k p_k` for all `k=1..8` and all `240` roots (`c = (-2,-3,-2,6,-1,-1,-1,-1)`).
2. Storey-`n` decomposition `(p_1..p_n, R_n)` gives exact counts `(5/13/37, 13/23/91, 29/21/164, 51/9/198, 83/11/224, 127/5/238, 183/5/240, 240/1/240)` and `R_8 = 0`.
3. Across all 256 orientations, `|c_1| = 2, |c_2| = 3` (`64` each for the 4 sign pairs) and `c_3 in {-4,-2,2,4}` (`32` each for the 8 sign/value triples).

## Results (all exact)
- All 3 predictions HELD on all 240 roots and all 256 orientations.

## Slips and limits
- None.
