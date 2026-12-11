# P3: TheLadderDiesAtSix

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part P searches (`CRY-1467`, `CRY-1468`, `CRY-254`).

## Predictions (before running)
1. Node 6 joins node 7 (`<alpha_6, alpha_7> = -1`), so at `n = 6` `p_6` takes nonzero values on the `A3` carriers (`p_6(a_7) = -1`), breaking the copy invariance of `R_5` (`3` distinct values at `E6`, `3` at `E7`, `1` at `E8`).

## Results (all exact, from `sims/batch25/P2_TheGenerationIsTheDaySum/run.py`)
- Exact `E6`, `E7`, `E8` remainder collapse on copy quadruples `(0, a_7, a_7+a_8, a_7+a_8-theta)`:
  - `n = 5`: step diffs `(-1, -1, -1)` -> relative values `(0, -1, -2, -3)` (`4` distinct, across `256/256` orders).
  - `n = 6`: `p_6(a_7) = -1, p_6(a_8) = 0, p_6(-theta) = 0`; `128` orders give step diffs `(1, -1, -1)` -> `(0, 1, 0, -1)` (`3` distinct), `128` orders give `(-1, 2, -1)` -> `(0, -1, 1, 0)` (`3` distinct).
  - `n = 7`: `p_7(a_7) = 2, p_7(a_8) = -1, p_7(-theta) = 0`; ALL `256` orders give step diffs `(0, 1/2, -1)` -> `(0, 0, 1/2, -1/2)` (`3` distinct).
  - `n = 8`: `R_8 = 0` identically (`1` distinct value `(0, 0, 0, 0)`) in ALL `256` orders.

## Slips and limits
- Calculations shared with `P2_TheGenerationIsTheDaySum/run.py` and formalized in `Physics/Tick/TheLadderDiesAtSix.lean`.
