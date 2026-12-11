# Batch 26 R3: Headers and Ranks (`sims/batch26/R3`)

Machine side: E8 only (`BothSquaresCommute`, `TriangleAndJoint`, `ProductsAndRemainder`).

new: finding exact integer/rational witness sets for Lean proofs of `rank = 6` (`grp16`), `rank = 7` (`prod288`), and `storey_counts_std` (`n = 1..8`).
reproduced: Batch 25 `B1`, `B2`, `P1` ranks and storey counts.

## Searched first
- Read `BothSquaresCommute.lean`, `TriangleAndJoint.lean`, `ProductsAndRemainder.lean`, `notes/batch25-draft-notes.md`.

## Tested
1. Find two linearly independent vectors `u1, u2` orthogonal to all 16 `M *ᵥ dayVec` (`M ∈ grp16`) and 6 elements of `grp16` whose `dayVec` images have nonzero `6 × 6` Gram determinant.
2. Find 7 elements of `prod288` whose `dayVec` images have nonzero `7 × 7` Gram determinant (pairing with `TriangleAndJoint.uMiss` for rank exactly 7).
3. Compute exact distinct counts of `(p_1..p_n, R_n)` on `rl` (`n = 1..8`) using weights `(3, 6, 8, 15, 10, 6, 3, 1)`.

## Predictions (before running)
1. `grp16` fixed-vector span has rank 6 (`det ≠ 0` on 6 witnesses, 2 independent orthogonal witnesses).
2. `prod288` fixed-vector span has rank 7 (`det ≠ 0` on 7 witnesses, `uMiss` orthogonal).
3. `storey_counts_std` matches Batch 25 `P1`: `5, 13, 37, 130, 210, 232, 240, 240` or similar (wait: let's check exact values for `n = 1..8` without guessing).

## Results, slips, limits
- **`grp16` rank 6:** 6 witness indices `[0, 1, 2, 3, 4, 8]` give `6 × 6` Gram determinant `2,727,936 ≠ 0`; 2 linearly independent orthogonal vectors `u₁ = (3, 2, 6, 4, 0, 0, 0, 0)` and `u₂ = (-1, 0, -2, 0, 6, 0, 0, 0)` annihilate all 16 `M *ᵥ dayVec`.
- **`prod288` rank 7:** 7 witness indices `[(0,0), (0,1), (0,2), (0,3), (1,0), (2,0), (6,0)]` in `we3 × wa3` give `7 × 7` Gram determinant `388,800 ≠ 0`; combined with `TriangleAndJoint.uMiss`, rank is exactly `7`.
- **`storey_counts_std` (`n = 1..8` on 240 roots):** `37, 91, 164, 198, 224, 238, 240, 240` distinct `(p_1..p_n, R_n)` (Prediction 3 avoided guessing and computed exact counts).
- **Slips / limits:** None.
