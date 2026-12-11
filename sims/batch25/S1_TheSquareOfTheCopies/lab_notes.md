# S1: TheSquareOfTheCopies (reproducing runs 1912 and 1914)

Machine side. E8 only; no E12, no clocks, no masses.
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- `.venv/bin/python scripts/registry.py find square copies joint A3` -> 183 hits (`CRY-694`, `CRY-1468`, `CRY-1470`, etc.).
- `.venv/bin/python scripts/seen.py square copies A3 four` -> `CRY-250`, `CRY-253`, `CRY-254`, `CRY-562`, `CRY-1467`, `CRY-1468`, `CRY-1470`.
- Second search: `registry.py find four seats closing node` / `seen.py closing node orbit level` -> `CRY-254` (`FourSeats.lean`).

## Predictions (before running)
1. `C4 = s_theta s_8 s_7` has order 4, charpoly `(x-1)^5 (x+1) (x^2+1)`, fixes 40 roots, and partitions the 240 roots into 45 orbits of 4 (180), 10 orbits of 2 (20), and 40 fixed roots.
2. `C4` does not commute with `W`; `C4^2` is a product of two commuting reflections in the joint `A3`.
3. The four fixed vectors `C4^{-i} dayVec` have squared length 30 each, circulant Gram `(30, 24, 22, 24)`, rank 4, and give 147 distinct frames on the 240 roots.
4. Over the 256 acyclic orientations of affine E9, the Gram takes three forms with counts `128, 64, 64` (ranks 4, 4, 3).

## Results (all exact, reproduced from scratch)
- `dayVec = [3, 6, 8, 15, 10, 6, 3, 1]`, `<dayVec, dayVec> = 30`, `W dayVec = dayVec`, `W^30 = 1`.
- `C4 = s_theta s_8 s_7` has exact order `4` (`C4^4 = 1`, `C4^2 ≠ 1`), preserves the E8 form, and does not commute with `W`.
- Prediction 1 HELD: charpoly is `x^8 - 4x^7 + 6x^6 - 4x^5 + 4x^3 - 6x^2 + 4x - 1 = (x-1)^5 (x+1) (x^2+1)`; `+1` eigenspace is 5-dimensional (`alpha_1..alpha_5`); `40` roots are fixed; orbits are `45` of size `4` (`180`), `10` of size `2` (`20`), `40` fixed.
- Prediction 2 HELD: `C4^2 = s_{r1} s_{r2}` for the commuting orthogonal root pair `r1 = alpha_7 + alpha_8 = (0,0,0,0,0,0,1,1)` and `r2 = theta - alpha_8 = (2,3,4,6,5,4,3,1)` (with `<r1, r2> = 0`), plus their negations (4 ordered pairs).
- Prediction 3 HELD: `C4^{-i} dayVec` (`i = 0..3`) are `[3,6,8,15,10,6,3,1]`, `[1,3,4,9,5,2,3,1]`, `[-1,0,0,3,0,-2,-1,1]`, `[-3,-3,-4,-3,-5,-6,-5,-3]`, each of squared length `30`, circulant Gram `[[30,24,22,24],[24,30,24,22],[22,24,30,24],[24,22,24,30]]`, `det = 25600 = 160^2 ≠ 0` (rank `4`), giving `147` distinct frames across the `240` roots.
- Ladder check (reading B): all `64` matter roots give `F, F+1, F+2, F+3` cyclically (`copy 1: (0,-3,-2,-1)`, `copy 2: (0,1,-2,-1)`, `copy 3: (0,1,2,-1)`, `copy 4: (0,1,2,3)`), matching `sims/run1914/out.txt` line 100 identically (note: `sims/run1914/lab_notes.md` line 19 swapped copy 1 and copy 4 in prose when summarizing its own `out.txt`).
- Prediction 4 HELD: over all 256 acyclic orientations, Gram rows are `(30,24,22,24)` × `128`, `(30,21,28,21)` × `64`, and `(30,25,20,25)` × `64`.

## Slips and limits
- Initial script assertion swapped copy 1 and copy 4 step sign following the prose typo in `run1914/lab_notes.md`; corrected against `run1914/out.txt` and `Families.lean`.
- `C4` fixed on standard order; orientation test varies the reflection order of `W` only.
