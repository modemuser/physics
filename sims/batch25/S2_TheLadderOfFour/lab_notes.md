# S2: TheLadderOfFour (label-free characterization of the 128 ladder roots and 52 other 4-orbit roots)

Machine side. E8 only; no particle labels in the theorem statements.
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`registry.py find square copies joint A3`, `seen.py square copies A3 four`, `CRY-254`, `CRY-1468`, `CRY-1470`).

## Predictions (before running)
1. The 128 ladder roots are characterized label-free as `{v in rl : v[5] odd}` (`|<v, w6>| in {1, 3}`), split into 64 with `v[5] in {1, -3}` (cyclic steps `+1,+1,+1,-3`) and 64 with `v[5] in {-1, 3}` (cyclic steps `-1,-1,-1,+3`).
2. The remaining 52 roots in 4-orbits have `v[5] in {0, ±2}` (even on node 6) and never form a step-1 ladder in any of the 256 orders.
3. For every ladder root, `T = 4 F_min + 6` and `e2 = 6 F_min^2 + 18 F_min + 11` (always odd).

## Results (all exact)
- Orbit counts on `rl` (240 roots): `180` in `4`-orbits (`45` orbits), `20` in `2`-orbits (`10` orbits), `40` fixed (`1`-orbits).
- Prediction 1 HELD: `{v in rl : v[5] % 2 != 0}` has size `128` and equals the exact set of ladder roots (`sorted(f) = [F_min, F_min+1, F_min+2, F_min+3]`), splitting cleanly into:
  - `64` forward ladder roots (`v[5] in {1, -3}`, cyclic steps `+1, +1, +1, -3`, `A3` inner products `(p_7, p_8, <v, theta>)` in `{(0,0,-1), (-1,0,0), (1,-1,0), (0,1,1)}`, `16` each);
  - `64` reverse ladder roots (`v[5] in {-1, 3}`, cyclic steps `-1, -1, -1, +3`, `A3` inner products in `{(0,-1,-1), (-1,1,0), (1,0,0), (0,0,1)}`, `16` each).
- Prediction 2 HELD: the remaining `52` roots in `4`-orbits (`13` orbits) all have `v[5] in {-4, -2, 0, 2, 4}` (even):
  - `40` roots (`10` orbits, `v[5] in {-2, 2}`): `sorted(f) = (F_min, F_min+2, F_min+2, F_min+4)` (pattern `(a, a+2, a+4, a+2)`), with `T = 4 F_min + 8` and `e2 = 6 F_min^2 + 24 F_min + 20` or `22` (depending on cyclic order).
  - `12` roots (`3` orbits, `v[5] in {-4, 0, 4}`, `T = 0`): `8` roots with `(a, a, a, a+4)` or `(a-4, a, a, a)` type `(-3, 1, 1, 1)` / `(-1, -1, -1, 3)` (`T = 0, e2 = -6`, step size `4`, NOT `1`!) and `4` roots with `(-2, -2, 2, 2)` (`T = 0, e2 = -8`).
  - Across all `256` acyclic orientations, the `128` odd-`n_6` roots form a sorted `[1, 1, 1]` ladder in `256/256` orders, and the `52` even-`n_6` 4-orbit roots form `[1, 1, 1]` in `0/256` orders.
- Prediction 3 HELD: for all `128` ladder roots, `T = 4 F_min + 6` and `e2 = 6 F_min^2 + 18 F_min + 11` (always odd).
- The `20` roots in `2`-orbits (`10` orbits) have `v[5] in {-2, 2}`, `(n_6, n_7, n_8) in {(-2,-1,-1), (2,1,1)}`, `(p_7, p_8, <v, theta>) in {(1,-1,-1), (-1,1,1)}`, and day-sum pattern `(a, a+2, a, a+2)` or `(a+2, a, a+2, a)` with `T = 4a + 4`, `e2 = 6a^2 + 12a + 4` (`-2, 4, 22, 94`).

## Slips and limits
- None.
