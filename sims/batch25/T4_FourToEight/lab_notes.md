# T4: FourToEight (`p_4..p_8`)

Machine side (E8 only; Reading B/A labels checked for resolution).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part T searches (`CRY-1465`, `CRY-1466`, `CRY-1468`, `CRY-254`).

## Predictions (before running)
1. `p_1..p_3` sets color, `p_4` (the hub) resolves weak `u^c/d^c` and `e^c/nu^c`, `p_5` reaches 83 `W(A3)` kinds on `rl`, and `p_6..p_8` resolve the 4 copies.

## Results (all exact)
- Cumulative distinct tuples `(all 240 / 64 RB matter)` for `n=1..8`:
  `1:(5/3)`, `2:(13/9)`, `3:(29/12)`, `4:(51/16)`, `5:(83/16)`, `6:(127/32)`, `7:(183/48)`, `8:(240/64)`.
- In Reading B: `p_1..p_3` collapses the 16 positive species into `12` tuples (`4` collisions: `u^c/d^c` in 3 colours + `e^c/nu^c`); `p_4` separates all `16` species (`Y`/`Q`); `p_5` keeps `16` on positive matter while separating all `83` `W(A3)` orbits on `rl`; `(p_6, p_7, p_8)` distinguishes the 4 copies (`(p_7, p_8) = (-1,0), (1,-1), (0,1), (0,0)` on copies `1..4`).
- In Reading A: `p_1..p_5` still mixes `(kind, Y', T3')` in `43 / 83` classes (`Y'` depends on `p_6..p_8` too).

## Slips and limits
- Initial run filtered `cls == 'matter'` (giving 0); fixed to `copy in (1, 2, 3, 4)` matching `lib_batch9.py`.
