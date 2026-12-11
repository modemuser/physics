# S8: TheFrameIsALoop

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-246`, `CRY-1470`, `run 1914`).

## Predictions (before running)
1. `(C4 W^30)^4 = 1`.
2. Over a 120-tick loop (`W^t (C4^k alpha)`), distinct roots visited vary up to `80`, and `sum g^2` varies by root rather than equalling `120`.
3. Sum of `g^2` over all `240` roots at a tick is `120` (giving `480` over 4 copies), which is the E8 2-design identity `sum_{r in rl} <r, v>^2 = 60 <v, v> = 120`.

## Results (all exact)
- Prediction 1 HELD: `(C4 W^30)^4 = 1`.
- Prediction 2 HELD: distinct visited roots take `17` values in `[5, 80]` (`5:6, ..., 60:36, 70:40, 78:16, 80:16`; for the `64` matter roots: `{36, 46, 60, 70, 78, 80}`); `sum g^2` over 120 ticks takes `11` values in `[24, 88]` (`{48, 56, 60, 64, 72}` for matter roots), NEVER `120` for a single root.
- Prediction 3 HELD: `sum_{r in rl} g(r, t)^2 = 120` at every tick `t = 1..30`, hence `4 * 120 = 480` across the 4 renderings of `C4` (an identity of E8's 2-design for any isometry, not specific to `C4`).

## Slips and limits
- None.
