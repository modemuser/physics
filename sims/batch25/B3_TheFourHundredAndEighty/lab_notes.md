# B3: TheFrameOfFrames

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part B searches (`run 1914`, `CRY-246`).

## Results (all exact)
- At EVERY tick `t = 0..29`, `sum_{r in rl} g(r, t)^2 = 120`, and across 4 copies `4 * 120 = 480 = 2 * 240`: an exact identity of the E8 root 2-design `sum_{r in rl} <r, u>^2 = 60 <u, u>`.
- Across the `4 x 4 x 30 = 480` ticks of a single root under `<s_1, s_2, C4>` x `W^t`, `sum g^2` varies from `144` to `312` (`14` distinct values, mean `240`), NOT `480`.

## Slips and limits
- None.
