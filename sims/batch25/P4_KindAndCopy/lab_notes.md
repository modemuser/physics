# P4: KindAndCopy

Machine side (E8 only; no Reading B particle names in Lean theorems).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part P searches (`CRY-1468`, `CRY-254`).

## Predictions (before running)
1. Under the joint Weyl group `W(A3)` (`24` elements, `S4` on copies), the `240` E8 roots split into `83` orbits (`40 x 1 + 32 x 4 + 10 x 6 + 1 x 12`), separated 1-to-1 by `(p_1, p_2, p_3, p_4, p_5)` with `0` collisions.
2. The `40` roots fixed by `W(A3)` (`v 5 = v 6 = v 7 = 0`) are their own four copies; the `128 = 32 x 4` roots form `32` `4`-copy kinds (`16` positive + `16` negative); the `60 = 10 x 6` roots form `10` symmetric `6`-orbits; the remaining `12 = 1 x 12` orbit is `A3` itself (`(0,0,0,0,0)`).

## Results (all exact, from `sims/batch25/P2_TheGenerationIsTheDaySum/run.py`)
- `W(A3)` orbit sizes on `rl`: `{1: 40, 4: 32, 6: 10, 12: 1}` (total `83` orbits, `240` roots).
- Distinct `(p_1..p_5)` tuples across `rl`: `83`, with `0` tuples shared by two orbits (complete 1-to-1 invariant of the label-free "kind").

## Slips and limits
- Computations shared with `P2_TheGenerationIsTheDaySum/run.py` and formalized in `Physics/Tick/KindAndCopy.lean`.
