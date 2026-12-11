# S7: BitsRoundTheSquare

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-1470`, `run 1914`).

## Predictions (before running)
1. For every root `v`, `bit(C4 v, t) - bit(v, t)` is a linear combination of the three `A3` simple-root bit sequences `b7`, `b8`, `b0 = bit(-theta, t)`.
2. Only the `12` roots of the joint `A3` have constant 4-sum across the `30` ticks (identically `0`).
3. On matter roots, the extra `+1` (or `-3`) day-sum step is spread across multiple ticks rather than sitting on a single tick.

## Results (all exact)
- Prediction 1 HELD: `C4 v - v = -p7 a7 - p8' a8 - p0' (-theta)` gives `bit(C4 v, t) - bit(v, t)` identically as an integer combination of `(b7, b8, b0)`. Moreover, `b8` is a 1-tick cyclic shift of `b7`, and `b0` is a 1-tick cyclic shift of `b8` (`sum = -1` each).
- Prediction 2 HELD: exactly `12` roots have constant 4-sum across `t = 1..30`—the `12` `A3` carrier roots, all with constant sum `0` at every tick (because `sum_{k=0}^3 C4^k = 0` on `span(A3)`).
- Prediction 3 HELD: for all `16` matter roots in each copy, `bit(C4 r, t) - bit(r, t)` depends ONLY on the copy (not on kind, colour, or isospin):
  - Copy 2 (`-> 1`): `-b7` (`16` nonzero ticks, sum `+1`);
  - Copy 3 (`-> 2`): `-b8` (`16` nonzero ticks, sum `+1`, 1-tick shift of copy 2);
  - Copy 4 (`-> 3`): `-b0` (`16` nonzero ticks, sum `+1`, 1-tick shift of copy 3);
  - Copy 1 (`-> 4`): `b7 + b8 + b0` (`15` nonzero ticks, sum `-3`).
- `0` roots have all 4 renderings cyclically shifted in sequence; `6` non-fixed roots have `bitseq(C4 r)` a cyclic shift of `bitseq(r)`.

## Slips and limits
- Standard order `W` used for tick indexing `t = 1..30`.
