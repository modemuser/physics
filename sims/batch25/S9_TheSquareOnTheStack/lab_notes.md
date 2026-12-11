# S9: TheSquareOnTheStack

Machine side (E8 and E9 stack, `FourSeats`).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-254` / `FourSeats.lean`).

## Predictions (before running)
1. Lifting `C4 = s_0 s_8 s_7` to E9 via `FourSeats` (`s_0`: `(h, n) -> (mir theta h, n + <h, theta>)`) has finite order `4` (zero translation part!) because `FourSeats.level_kept` fixes `4n + <h, w6>`.
2. Single-turn level shifts `Delta n(h) = <s_8 s_7 h, theta>` take values in `{-2, -1, 0, 1, 2}` over the 240 roots, and on matter copies `1..4` equal `+1` (`3 -> 4`) and `-1` (`4 -> 3`) and `0` (`1 -> 4`? Wait: let's check exact copy steps!).
3. The latch flips `s_1, s_2` lifted to E9 keep `n` unchanged (`Delta n = 0`) at every flip.

## Results (all exact)
- Prediction 1 HELD: `(C4_E9)^4 = id` on all `240` roots (zero translation part), keeping `4n + <h, w6>` invariant at every step.
- Prediction 2 HELD: over the `240` roots, `(dn_1, dn_2, dn_3, dn_4)` takes `27` patterns (`40` fixed roots have `(0,0,0,0)`); for the `64` matter roots, the level-step tuple is identically:
  - copy 1: `(1, -1, 0, 0)` (visits levels `n, n+1, n, n`? Wait: `n -> n+1` at copy 4 -> `n` at copy 3 -> `n` at copy 2 -> `n` at copy 1!Wait: copy 1 -> copy 4 is `C4`, so `n` at copy 1 goes to `n+1` at copy 4 (`dn_1 = +1`), then `n` at copy 3 (`dn_2 = -1`), `n` at copy 2 (`dn_3 = 0`), `n` at copy 1 (`dn_4 = 0`)!);
  - copy 2: `(0, 1, -1, 0)`;
  - copy 3: `(0, 0, 1, -1)`;
  - copy 4: `(-1, 0, 0, 1)`.
  So copy 4 sits at level `n + 1` while copies 1, 2, 3 sit at level `n`, matching `FourSeats.seat = (0, 0, 0, 1)`!
- Prediction 3 HELD: `s_1, s_2` lifted to E9 preserve `n` identically (`Delta n = 0`).

## Slips and limits
- None.
