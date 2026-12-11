# T5: FourSubframesAtNine (`Three and a fourth`)

Machine side (E8 and E9).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part T searches (`CRY-254`, `CRY-809`, `SPINE-INDEX.md` 'Three and a fourth').

## Predictions (before running)
1. Without E9's closing node 0, the arm's end `{s_7, s_8}` has Coxeter turn `P = s_7 s_8` of order `3` fixing copy 4; adding node 0 (`-theta`) enlarges `A2` (order 6) to `A3` (order 24) and turn `P` (order 3) to `C4` (order 4).

## Results (all exact)
- `<s_7, s_8> = W(A2)` (`size 6`); `P = s_7 s_8` has order `3`, splitting `rl` into `72` fixed + `56` orbits of `3`, and on the 64 RB matter roots cycles copies `1 -> 2 -> 3 -> 1` while fixing all `16` copy-4 roots pointwise.
- Lifting to E9 without closing node 0 fixes `frameOf` (`Delta n = 0`) everywhere; closing node 0 adjoins `-theta` to make `Cartan(a_7, a_8, -theta) = A3`, producing `C4_E9` of order `4` with `seat = (0,0,0,1)`.

## Slips and limits
- Fixed `cls == 'matter'` filter bug to `copy in (1, 2, 3, 4)` matching `T4`.
