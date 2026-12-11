# B1: BothSquaresCommute

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Part B searches: `CRY-1468`, `CRY-1470`, `run 1914`.

## Results (all exact)
- `s_1` and `s_2` commute with `C4` and with each other; `<s_1, s_2, C4>` has size `16` (`Z/2 x Z/2 x Z/4`).
- Its `16` fixed vectors `{g dayVec : g in <s_1, s_2, C4>}` have Gram rank `6`, spanning `span(dayVec, alpha_1, alpha_2, alpha_7, alpha_8, theta)` (`dim 6`), while missing nodes `3..6` (`alpha_5` is the unique simple root orthogonal to all 5 generators).

## Slips and limits
- None.
