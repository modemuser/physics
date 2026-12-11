# S5: TheTickIsTheSquareTimesTheRest

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-1468`, `CRY-1470`, `CRY-981`).

## Predictions (before running)
1. In the standard order `[4,2,3,5,1,6,7,8,0]`, `W = C4 * c6` where `c6 = s_6 s_1 s_5 s_3 s_2 s_4` is a Coxeter element of `E6` (order `12`); `C4` and `c6` do not commute because `<alpha_6, alpha_7> = -1`.
2. Over all `256` acyclic orientations of affine E9, `W_ord` factors literally as `c3 * c6` (`128` orders, when `6 -> 7`) or `c6 * c3` (`128` orders, when `7 -> 6`), with each of the `4` `A3` Coxeter elements appearing `64` times (`32` left, `32` right).

## Results (all exact)
- Prediction 1 HELD: `W = C4 * c6` identically in the standard order; `c6 = s_6 s_1 s_5 s_3 s_2 s_4` has exact order `12` (`E6` exponents `1, 4, 5, 7, 8, 11`, plus two `+1` fixed directions); `C4 * c6 != c6 * C4`, while `c6 * C4` also has order `30` (conjugate to `W`).
- Prediction 2 HELD: ALL `256` acyclic orientations factor literally as `c3 * c6` (`128` orders) or `c6 * c3` (`128` orders), with `32` orders for each `(side, c3)` across the `4` `A3` Coxeter suborders `(7,8,0)`, `(0,8,7)`, `(7,0,8)`, `(8,7,0)`.
- Clock combination: `lcm(4, 12) = 12` would apply only if `C4` and `c6` commuted; the single bond `<alpha_6, alpha_7> = -1` twists the non-commuting product `C4 * c6` to Coxeter order `30` (clocks `2, 3, 5`).

## Slips and limits
- None.
