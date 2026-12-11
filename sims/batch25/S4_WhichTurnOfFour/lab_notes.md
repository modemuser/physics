# S4: WhichTurnOfFour (selection inside A3 and exhaustive search of C_{W(E8)}(<s_1, s_2>))

Machine side (E8 only; reading B labels used only to check label preservation).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-1468`, `CRY-1470`, `CRY-254`, `CRY-809`).

## Predictions (before running)
1. Inside `W(A3) ≅ S4`, the 6 products of `(s_0, s_8, s_7)` yield 4 distinct Coxeter elements (`s_0` and `s_7` commute); the remaining 2 order-4 elements of `S4` are non-Coxeter 4-cycles.
2. Over the 256 orientations of affine E9, `(7, 8, 0)` appears in 4 topological relative orders, 64 times each.
3. The centralizer `C_{W(E8)}(<s_1, s_2>)` equals `<s_1, s_2> x W(D6)` of order `4 * 23,040 = 92,160`; an element `(h, g)` has order 4 iff `g in W(D6)` has order 4.
4. Among all order-4 elements in `C_{W(E8)}(<s_1, s_2>)`, `C4`'s class is the unique rank-4 class keeping all reading B gauge labels and giving a step-1 ladder on all 128 matter roots.

## Results (all exact)
- Prediction 1 HELD: the 6 products of `{s_0, s_8, s_7}` give `4` distinct Coxeter elements:
  - linear arm `(7,8,0)` -> `s_0 s_8 s_7` (`C4`, copy map `1->4->3->2->1`, Gram `(30,24,22,24)`, rank `4`, `40` fixed);
  - inverse linear arm `(0,8,7)` -> `s_7 s_8 s_0` (`C4^-1`, copy map `1->2->3->4->1`, Gram `(30,24,22,24)`, rank `4`, `40` fixed);
  - bipartite `(0,7,8)/(7,0,8)` -> `s_8 s_0 s_7` (copy map `(3,1,4,2)`, Gram `(30,25,20,25)`, rank `3`, `40` fixed);
  - inverse bipartite `(8,0,7)/(8,7,0)` -> `s_8 s_7 s_0`? (wait: right-to-left `(8,0,7)` = `s_7 s_0 s_8`, copy map `(2,4,1,3)`, Gram `(30,25,20,25)`, rank `3`, `40` fixed).
  - The 2 non-Coxeter order-4 elements `(4,3,1,2)` and `(3,4,2,1)` (words `s_8 s_0 s_7 s_8 s_7` and `s_7 s_8 s_0 s_8 s_7`) have Gram `(30,21,28,21)`, rank `4`, `40` fixed.
- Prediction 2 HELD: over all 256 orientations, `(0,8,7)`, `(7,0,8)`, `(8,7,0)`, `(7,8,0)` each appear `64` times; in each orientation, matter-to-matter `W` steps follow one of 8 transition profiles (32 orders each).
- Prediction 3 HELD: verified all `23,040 = 2^5 * 6!` matrices of `W(D6)` act as exact integer E8 isometries fixing `alpha_1, alpha_2`; `|C_{W(E8)}(<s_1, s_2>)| = 92,160`, containing `18,240 = 4 * 4,560` elements of order `4` across `36` `(h, D6_signed_cycle_type)` classes.
- Prediction 4 PARTIALLY SHARPENED (exact count): over all `18,240` order-4 elements in the centralizer, **exactly `6`** keep all reading B old labels `(col, T3, Y, Q, base_kind)` AND **exactly `6`** give a step-1 ladder on all 128 matter roots—the exact same `6` elements of `W(A3)`. Requiring rank `4` leaves `4` (`C4, C4^-1` and the two non-Coxeter 4-cycles); additionally requiring a Coxeter element of the diagram nodes `{7, 8, 0}` singles out `{C4, C4^-1}` uniquely up to direction (`2` of `18,240`, an element and its inverse).

## Slips and limits
- Note: in `W(A3)`, the two non-Coxeter 4-cycles also lie in the same `W(D6)` conjugacy class `((1,1),(1,1),(4,1))` as `C4`, so `W(D6)` conjugacy alone does not separate `(30,24,22,24)` from `(30,21,28,21)` or `(30,25,20,25)`—the diagram's Coxeter product plus rank `4` (or linear arm order `7,8,0`) does.
