# B4: TheOtherFourNodes

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part B searches (`CRY-1465`, `E8Storeys.lean`).

## Results (all exact)
- Smallest storey whose Weyl group moves simple root `alpha_k` (`k in {3, 4, 5, 6}`):
  - `node 3`: moved at `E1` (`<a_1, a_3> = -1`, `s_1` order `2`), enters own storey `E3` (`h(E3) = lcm(3,2) = 6`, triangle `A2` turn order `3`);
  - `node 4` (hub): moved at `E2` (`<a_2, a_4> = -1`, `s_2` order `2`), enters own storey `E4 = A4` (`{1,2,3,4}`, Coxeter order `5`!);
  - `node 5`: moved only at `E4` (`<a_4, a_5> = -1`, `W(E4)` Coxeter order `5`), enters own storey `E5 = D5` (`h = 8`);
  - `node 6`: moved only at `E5` (`<a_5, a_6> = -1`, `W(E5)` Coxeter order `8`), enters own storey `E6` (`h = 12`).

## Slips and limits
- Note Bourbaki `{1, 2, 3, 4}` has edges `(1,3)-(3,4)-(4,2)` = `A4` (Coxeter order `5`), whereas `{2, 3, 4, 5}` is `D4` (order `6`).
