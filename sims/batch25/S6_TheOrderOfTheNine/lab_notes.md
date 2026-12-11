# S6: TheOrderOfTheNine

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- Reuses Part S searches (`CRY-1466`, `CRY-1468`, `CRY-1470`).

## Predictions (before running)
1. Changing the order of the 9 reflections changes `b_ord`'s `A3` projection `(<b_ord, a7>, <b_ord, a8>, <b_ord, -theta>)` through distinct values, each mapped to `(-1,-1,-1)` by a unique `w in W(A3)`.
2. Therefore the Gram of `(C4, b_ord)` equals the Gram of `(w C4 w^-1, b_std)`, explaining why the exact same 3 Grams `(128, 64, 64)` appear across the 256 orders as across the 6 order-4 turns of `W(A3)`.
3. Pairing each order with its own induced `c3` factor from S5 tests whether the linear/bipartite distinction tracks `(30,24,22,24)` vs `(30,25,20,25)`.

## Results (all exact)
- Prediction 1 HELD (sharpened from 8 to **4** distinct `A3` projections, `64` orders each!): `(-1,-1,-1)`, `(3,-1,-1)`, `(-3,2,-1)`, and `(1,2,-1)` (note `<-theta, b_ord> = -1` in ALL `256` orders!). Each is mapped to `(-1,-1,-1)` by a unique `w in W(A3)`.
- Prediction 2 HELD: changing the order of the `9` reflections is equivalent on the Gram to conjugating `C4` in `W(A3)`:
  - `(-1,-1,-1)` (64) and `(3,-1,-1)` (64) conjugate `C4` to `C4` -> Gram `(30, 24, 22, 24)` (`128` orders, rank `4`);
  - `(-3,2,-1)` (64) conjugates `C4` to a non-Coxeter 4-cycle -> Gram `(30, 21, 28, 21)` (`64` orders, rank `4`);
  - `(1,2,-1)` (64) conjugates `C4` to a bipartite Coxeter turn -> Gram `(30, 25, 20, 25)` (`64` orders, rank `3`).
- Prediction 3 HELD WITH STRONGER RESULT: when each of the `256` orders is paired with **its own** `c3` factor from `W_ord = c3 * c6` or `c6 * c3` (S5), **ALL `256 / 256` pairs produce the exact same circulant rank-4 Gram matrix `(30, 24, 22, 24)`**! Rank 3 in `64` orders was strictly an artifact of mixing a linear `C4` with a bipartite `W_ord`.

## Slips and limits
- Predicted 8 `A3` projections (`±` on each node) before checking; actually only `4` occur because `<b_ord, -theta> = -1` is fixed across all `256` orders.
