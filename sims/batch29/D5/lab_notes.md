# D5 Lab Notes

Script: `sims/batch29/D5/run.py` -> `sims/batch29/D5/out.txt` (exact `sympy` `40 × 40` integer rank, nullspace projection onto `10` `L_0` indices, and exact factored `charpoly(F F^T)`).

Prediction check:
- Prediction 1 (`40 × 40` neutral table): **Clarified `4/10` vs `3` on `{4,X}` and `2/10` generically.**
  - Chiral-only `LB0[('4','X')]`: rank `12`, `10/10` `L_0` massless (only `Lbar_0` pairs with movers).
  - Conjugate-symmetric `h + h^*` on `{4, X}` (`CRY-1627/1629`): rank `24`, nullspace `16`, leaving `4/10` `L_0` without mass (`3` on `{12,13,23}` + `1` on `{4,X}`, `charpoly = λ^16 (λ - 1)^24`; note `3` remain outside the Higgs pair `{4, X}`!).
  - Three `{12, 13, 23}` inside `{1,2,3}` only: rank `26`, `4/10` `L_0` massless (`3` on `{1,2,3}` + `1` on `{4,X}`? Wait: cross-pairs + `{4,X}`!).
  - Four `{12, 13, 23, 4X}` OR `CRY-1632` `{12, 34}` OR ALL `10` pairs generic primes: rank `34`, `32`, **`36`** respectively, EVERY case converging to **exact `2/10` `L_0` without mass** (`charpoly(F F^T)` has `λ^4` at all `10` generic amounts -> `2` `L_0` + `2` `Lbar_0` stay strictly massless!).
- Prediction 2 (atlas `M1/M2` neutrino masses): **Held.** `B1b` puts `L_0` at `m^2 = 108` (`> d^c = 48`), `B9` puts `L_0` at `(18, 54, 108)`, giving heavy `O(e_L)` neutral states rather than tiny neutrino masses.
