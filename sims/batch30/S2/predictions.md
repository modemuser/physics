# Predictions for S2: Tick matrix W vs E8 Coxeter element c

Written BEFORE creating or running `sims/batch30/S2/run.py`.

## Targets (from `src/python/physics/e8.py` and `src/python/physics/tick.py`)
We compare:
- `W = tick_matrix()` from `src/python/physics/tick.py`,
- `c = s_0 s_1 ... s_7`, a standard Coxeter element built from the 8 simple reflections of `CARTAN` in `src/python/physics/e8.py`.

## Predictions
1. **Orders and characteristic polynomials:** Both `W` and `c` are in `W(E8)` (preserve `CARTAN`), have `det = +1`, exact multiplicative order `30`, `W^15 = -I`, `c^15 = -I`, and identical characteristic polynomial equal to the 30th cyclotomic polynomial `Phi_30(x) = x^8 + x^7 - x^5 - x^4 - x^3 + x + 1`.
2. **Root orbits:** Every eigenvalue of `W^k` and `c^k` for `1 <= k <= 29` differs from `1` (since the eigenvalues are the 8 primitive 30th roots of unity). Therefore both `W` and `c` act freely on the 240 roots of `E8`, giving exact partition into `8` orbits of length `30` each (`8 * 30 = 240`).
3. **Conjugacy in `W(E8)`:** Since both `W` and `c` are regular elements of order `30 = h(E8)` in `W(E8)` with characteristic polynomial `Phi_30(x)`, `W` IS conjugate in `W(E8)` to `c` (we will check explicitly whether a Weyl element `g in W(E8)` exists with `g W g^-1 = c`, and whether `W` itself factors as a product of 8 simple reflections of some simple system, i.e., whether `W` IS a Coxeter element for a Weyl-equivalent simple system).
4. **Compatibility with the 7 `(E, Q)` count classes (`src/python/physics/tick.py` `counts(r)`):**
   - Under `W`: `counts(W r) = counts(r)` for all 240 roots, because `counts(r)` is summed over the 30-step `W`-orbit of `r`; thus all `8` orbits of `W` sit purely inside single `(E, Q)` classes.
   - Under a fixed standard `c = s_0 ... s_7`: `c` will NOT preserve `counts(r)` (`counts(c r) != counts(r)` in general), because `counts` depends on fixed measurement planes while the conjugating Weyl element `g` does not fix those planes. Wait-and-see how the `8` orbits of `W` distribute across the `7` `(E, Q)` classes (some class must hold at least `2` orbits of size 30!).
