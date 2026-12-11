# M5 Predictions (`TheNeutralTable`, `CRY-1731`)

Written before running `sims/batch30/M5/run.py`.

1. **The `40` neutral colourless roots in `rl`:** Under `tick_frame_label`, the neutral (`charge = 0`), colour-singlet (`colour = '1'`) non-gauge roots consist of:
   - `10` roots of kind `'L'` (`L_0`, one per pair `{p, q}` of the five places `{1, 2, 3, 4, X}`),
   - `10` conjugate roots of kind `'Lbar'` (`-L_0`),
   - `20` roots of kind `'nu^c/singlet'` (`10` mover pairs).
2. **Exact E8 Lie-bracket Yukawa matrix (`40 × 40`):** For any choice of amplitudes `(c_0, ..., c_9)` on the `10` neutral Higgs doublet roots (`Lbar_0` or `L_0` pairs), the bracket matrix `F_{i,j}` on the `40` neutral states `(0..9: L_0, 10..19: Lbar_0, 20..39: movers)` uses only `eps(a, b) * sgm(-(a+b))` (`M1b`).
3. **Agreement with `Batch29.TheNeutralTable`:** Ordering `{0..9}` matching `Batch29` (`{12, 13, 14, 1X, 23, 24, 2X, 34, 3X, 4X}`) and choosing the single `{4, X}` Higgs root with an appropriate `20`-mover ordering, the `40 × 40` bracket matrix matches `Batch29.TheNeutralTable.neutralMat` (`24` nonzero entries `±1`, `12` disjoint `2 × 2` blocks, rank `24`).
4. **Rank sequence of `CRY-1731` / `BLANKS.md` B 72:** Turning on `1, 3, 4, 2, 10` amounts in the five configurations of `B 72` gives exact rational matrix ranks:
   - `1` amount (e.g. `{4, X}`): **`24`**
   - A triangle of `3` amounts (e.g. `{1,4}, {1,X}, {4,X}` or `{1,2}, {1,3}, {2,3}`): **`26`**
   - Triangle + disjoint pair (`4` amounts, e.g. `{1,4}, {1,X}, {4,X}, {2,3}`): **`34`**
   - Two disjoint pairs (`2` amounts, e.g. `{1,2}, {3,4}` or `{1,4}, {2,X}`): **`32`**
   - Generic all `10` amounts (e.g. distinct primes or `[1]*10` — I predict distinct small weights `[1,2,3,5,7,11,13,17,19,23]` gives rank `36`, and will check `[1]*10` as well): **`36`**, leaving `4` nullspace vectors of which **`2`** lie strictly on the `10` neutral doublets `L_0` (`indices 0..9`).
5. **What I do not know before running:** Which direction (`L_0` vs `Lbar_0` vs `Higgs` signs) is the bracket Higgs root, whether `[1]*10` gives rank `36` or lower rank (`< 36`) due to symmetry, and how small the denominators/entries of the `U, V, L, R` rank certificates will be.
