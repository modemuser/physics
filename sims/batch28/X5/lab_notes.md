# X5 Lab Notes — The Five Construction from `Q` and `u^c` (`seed C2`)

- Script: `sims/batch28/X5/run.py`
- Output: `sims/batch28/X5/out.txt`
- Predictions file written beforehand: `sims/batch28/X5/predictions.md`

## Observed Exact Counts
Exhaustive enumeration over ALL 1-root-per-place `5`-tuples inside each ten-type multiplet:
1. **`e^c` (`5` roots, `1` tuple) & `ebar` (`5` roots, `1` tuple):**
   - Pairwise off-diagonal products: all `+1` (`10` pairs); `<sum, sum> = 30`, `<sum, b_day> = ∓30`, `8` orthogonal roots, kept and sum-fixed by `W` (`1/1`).
2. **`u^c` (`15` roots, `3` colours per place, `3^5 = 243` tuples) & `ubar` (`15` roots, `243` tuples):**
   - `5` distinct mutual-product patterns; `<sum, sum> ∈ {14, 16, 18, 22, 30}`.
   - **Exactly `3`** tuples in `u^c` (and **`3`** in `ubar`, one per colour!) have ALL `10` mutual products `+1`, giving `<sum, sum> = 30` and `8` orthogonal roots (`A_2 × A_1` orbit by `F9`), with `<sum, b_day> = ±20`.
   - `0` tuples in `u^c`/`ubar` have `W`-fixed sum or are `W`-kept (`F10`), and `0` tuples are mutually orthogonal (`all-0`).
3. **`Q` (`30` roots, `6` roots per place, `6^5 = 7776` tuples) & `Qbar` (`30` roots, `7776` tuples):**
   - `19` distinct mutual-product patterns; `<sum, sum> ∈ {2, 4, 6, 8, 10, 14, 16, 18, 22, 30}`.
   - **Exactly `6`** tuples in `Q` (and **`6`** in `Qbar`, one per `3 × 2` colour×isospin state!) have ALL `10` mutual products `+1`, giving `<sum, sum> = 30` and `8` orthogonal roots, with `<sum, b_day> = ±5`.
   - `0` tuples in `Q`/`Qbar` have `W`-fixed sum or are `W`-kept, and `0` are mutually `0`.

Every prediction held cleanly.
