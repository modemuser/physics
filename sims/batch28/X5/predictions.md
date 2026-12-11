# X5 Predictions (written before running `sims/batch28/X5/run.py`)

Question (`QUEUE.md` `X5`, `seed C2`): *"The same construction from another ten-type kind (`Q`, `u^c`): five roots at the five places: their mutual products and sums."*

Predictions before running:
1. By `F9` (`EachChiTakesAStorey.orbit_classification`), ALL `k = 5` mutually-`+1` root sets in `rl` form **ONE single `W(E_8)` orbit**, so any mutually-`+1` `5`-tuple in `E_8` necessarily has sum norm² `= 30` and `8` orthogonal roots forming `A_2 × A_1`.
2. By `F10` (`OnlyFiveIsKept.only_five_is_kept`), the tick `W` keeps ONLY `{χ_0..χ_4}` and `{-χ_0..-χ_4}` among all mutually-`+1` root sets, so NO `5`-tuple chosen from `Q` or `u^c` can be kept by `W` or have sum `±b_day`.
3. Inside `u^c` (`15` roots = `5` places × `3` colours, `<r, b_day> = +4`) and `Q` (`30` roots = `5` places × `3` colours × `2` isospins, `<r, b_day> = +1`):
   - Check ALL pairs `<r_1, r_2>` across distinct places in `u^c` and `Q`:
   - In `u^c` (`5` places, `3` colours): can you pick one `u^c` at each of the `5` places with ALL mutual products `+1`? Let's test BOTH fixed-colour AND varying-colour 5-tuples! Note: two roots at the SAME colour in `u^c` differ on 2 places (`t_i + t_j`, same `10` gauge/colour sector?) — wait: remember `u^c` is antisymmetric `SU(5)` `10`: in `SU(5)`, two weights `(e_a + e_b)` share `0` or `1` index, NEVER `+1` unless inner product is `+1`! Specifically, if `u^c` roots are `r_i = χ_i + g`? No, check the exact Gram matrix `<u^c_a, u^c_b>`! In `E_8`, roots have `<α, β> ∈ {-2, -1, 0, 1, 2}`: if `5` roots exist with mutual `+1`, their sum has `<s, s> = 30`, and since `<u^c, b_day> = 4` (or `-4`), `<s, b_day> = 20 ≠ 30`; for `Q` (`<Q, b_day> = 1`), `<s, b_day> = 5 ≠ 30`!
   - Thus we predict: EVEN IF mutually-`+1` `5`-tuples (or other constant-product `5`-tuples across the `5` places, e.g. mutual product `0` or mixed `0/+1`) exist in `Q` or `u^c`, NONE have `W`-fixed sum `±b_day`! Let's search exhaustively over ALL `5`-tuples (one root per place) in `u^c` (`3^5 = 243` tuples) and `Q` (`6^5 = 7776` tuples) and report all mutual-product patterns, sum norms, `W`-orbit sizes, and `W`-fixed checks!
