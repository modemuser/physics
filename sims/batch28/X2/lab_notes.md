# X2 Lab Notes — Photon as a Counted Thing in `E_{12} = E_8 ⊕ M`

- Script: `sims/batch28/X2/run.py`
- Output: `sims/batch28/X2/out.txt`
- Predictions file written beforehand: `sims/batch28/X2/predictions.md`

## Observed Counts & Exact Checks

1. **`E_{12} = E_8 ⊕ M` decomposition:**
   - `det(E_8) = 1`, `det(E_{12}) = -3`, `det(I_4 - J_4) = -3`, confirming `E_{12} = E_8 ⊕ M` with `M = span(n_0..n_3)` of Gram matrix `I_4 - J_4`.
2. **Single roots (`m = 1`):**
   - `46` roots have `Q_tick = 0`, `46` have `Q_old = 0`, only **`6`** agree (`Q_tick = Q_old = 0`: `2 L, 2 Lbar, 2 nu^c/singlet`), **`0`** have `T3 = Y = 0` in both labellings.
   - `(r, ±n_i)` has `<c, c>_link = 0` (null on links), **total `E_{12}` norm² `= 2 + 0 = 2`** (a root of `E_{12}`, NOT null in `12D`).
3. **Link-vector norms for `m = 1..4` unit steps `∑ ±n_{i_a}`:**
   - `m = 1`: `<c,c>_link = 0` (8 vectors).
   - `m = 2`: `{-2: 24, 0: 16, 2: 24}` -> nonzero link-null ONLY at `±2 n_i` (same link, same sign, 8 vectors); `c = 0` on same link opp sign (8); **zero** cases on different links (`±n_i ± n_j` gives `∓2`).
   - `m = 3`: `{-6: 48, -4: 72, 0: 176, 2: 144, 4: 72}` -> nonzero link-null only at `±n_i, ±3n_i` (`16` vectors); on 3 distinct links only `±2` or `∓6`.
   - `m = 4`: `24` nonzero link-null vectors, including the `8` vectors `(±1, ±1, ±1, ∓1)` on all 4 distinct links (`∑ c_i^2 = 4 = (∑ c_i)^2`).
4. **Sums of 2 roots (`m = 2`) with `Q = 0`:**
   - Opposite roots `r + (-r) = 0`: `120` unordered pairs (`Q_tick = Q_old = T3 = Y = 0` unconditionally). With same-link `(n_i, n_i)` -> `c = 2 n_i`, `<c,c>_link = 0`, `<v,v>_{E12} = 0` (full 12D null and link-null). With different links `n_i ± n_j` -> `<v,v>_{E12} = ∓2` (neither link-null nor 12D-null).
   - Root sums `r_1 + r_2 = r_3 ∈ R(E_8)` (`<r_1, r_2> = -1`): `168` unordered pairs have BOTH `Q_tick = Q_old = 0` (sum in the `6` shared neutral roots `L/L̄/nu^c/singlet`), plus `1120` tick-only and `1120` old-only. Pairing `(r_1, n_i) + (r_2, n_j)` (`i ≠ j`, same link sign) gives `<E_8> = 2, <c,c>_link = -2`, total `E_{12}` norm² `= 0` (12D null, NOT link-null).
5. **Owner candidate pairs tested:**
   - **`(chi_k, -chi_k)` (5 pairs):** total `E_8 = 0`, both labellings agree `Q = T3 = Y = 0`. Different links `±n_i ± n_j` give `<c,c>_link = ∓2` and `<v,v>_{E12} = ∓2` (FAILS both null conditions; prediction 3 confirmed). Only same-link `c = ±2 n_i` or `c = 0` is null.
   - **`(chi_k, mover)` (100 pairs):** `0/100` have `Q_tick = 0` (`chi_k` has `Q_tick = +1`, movers have `Q_tick = 0`, sum has `Q_tick = +1`!). `12/100` accidentally have `Q_old = 0`, `0/100` agree. (Prediction 3 confirmed.)
   - **Two of the five `(chi_j, +chi_k)` (25 pairs):** `0/25` neutral (`Q_tick = +2`). (Prediction 3 confirmed.)
   - **Difference `(chi_j, -chi_k)` (`j ≠ k`, 20 pairs = the 20 movers):** ALL 20 have `Q_tick = T3_tick = Y_tick = 0` and `<E_8> = 2` (movers!). **Failed prediction / exact finding on `old_label`:** Prediction 3 hadn't checked `old_label` of `chi_j - chi_k` — ONLY **`2/20`** (`nu`, `-nu`) have `Q_old = 0` and **`0/20`** have `T3_old = Y_old = 0`! Adding different links `(chi_j, n_a) + (-chi_k, n_b)` (`a ≠ b`) makes total `E_{12}` norm² `= 2 - 2 = 0` (12D null!), though `<n_a + n_b, n_a + n_b> = -2` (not link-null).
   - **Sums of 4 `±χ` roots summing to `0` (`m = 4`, link `(1, 1, 1, -1)`):** ALL `15` zero-sum 4-tuples of `±χ` are trivial pairs `(χ_a, -χ_a, χ_b, -χ_b)` (`0` non-trivial).
   - **Triangles `r_1 + r_2 + r_3 = 0` (`m = 3`):** `6720` triangles in `E_8` (`0` in `±χ` alone), and 3 distinct unit links give `<c,c>_link ∈ {-6, +2}` (never link-null).

## Outcome vs Predictions
- Confirmed: charge direction `q` has norm² `4/3` (not a root, `CRY-1631`), `(chi_k, -chi_k)` fails link-null on distinct links (`±2`), `(chi_k, mover)` and `(chi_j, +chi_k)` fail neutrality, `(1, 1, 1, -1)` gives the unique nonzero link-null 4-link combination (`8` sign choices), and all `15` zero-sum `±χ` 4-tuples are pairs `(a, -a, b, -b)`.
- Refined / surprising detail: **2/20** of the movers `χ_j - χ_k` are accidentally `Q_old = 0` (`nu, -nu`), while **0/20** have `T3_old = Y_old = 0`; and **`168`** pairs of `E_8` roots with `<r_1, r_2> = -1` are `Q_tick = Q_old = 0` simultaneously and become **total-`E_{12}`-null** (`2 - 2 = 0`) on `n_i + n_j` (`i ≠ j`).
