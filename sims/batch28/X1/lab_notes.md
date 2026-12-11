# X1 Lab Notes — A Bit Tick-by-Tick vs Meeting with the Five (`B 70`)

- Script: `sims/batch28/X1/run.py`
- Output: `sims/batch28/X1/out.txt`
- Predictions file written beforehand: `sims/batch28/X1/predictions.md`

## Observed Exact Results

1. **Failed/corrected prediction details:**
   - Prediction 1 assumed `<theta, chi_k> = (0, 0, 0, -1, 0)` (with `-1` at `k_0 = 3` using negative `b` convention). On the positive `b_day = ∑ χ_k` convention of `src/python/physics/`, `theta = (2,3,4,6,5,4,3,2)` (`Qbar`, counts `(14, 16)`) satisfies **`<theta, chi_k> = [0, 1, 0, 0, 0]`** (`+1` at `k_0 = 1`, zero elsewhere)!
   - Prediction 2 missed the sharpest sector in Section 3: for the **`20` movers (`nu^c/singlet`, `f = 0`, colourless, W-singlet)**, **`g_t(α) = <α, χ_{(1 - t) mod 5}>` holds IDENTICALLY at ALL 30 ticks** (`0` mismatches out of `30`!)! Wait — why? Because `f(m) = 0` kills `-(1/6) b_day` AND `m ⊥ (A_2 × A_1)` kills `perp_t`!
2. **Exact decomposition on all `240` roots (`t = 0..29`):**
   - `W^{-t} θ = pi_5(W^{-t} θ) + (W^{-t} θ)^⊥`, where:
     - `pi_5(W^{-t} θ) = χ_{(1 - t) mod 5} - (1/6) b_day`, norm² `5/6` (`period 5`);
     - `perp_t = (W^{-t} θ)^⊥` lies in `span(6 gluons, 2 W)` (`A_2 × A_1`), norm² `7/6`, **exact period `6`**, summing identically to **`0` over 6 ticks**!
3. **Exact multi-tick identities across ALL `240` roots:**
   - **Six-step average over step `5`:** `∑_{b=0}^5 g_{(t + 5b) mod 30}(α) = ∑_{k=0}^4 <α, χ_{(1 - t) mod 5} - χ_k> = 6 <α, χ_{(1 - t) mod 5}> - f(α)` — purely a sum of **four movers** (colour+weak piece cancels over 6 steps)!
   - **Five-step sum over step `6`:** `∑_{a=0}^4 g_{(t + 6a) mod 30}(α) = (1/6) f(α) + 5 <α, perp_t>` (kills the cycling 5, isolates `A_2 × A_1`).
   - Across `240` roots tick-by-tick: `0` mismatches with `<α, χ_{(1-t) mod 5}>` on all `20` movers (`nu^c/singlet`), `0` mismatches with `π_5` on `e^c, ē^c` (`5 + 5`), and nonzero `(A_2 × A_1)` contribution `perp_t` on `Q, Qbar, d^c, d̄, u^c, ū, L, L̄, X, gluon, W` (`210` roots).
