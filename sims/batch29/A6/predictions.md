# Predictions for A6: A mass from the level

Written BEFORE `run.py` or any execution.

1. **Drift difference `Δv = (f_L - f_R)/30`:**
   - Constant per channel in `TL`: `e: f_L - f_R = 3 - (-6) = 9` (`Δv = 3/10`); `d: (-1) - (-2) = 1` (`Δv = 1/30`); `u: (-1) - 4 = -5` (`Δv = -1/6`).
   - Wait: check if signs of `f` are consistent (`L` has `+3`, `e^c` `-6` -> `|Δf| = 9`; `Q` `-1`, `d^c` `-2` -> `|Δf| = 1`; `Q` `-1`, `u^c` `+4` -> `|Δf| = 5`).
2. **Time for levels to differ by 1 (linear drift):** `30 / |f_L - f_R|` = `10/3` ticks for `e`, `30` ticks for `d`, `6` ticks for `u` (completely blind to generation in `TL`!).
3. **Time to differ by `|f_h| = 3`:** `30 × 3 / |f_L - f_R|` = `10` ticks for `e`, `90` ticks for `d`, `18` ticks for `u` (also blind to generation!).
4. **Beat period & tick-by-tick crossings:** Since `level_L(t) - level_R(t) = -(Δf/30) t + (ripple_L(t) - ripple_R(t))`, the ripple part has period `30` (`lcm(2,3,5)` for `d` and `u`, `lcm(2,5) = 10` for `e`!). So the ripple-only beat period is `10` for `e` and `30` for `d, u`, blind to place! Only the *phase* of the first tick `t` where `|level_L(t) - level_R(t)|` crosses `1` or `|f_h|` can shift mod 5 across places!
5. **Comparison with guide (`sims/run1926/pdg/`):** Drift rates `|Δf| = (9, 1, 5)` for `(e, d, u)` give `1 / |Δf| = (1/9, 1, 1/5)` (`e < u < d` in `1/|Δf|`, or `d < u < e` in `|Δf|`), matching neither the 1st-gen PDG ordering `e < u < d` (wait: `1/|Δf|` gives `e (1/9) < u (1/5) < d (1)`!! Let's check that!) nor the 3rd-gen ordering `τ < b < t`, and giving no generation hierarchy at all.
