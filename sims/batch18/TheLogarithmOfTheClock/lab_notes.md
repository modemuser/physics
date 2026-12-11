# B12 `TheLogarithmOfTheClock` — Lab Notes (Pre-Run)

Date: 2026-12-04

## Searched first
- `.venv/bin/python scripts/registry.py find "logarithm" "E8 periodic"`: returned `CRY-1207` (`run 1891`: "E8 periodic, E9 additive, E10 and up multiplicative", "the logarithm whose additivity turns one into the next") and `CRY-900`.
- `.venv/bin/python scripts/seen.py "c_+" "v_+"`: returned `CRY-1206` (`run 1890`) and `sims/run1890/lab_notes.md`: for a root of `E8` the link part after `t` turns grows as `c_+ rho^t` with `c_+ = <r, v_-> / <v_+, v_->`.
- Checked `ls sims/batch18/TheLogarithmOfTheClock notes/batch18/TheLogarithmOfTheClock.md` free.

## Aim & What is tested
1. Build one exact table for `n = 8, 9, 10, 11, 12, 13` (Coxeter element `C_n` of `E_n` constructed directly in `sims/batch18/TheLogarithmOfTheClock/run.py`):
   - `det(Cartan) = 9 - n`
   - characteristic polynomial of `C_n`
   - spectral radius `rho_n` (`1` for `E8, E9`; hyperbolic `> 1` for `E10..E13`, matching `CRY-1206` / `B5`)
   - `ln(rho_n)`
   - action on root level / link coordinate: periodic (period 30 at `E8`), additive (`+ f(alpha)` per day at `E9`), multiplicative (`x rho_n` per turn at `E10..E13`).
2. Compute `c_+(alpha)` on all 240 `E8` roots for `n = 10` (and `n = 11, 12`), inspect `ln |c_+(alpha)|`, and test its correlation / functional relation with the `E9` day shift `f(alpha)` and tick shift `g(alpha)`.
3. Compare a falling walker's gap to the limit after `t` ticks (`rho(t) - M/2` or `N(t) ~ exp(-t/(4M))`) against a root's normalized distance from the Perron eigenvector `v_+` after `t` turns (`|| C_n^t r / rho_n^t - c_+ v_+ ||`).

## Pre-run predictions (written BEFORE running)
- **P1 (Table `n = 8..13`):** `det(C_n_cartan) = 9 - n` (`1, 0, -1, -2, -3, -4`). `rho_8 = rho_9 = 1`; for `E10` `rho_10 = 1.380277569097614...` (Lehmer's degree-10 Salem polynomial `x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`), `rho_11 = 1.5061356795538...`, `rho_12 = 1.58234718368...`, `rho_13 = 1.635573...`, with `ln(rho_n) = 0.3222846..., 0.409547..., 0.458909..., 0.491994...` (matching `B5`'s `kappa` check!).
- **P2 (Is `ln |c_+(alpha)|` related to `f(alpha)`?):**
  - `f(alpha) = <alpha, b_A>` vanishes on 28 roots and takes integer values `-6..+6` (`f(-alpha) = -f(alpha)`), whereas `c_+(-alpha) = -c_+(alpha)` (`|c_+(-alpha)| = |c_+(alpha)|` is **even** under `alpha -> -alpha` and NEVER zero for any root since `v_-` is irrational!).
  - Therefore `ln |c_+(alpha)|` CANNOT be linear in `f(alpha)` directly (`corr(ln|c_+|, f) = 0` by parity `alpha <-> -alpha`!).
  - It MIGHT correlate positively with `|f(alpha)|` or `f(alpha)^2` (since roots strongly aligned with the affine/extension direction tend to project slightly differently onto `v_-`), OR the two might only be weakly correlated — let's check both `corr(ln |c_+|, f)` (`~0`), `corr(ln |c_+|, |f|)`, and `corr(c_+, f)` (which CAN be non-zero because both are odd under `alpha <-> -alpha`!). Predicting `corr(ln |c_+|, f) = 0.0` exactly by symmetry, and testing `corr(c_+, f)` and `corr(ln |c_+|, |f|)` honestly!
- **P3 (Gap after `t` ticks vs distance from `v_+` after `t` turns):**
  - In smooth Schwarzschild (`N(s) = kappa s + O(s^3)`), `rho(t) - M/2 ~ exp(-t/(2M))` and `N(t) ~ exp(-t/(4M))` (`[smooth profile]`).
  - For a root iterated by `C_n`, the non-Perron eigenvalues of `C_n` lie on the unit circle (for Salem `E10..E13`: all other 8 eigenvalues have `|lambda| = 1`, plus `1/rho_n`!) — wait: let's check all eigenvalues of `C_{10}..C_{13}`! Because the bulk eigenvalues have modulus `1`, `C_n^t r / rho_n^t - c_+ v_+` decays as **`rho_n^{-t} = exp(-t * ln rho_n)`**, NOT `(lambda_2/rho_n)^t` with `|lambda_2| < 1`! Both obey an exponential decay `exp(-rate * t)` (`rho_n^{-t}` vs `exp(-kappa t)`), agreeing in functional form (`exponential`) and rate ONLY when `kappa = ln(rho_n)` is matched (`B5`'s `M_n = 1/(4 ln rho_n)`).
