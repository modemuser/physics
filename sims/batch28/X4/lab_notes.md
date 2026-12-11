# X4 Lab Notes — Coupling Weight `(number of five met)/6` vs `CRY-1575`

- Script: `sims/batch28/X4/run.py`
- Output: `sims/batch28/X4/out.txt`
- Predictions file written beforehand: `sims/batch28/X4/predictions.md`

## Observed Counts & Comparison
1. **Exact weights `w = (# met)/6` vs `|f|/6`:**
   - `W`, `gluon`: `0/6 = 0` (`|f|/6 = 0`)
   - `Q`, `Qbar`: `1/6` (`|f|/6 = 1/6`)
   - `d^c`, `dbar`: `2/6 = 1/3` (`|f|/6 = 1/3`)
   - `nu^c/singlet` (20 movers): `2/6 = 1/3` (`|f|/6 = 0`)
   - `L`, `Lbar`: `3/6 = 1/2` (`|f|/6 = 1/2`)
   - `u^c`, `ubar`: `4/6 = 2/3` (`|f|/6 = 2/3`)
   - `X`: `5/6` (`|f|/6 = 5/6`)
   - `e^c`, `ebar`: `5/6` (all 5 pairings nonzero: one `2` and four `1`s, so `5/6`; whereas `|f|/6 = 6/6 = 1`!).
2. **Comparison against measured ordering (`PDG guide`, no fit):**
   - Product `w_L * w_R` gives `d (1/18 = 0.0556) < u (1/9 = 0.1111) < nu (1/6 = 0.1667) < e (5/12 = 0.4167)`.
   - Signed `|f|/6` product gives `nu (0) < d (1/18) < u (1/9) < e (1/2)` (same ordering as `CRY-1575`'s `|f f'|/30`, differing by `5/6` vs `6/5` on `e`).
   - **Result:** All predictions held (`e` stays above `d` and `u`, contradicting `m_e < m_u, m_d` in Gen 1 and `m_tau < m_b < m_t` in Gen 3; left and right partners carry different weights; and all 3 generations collapse to one number). No fit.
