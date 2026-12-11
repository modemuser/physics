# B10 `ExponentsForTheGenerations` — Lab Notes (`guide only` / `after the fact`)

> **Classification:** **`guide only` / `after the fact`** — testing whether charged-lepton mass ratios follow a power law `m_k prop rho_n^(e_k)` across `n = 10, 11, 12, 13` and `n -> infinity` (`rho_inf = plastic = 1.324717957...`), with an explicit `10,000`-trial null test and blind cross-predictions onto up-type and down-type quarks.

## Setup & Questions
- Spine section: `The charged-lepton masses` (`CRY-1170`, `run 1877`).
- Searched first:
  - `.venv/bin/python scripts/registry.py find "exponent" "lepton" "Koide"` -> `59` hits (`CRY-360`, `CRY-403` static crystal Koide ceiling `[1/3, 0.391]`, no `rho_n` generation formula derived).
  - `.venv/bin/python scripts/seen.py "exponents" "rho_12" "generations"` -> `5` hits (`CRY-1170`, `run 1877` plastic number limit & PART 5a/5b `14382` look-elsewhere).
  - PDG inputs read strictly from cached files `sims/run1884/pdg/{S003M,S004M,S035M,Q001M..Q005M,Q007TP}.json`:
    - `e`: `0.51099895069` MeV (`±1.6e-10`)
    - `mu`: `105.6583755` MeV (`±2.3e-6`)
    - `tau`: `1776.93246513409` MeV (`+0.0849/-0.0876`)
    - `d`: `4.70 ± 0.07` MeV, `s`: `92.9 ± 0.7` MeV, `b`: `4186 ± 6` MeV
    - `u`: `2.16 ± 0.07` MeV, `c`: `1272.9 ± 4.5` MeV, `t`: `172603.56 ± 273` MeV
- Compute `rho_n` (exact Perron root of `C_n` at `n = 10, 11, 12, 13` and `n -> infinity` plastic number `x^3 - x - 1 = 0`).
- Solve implied exponents `(e_2 - e_1) = ln(m_mu/m_e) / ln(rho_n)` and `(e_3 - e_2) = ln(m_tau/m_mu) / ln(rho_n)` (and total `(e_3 - e_1)`), checking proximity to candidate `E_8` integers (`f`, `V_k`, `E_8` Coxeter exponents `[1,7,11,13,17,19,23,29]`, `[1,3,5]`, `[10,9,8]`, simple integer differences, small fractions `p/q` up to `q<=6`).
- Run a `10,000`-trial Monte Carlo null test generating random growth bases `rho_rand` and random integer differences `(d_1, d_2)` in `[1..45]` to count how often two log-mass ratios match integers within tolerance `<= 0.02`, `<= 0.05`, `<= 0.10`.
- Generate cross-predictions for `(u, c, t)` and `(d, s, b)` and compare against `run 1877`.

## Predictions (written BEFORE running `run.py`)
1. **No exact `E_8` integer exponent match on `m_k prop rho_n^(e_k)` (especially not simultaneous on both lepton ratios):**
   - Look at `ln(m_mu/m_e) = 5.331599` and `ln(m_tau/m_mu) = 2.822433` (`run 1877`). Their ratio is `2.822433 / 5.331599 = 0.529378` (not a tiny small-denominator rational like `1/2`, wait `16/30 = 0.5333` or `9/17 = 0.52941`!). Because `rho_12 = 1.261231` gives `ln rho_12 = 0.232088`, `5.3316 / 0.23209 = 22.972` (~`23`!) and `2.8224 / 0.23209 = 12.161` (not integer `12` — `1.261231^12.161 = 16.82` vs `1261..`!), while `rho_inf = 1.324718` (`ln rho_inf = 0.28120`) gives `5.3316 / 0.28120 = 18.960` (~`19`!) and `2.8224 / 0.28120 = 10.037` (~`10`! Wait: `rho_inf^19` and `rho_inf^10`?! Check exact error: `1.324718^10 = 16.65`, observed `m_tau/m_mu = 16.8178` -> `1.0%` error, and `1.324718^19 = 209.1` vs `206.768` -> `1.1%` error!).
   - We predict that checking `10,000` random `(rho_rand, d1, d2)` nulls will show `1%`-level double-integer coincidences occur frequently (look-elsewhere penalty `p > 0.05`), so `(19, 10)` at `rho_inf` or `(23, 12)` at `rho_12` cannot survive a pre-registered significance test as anything more than **`guide only` / `after the fact`**!
2. **Cross-predictions to quarks FAIL plainly:** Applying `(d_1, d_2)` (`e.g., (19, 10)` or `(23, 12)`) or testing integer exponents of `rho_n` against `(u, c, t)` (`ln(m_c/m_u) = 6.379`, `ln(m_t/m_c) = 4.910`, ratio `0.770`) and `(d, s, b)` (`ln(m_s/m_d) = 2.984`, `ln(m_b/m_s) = 3.808`, ratio `1.276`) requires completely different exponent ratios (`0.529` vs `0.770` vs `1.276`), so zero shared exponent scheme works across leptons and quarks.

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **Nearest single-base integer exponents `(e_2 - e_1, e_3 - e_2)` across `E_10..13` and `E_inf` (`plastic`):**
  - `E_10` (`rho = 1.176281`): `(33, 17)`, errs `+2.65%, -6.04%`, `max_log_S = 0.06235`.
  - `E_11` (`rho = 1.230391`): `(26, 14)`, errs `+6.08%, +8.35%`, `max_log_S = 0.08022`.
  - `E_12` (`rho = 1.261231`): `(23, 12)`, errs `+0.65%, -3.67%`, `max_log_S = 0.03737`.
  - `E_13` (`rho = 1.280638`): `(22, 11)`, errs `+11.66%, -9.65%`, `max_log_S = 0.11029`.
  - `E_inf` (`plastic = 1.324718`): **`(19, 10)`**, errs `+1.13%, -1.04%`, `max_log_S = 0.01119`.
- **Named `E_8` structural triples:** `(1,3,5)`, `(10,9,8)`, `|f|`, `(10,19,28)`, `(1,19,29)`, `(7,19,29)` all fail with `S >= 0.27` (`-23.7%` to `-99.4%`), except `[1, 20, 30]` / `[19, 10]` at `plastic` (`1.1%`), which is an after-the-fact shift (`20, 30` not `19, 29`).
- **10,000-trial null tests:** `Null A` (random log-uniform middle mass across best of `5` bases) gives `p(S <= 0.0112) = 0.1260` (`83.1%` within `S <= 0.05`); `Null B` (5 random bases in `[1.15, 1.40]` on real leptons) gives `p = 0.0709`. Both predictions confirmed: `(19, 10)` at `plastic` is NOT statistically unusual.
- **Cross-predictions to quarks FAIL:** `down` (`ln(s/d, b/s) = (2.9840, 3.8080)`, ratio `1.2761`) vs blind `(19, 10)` fails by `+957.9% / -63.1%` (`E_12` `(13, 16)`); `up` (`(6.3789, 4.9097)`, ratio `0.7697`) vs `(19, 10)` fails by `-64.5% / -87.7%` (`E_12` `(27, 21)`). Matches `run 1877`'s negative conclusion (`null = 0.209` multi-base, `0.897` single-base).
- **Slip/Limit:** Quark MSbar masses mix renormalization scales (`u, d, s` at `2 GeV` vs `m_c, m_b, m_t`), though the `0.529` vs `0.770` vs `1.276` ratio mismatch far exceeds running-scale shifts (even `M_Z` in `run 1877` gives `0.529`, `0.909`, `1.346`).
