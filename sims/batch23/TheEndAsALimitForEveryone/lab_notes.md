# Lab Notes — E6 `TheEndAsALimitForEveryone`

- **Ran after 7 Dec stop/update:** Yes.
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-1311`, `CRY-1366`).
- **Tested & Predicted:**
  - Evolve `|0_flat>` under Batch 22 `K1` cold-start history (`psi^2(t) = (1 + tanh(c t/2))^2 = 4 / (2 - c tau)^2`, `c = 0.05, m = 0.05`, `tau in [-32/c, +0.96/c]`, `tau_left = 1/c = 20`) via exact `2x2` unitary step across `L = 800, 1600, 3200`.
  - Test comoving detector in two windows (`mid_tau_-12_c`, `sig=5/c` and `late_tau_-2_c`, `sig=1.2/c`) against `T_target = c / (2 pi) = 0.007958` and KMS control `T_ctrl`.
  - Predicted: because `H(tau) = c (1 + u)` is time-varying (not constant de Sitter) and `tau_left = 1/c` is finite, the comoving response will NOT be thermal at `c / (2 pi)`.
- **Results:**
  - First run with RK4 overflowed at early `psi^2 ~ 0.0035`; replaced with exact `2x2` matrix exponential (`||psi|| = 1` identically).
  - At `L = 3200`:
    - `mid_tau_-12_c`: `all_k` gives `T_obs = 0.2776` (`34.9 x T_target`, `52.8 x Ctrl`, `r = [0.98, 0.73, 0.61, 0.81, 0.82, 0.83]`); `low_k_0.1` gives `r = [0.0040, 0.0002, 0.0001, ...]` (`rms = 2.295`, empty/non-thermal).
    - `late_tau_-2_c`: `all_k` gives `T_obs = 0.03785` (`4.76 x T_target`, `3.60 x Ctrl`, U-shaped `r = [0.126, 0.096, 0.086, 0.086, 0.091, 0.100]`, `rms = 0.705`); `low_k_0.1` gives `r = [0.0025, 0.0006, 0.0001, 0, 0, 0]` (`rms = 1.163`, empty/non-thermal).
- **Slips & Limits:** No thermal Gibbons-Hawking spectrum at `c / (2 pi)` is found in either window; early `psi^2 -> 0` blueshifts high-`k` modes (`p ~ 900`), and late `tau -> 1/c` gives too short a proper time (`tau_left = 1/c`) for low-`E ~ c` thermality.
