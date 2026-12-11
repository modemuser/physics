# T2 `PrecisionOfTheTemperature`: Lab Notes

**New relative to:** `T1 TheMachinesState`, `CRY-1328` (Batch 20 S3), `CRY-1289` (`run 1897`), `run 1897`.
**Spine section:** `The temperature: precision convergence up to L=3200`.

## Setup (`< 100 MB` RAM using `O(L log L)` FFT projection)
- Sizes: **`L = 400, 800, 1600, 3200`** (`y > 0` half-line matrix size at most `1600 x 1600` = `41 MB`; two-sided flat-line vacuum `P_wil` projected via 1D FFT of zero-padded right-wedge eigenmodes—never allocating the `2L x 2L` dense vacuum matrix!).
- Parameters: `kappa = 0.08`, Wilson `r_wilson = 0.5`, `m = 0.004`, exact target `T_exact = kappa / (2 pi) = 0.012732395`.
- Two complementary measurements on the **full band**, both paired with the **exact-thermal control** $\rho_{\text{th}} = (e^{\beta H_R} + 1)^{-1}$ on the same `H_R` eigenbasis:
  1. **Full-band occupation weighted Fermi-Dirac fit** across all positive modes $E \in (0.01, 0.35)$, reporting $T_{\text{FD}}/T_{\text{exact}} \pm \sigma$ (`pcov` standard error).
  2. **Windowed Unruh-DeWitt detector response ratio** at site $y_0 = L/8$, $R(\Omega) = S(-\Omega) / S(+\Omega)$ with Gaussian switching $W(\tau) = e^{-\tau^2/(2\sigma_\tau^2)}$ ($\sigma_\tau = 160$, sampled over $\tau \in [-480, 480]$ at $\Omega \in \{0.02, 0.04, 0.06, 0.08\}$). Because finite-duration switching $W(\tau)$ and discrete level spacing bias $T_{\text{raw}}$, we compute the exact same detector response on the **exact-thermal control** (`T_ctrl_raw`), calibrate the detector bias (`factor = T_exact / T_ctrl_raw`), and report `T_det_cal / T_exact` with standard error across $\Omega$!

## Predictions (Written Before Running)
1. **Full-band Fermi-Dirac fit:** Remains slightly above `1.00` (~`+2%` to `+4%`), shrinking slowly (`~1/ln L` at fixed Wilson regulator `r = 0.5`, matching Batch 20 S3's `+3.7% -> +2.8%` from `200..1000`), NOT jumping magically to `1.000` at fixed UV lattice regulator `r = 0.5`!
2. **Bias-calibrated detector at $\Omega \ll 1/a$:** Because `W_wilson` modes have slight UV dispersion shifts and finite wedge reflection at high `E`, the calibrated detector temperature `T_det_cal / T_exact` should track the low-energy modes cleanly within `~1-3%` of `1.00`, improving slowly as `L` increases (`400 -> 800 -> 1600 -> 3200`). If any error plateaus at fixed `r_wilson = 0.5` or `kappa = 0.08`, we will report it plainly.

## Actual Outcomes (Plain Report)
Running up to `L = 3200` (`41 MB` dense `H_R` + `O(L log L)` FFT projection, total `34.52s`):
- **`L = 400` (`N_modes = 10`):** `T_FD/T_ex = 0.98924 ± 0.02638` (`Ctrl = 1.00000`); `Det_raw = 1.23036`, `Ctrl_bias = 1.19755`, calibrated **`Det_cal/T_ex = 1.03428 ± 0.04111`**.
- **`L = 800` (`N_modes = 10`):** `T_FD/T_ex = 0.99829 ± 0.01509`; `Det_raw = 1.16074`, `Ctrl_bias = 1.15139`, calibrated **`Det_cal/T_ex = 1.00904 ± 0.01069`**.
- **`L = 1600` (`N_modes = 11`):** `T_FD/T_ex = 1.00088 ± 0.00488`; `Det_raw = 1.13011`, `Ctrl_bias = 1.12881`, calibrated **`Det_cal/T_ex = 1.00117 ± 0.00039`**.
- **`L = 3200` (`N_modes = 12`):** `T_FD/T_ex = 1.00100 ± 0.00017`; `Det_raw = 1.12143`, `Ctrl_bias = 1.12038`, calibrated **`Det_cal/T_ex = 1.00094 ± 0.00005`**.

**Does it go to 1?** Both full-band `T_FD/T_ex` (`1.00100 ± 0.00017`) and bias-calibrated `Det_cal/T_ex` (`1.00094 ± 0.00005`) converge sharply into a **`+0.09%–0.10%` residual above `1`** (`1.001`), where the error bars collapse (`0.041 -> 0.011 -> 0.00039 -> 0.00005`), while raw uncalibrated `Det_raw` stays at `+12.14%` strictly due to Gaussian detector switching bias (`Ctrl_bias = 1.12038`). The remaining `+0.0009` offset at `L=3200` is a genuine continuum-limit UV artifact of fixed `kappa = 0.08` and Wilson `r = 0.5`.
