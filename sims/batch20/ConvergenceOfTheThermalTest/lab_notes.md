# Lab Notes: S3 `ConvergenceOfTheThermalTest`

## 1. Searched first
- `.venv/bin/python scripts/registry.py find pair trace entanglement entropy wall` -> `CRY-445`, `CRY-1280`, `CRY-1291`, `CRY-870`.
- `.venv/bin/python scripts/seen.py vacuum Rindler Tolman Born` -> `CRY-445..451`.

## 2. Tested and predicted BEFORE running
- **Test:** Converge Batch 19 T4(c)'s Rindler thermal test over:
  1. Line length `L in {200, 400, 600, 800, 1000}` (`kappa = 0.08`, `m = 0.002`),
  2. Lattice step against `1/kappa`: `kappa in {0.03, 0.05, 0.08, 0.12}` at `L = 600` (so `kappa * L` and `1/kappa` vary),
  3. Generator choice: naive nearest-neighbor `W_loc` (with `k = pi` doublers), Wilson-Dirac `W_Wilson(r)` (`sin k sigma_z + (m + r(1 - cos k)) sigma_x` with `r = 0.5, 1.0`, still strictly nearest-neighbor!), and nonlocal `W_1889 = i log U_e`,
  4. Mode-by-mode Fermi-Dirac residual `|n_W(E) - 1/(exp(2 pi E / kappa) + 1)|` in `[0.05 T, 5 T]`,
  5. Whole-count finite `B in {30, 100, 300, 1000}`: discrete staircase `N_k = k/(B - k)` on `k = 1..B/2` (and `N_{-k} = -N_k`) vs smooth Rindler near the wall.
- **Prediction:**
  1. With naive `W_loc`, increasing `L` at fixed `kappa = 0.08` reduces IR/box-wall error, while decreasing `kappa` (making `1/kappa >> 1` lattice step) reduces UV lattice-discretization error — PROVIDED `kappa * L >> 1` (`L_half >~ 10 / kappa`), otherwise IR box cutoff pushes `T_fit` down. At `L = 600, kappa = 0.08`, Batch 19 got `+5.2%`; going to `L = 800, kappa = 0.05` should shrink the error toward `~1-2%`!
  2. `W_Wilson` eliminates the `k = pi` doubler modes while keeping `||H_RL||/||H_R|| = 0` (`W` is still strictly nearest-neighbor!), so it should give cleaner mode-by-mode Fermi-Dirac agreement without boundary doubler pollution!
  3. For whole counts `B`, `N_k = k/(B - k)` at `s_k = M/(2 rho_k)`? Wait: along proper distance `s` near the limit (`s_k ~ 4 M k / B`, Batch 18 `ShellsOfTheLimit` + `T2`), `N_k = k/(B - k) ~ k/B ~ s_k / (4 M) = kappa * s_k`, EXCEPT: (a) there is a minimum nonzero clock `N_1 = 1/(B - 1)` (floor cutoff), and (b) `B` discrete shells cover `u ∈ (0, 1 - 2/B]` with step `Delta y = 4 M / B`, so `kappa_eff(B)` is still `1/(4M)` in units where `4M/B` is the shell spacing, or if `B` counts steps of fixed lattice spacing `a = 4M/B`, `kappa_a = a/(4M) = 1/B`! Thus finite `B` introduces a UV/IR cutoff (`N_min = 1/(B-1)` and `N <= 1`), truncating modes below `E ~ kappa / B` and saturating occupations away from `0` and `1` at small `B = 30`.
