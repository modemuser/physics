# Lab Notes — P4 `WavesConverged`

- **Searched first:** `registry.py find "Fierz-Pauli" "trace"`, `seen.py "Fierz-Pauli" "trace"`, `sims/batch21/WavesFromThePair3D/run.py` (`X3`).
- **Tested:** Memory-lean `float32` 3D leapfrog (`19`-pt isotropic Laplacian) on box sizes `N = 41, 65, 97` (`half_len = 20, 32, 48`, `< 160 MB` RAM) with graded quadratic absorbing sponge (`w = 5, 8, 10` outer cells) + outer characteristic Sommerfeld BC:
  1. Box convergence (`N = 41 Sommerfeld-only` vs `N = 41, 65, 97` with sponge) at `Omega = 0.10`.
  2. Five-frequency sweep (`Omega in [0.06, 0.075, 0.09, 0.105, 0.12]`) at `N = 97` across wave-zone shells `r = 24, 30, 35` (`2*Omega*r = 2.9..8.4`), reporting `mean +/- std` error bars and `Omega^6` scaling slope.
- **Predicted BEFORE running:**
  - Graded absorbing sponge + larger wave-zone shells at `N = 97` collapse Batch 21 `X3`'s `0.56..0.87` boundary-reflection spread into a tight plateau near `~0.95..1.00` (residual ~3-6% finite source Gaussian `sigma=1.6` & discrete `O(k^2)` lattice factor) with power-law slope near `6.0`.
