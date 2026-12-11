# Run U6: TwoSpheresOnOneChart

**Spine section:** `The limit u to 1`
**Assumes from Part T:** T5 (mirror inversion), T6 (Kelvin's transform and images).
**Searched first:** `registry.py find "bispherical"`, `CRY-793`, `CRY-1232`, `Batch18 B8/A5`.

## What is tested (predictions before running)
- P1: For `u = M_1/(2 r_1) + M_2/(2 r_2)`, Kelvin inversion about sphere 1 (`R_1 = M_1/2`) maps body 2 to an image mass `M_2' = M_2 R_1 / d` at `R_1^2 / d`, starting an infinite image chain (`T6`).
- P2: On the limit surface `u = 1`, local surface gravity `kappa(theta_ang) = |grad u|/8` varies tidally with polar angle even for `M_1 = M_2` at finite `d`, and for `M_1 != M_2` the two disconnected horizons have distinct surface gravities (`~ 1/(4M_1)` vs `~ 1/(4M_2)`), so there is NO single chart and NO common temperature when `M_1 != M_2` (nor exact constant `kappa` for finite `d` when `M_1 = M_2`).

## Limits
Static Brill-Lindquist two-body superposition (`u = M_1/(2r_1) + M_2/(2r_2)`); no dynamical evolution.
