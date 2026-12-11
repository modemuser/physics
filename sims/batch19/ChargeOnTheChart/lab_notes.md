# Run U5: ChargeOnTheChart

**Spine section:** `A charged body`
**Assumes from Part T:** T2 (`t(phi)`), T3 (imaginary-time period), T5 (quarter-turn inversion).
**Searched first:** `registry.py find "Reissner"`, `CRY-873`, `BOT-132`, `spine/charged-body.md`.

## What is tested (predictions before running)
- P1: For `u_+- = (M +- Q)/(2 rho)` (`0 <= Q < M`), setting `rho_H = sqrt(M^2 - Q^2)/2`, `u_* = rho_H / rho = tanh phi_*`, the inversion `rho' = rho_H^2 / rho` maps `u_+ <-> 1/u_-`, `N -> -N`, `psi^2 -> psi^2 / u_*^2`, leaving the spatial metric invariant.
- P2: Along a radial light ray `drho/dt = -N/psi^2`, `dt/dphi_* = (M + 2 rho_H coth(2 phi_*))^2 / rho_H = 2/kappa_+ + (i pi/2-periodic correction)`, where `kappa_+ = sqrt(M^2 - Q^2) / R_+^2`, so `phi_* -> phi_* + i pi` shifts `t` by `2 pi i / kappa_+` (`T_+ = kappa_+ / (2 pi)`).
- P3: Complexifying `rho = rho_H exp(i alpha)` connects `R_+` (`alpha = 0`) to the inner horizon `R_-` (`alpha = pi`, `kappa_- = sqrt(M^2 - Q^2) / R_-^2`).
- P4: Extremal limit `Q -> M`: `rho_H -> 0`, proper distance to `rho = 0` diverges, `T_+ -> 0`.

## Limits
Smooth profile Reissner-Nordstrom (`CRY-873` formulas assumed); no dynamics or whole-count charge discretization.
