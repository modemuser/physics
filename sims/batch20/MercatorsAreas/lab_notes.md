# Lab Notes — K1 `MercatorsAreas`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find WAL-194 conformal Koide boost latitude horizon` -> 1 record (`CRY-451`, confirming `S = A/(4G)` vs raw link count and isotropic Schwarzschild area `16 pi M^2`).
2. `.venv/bin/python scripts/seen.py conformal Koide boost area volume horizon` -> 0 lines.

## Goal
Reconcile three different area/metric factors on the Hinge:
1. **Mercator chart map factor (`TheChartIsALogarithm`, `[known math]`):**
   On `(theta, az) -> (phi, az)` with `sin theta = tanh phi`, the conformal metric is `ds^2_sph = sech^2(phi) (dphi^2 + daz^2)`, so the conformal factor mapping flat strip to unit sphere is `cos^2 theta = 4 alpha omega`, while the inverse **flat-to-sphere enlargement factor** is `sec^2 theta = 1 / (4 alpha omega) = cosh^2 phi`. Check the integral over latitude `[0, theta]` (`area_Merc = int_0^phi cosh^2?` vs spherical area `int_0^theta cos t dt = sin theta = u`!).
2. **Batch 18 isotropic spatial factor (`TheTwoRulesOnTheHinge`, `[model theorem]`):**
   In 3D isotropic coordinates `ds^2_3 = psi^4 (drho^2 + rho^2 dOmega^2)` with `psi = 2 omega = 1 + u`, angular sphere area is `4 pi rho^2 psi^4 = 4 pi rho^2 * (16 omega^4)`, so areal radius is `R = rho psi^2 = 2M / (1 - e^{-4 phi}) -> 2M` as `phi -> +inf`, and horizon area is `16 pi M^2`.
3. **`WAL-194` spherical vs hyperbolic volume/area check (`H_3` vs `S^2`):**
   Compare: (a) Mercator flat-chart area enlargement `sec^2 theta = 1/(4 alpha omega) -> +inf` at the pole (`phi -> +inf`), vs (b) 3D proper spatial area element `4 pi rho^2 psi^4 = 4 pi (2 M / (1 - e^{-4 phi}))^2 -> 16 pi M^2` (finite!) and proper radial distance `s(phi) = M / sinh(2 phi) - M ln(tanh phi) -> 0` (volume inside sphere `r_proper` stays finite!).

## Predictions (written BEFORE running `run.py`)
- **P1 (`sec^2 theta` vs `psi^4` are DIFFERENT objects on DIFFERENT spaces):**
  - `sec^2 theta = 1 / (4 alpha omega) = cosh^2 phi` diverges exponentially as `(1/4) e^{2 phi}` near the limit (`alpha -> 0`), because a flat Mercator cylinder stretches polar circles to infinite scale relative to the unit sphere `S^2`.
  - Meanwhile, the 3D isotropic spatial factor `psi^4 = 16 omega^4` stays **strictly bounded** in `[1, 16]` (`1` at equator `phi = 0`, `16` at the pole `omega = 1`), and multiplying by `rho^2 = M^2 / (4 tanh^2 phi)` gives **finite** physical area `A(phi) = 16 pi M^2 / (1 - e^{-4 phi})^2 -> 16 pi M^2` (`WAL-194` volume stays finite as `s^3`, NOT blowing up like Mercator flat area!).
- **P2 (Ratio `psi^4 / sec^2 theta = 64 alpha omega^5`):** vanishes at the pole (`alpha -> 0`), whereas `sec^2 theta * (alpha / omega) = sec^2(theta) * N = 1 / (4 omega^2) = 1 / psi^2 -> 1/4` stays finite — showing how `N` cancels the Mercator stretch!
