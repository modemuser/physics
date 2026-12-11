# Run T2: TicksAreTheFlatChart

**Spine section:** `The limit u to 1`
**Searched first:** `registry.py find "Gudermannian Mercator observer angle period"`, `seen.py "Mercator period imaginary time"`, `CRY-1258`, `CRY-739`, `CRY-1205`, `Batch18/TheLimitIsRindler.lean`.

## What is tested (predictions before running)
- P1: Starting from the two rules `dt/drho = -psi^2/N` and `rho(phi) = M/(2 tanh phi)`, `dt/dphi = 8M / (1 - exp(-4 phi))^2` holds symbolically, and `t(phi) = 8M phi + 2M ln(1 - exp(-4 phi)) - 2M/(1 - exp(-4 phi))` equals `-r*(R)` identically.
- P2: `t(phi) - 8M phi` is bounded between `2M ln(1 - e^{-4 phi_0}) - 2M/(1 - e^{-4 phi_0})` and `-2M` on `[phi_0, inf)` for any `phi_0 > 0`.
- P3: Massive body turn-back `N_0/N = (pi - m)/m` sits at finite chart height `phi_turn = phi_0 + (1/2) ln((pi - m)/m)`.
- P4: Proper distance `s(phi) = M/sinh(2 phi) - M ln(tanh phi)` satisfies `ds/dphi = -N dt/dphi` and `s(phi) ~ 4M exp(-2 phi) -> 0` as `phi -> inf`.

## Limits
Smooth profile only (`u = M/(2 rho)`); no lattice discretization.
