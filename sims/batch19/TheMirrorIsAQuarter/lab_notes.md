# Run T5: TheMirrorIsAQuarter

**Spine section:** `The limit u to 1`
**Searched first:** `registry.py find "inversion"`, `seen.py "stack boost"`, `CRY-1258`, `WAL-028` (old map, consulted not carried).

## What is tested (predictions before running)
- P1: Under `phi -> phi + i pi/2`, `tanh(phi + i pi/2) = 1/tanh(phi)`, `exp(-2(phi + i pi/2)) = -exp(-2 phi)`, `alpha' = -alpha/u`, `omega' = omega/u`, `alpha' + omega' = 1`, `psi' = psi/u`, `t -> t + 4 pi i M`.
- P2: Under real inversion `rho' = M^2/(4 rho)`, `(psi')^4 (drho'/drho)^2 = psi^4` and `(psi')^4 rho'^2 = psi^4 rho^2` identically, and two quarter turns give `8 pi i M`.
- P3: Discrete shells `rho_k = (M/2) B/(B - 2k)` invert to `rho_k' = (M/2)(B - 2k)/B = M/2 - k M/B` (uniform spacing `M/B` inward to the center `rho' = 0` at `k = B/2`).

## Limits
Smooth profile inversion + discrete shell pairing (`rho_k, rho_k'`); no dynamics.
