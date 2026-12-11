# Run U8: LightOnTheChart

**Spine section:** `The classical tests`
**Assumes from Part T:** T1 (`theta = arcsin u`, `N = exp(-2 phi)`), T2 (`t(phi)` chart).
**Searched first:** `CRY-736`, `CRY-651`, `CRY-1205`.

## What is tested (predictions before running)
- P1: Optical index `n(theta) = (1 + sin theta)^3 / (1 - sin theta) = 4 e^{2 phi} / (1 + e^{-2 phi})^2`.
- P2: Check `d phi / d varphi_az` along a null ray with impact parameter `b`: varies from `0` (at turning point / photon sphere `R = 3M`) to `(M/(2b)) cos varphi_az` at infinity and diverges as `~ (2M/b) e^{2 phi}` for captured rays — NOT a rhumb line (`d phi/d varphi_az != const`).
- P3: Exact photon sphere (`R = 3M`: `u = 2 - sqrt 3`, `N = 1/sqrt 3`) and ISCO (`R = 6M`: `u = 5 - 2 sqrt 6`, `N = sqrt(2/3)`), plus classical tests table.

## Limits
Smooth profile isotropic Schwarzschild optics (`CRY-736`); no lattice dispersion.
