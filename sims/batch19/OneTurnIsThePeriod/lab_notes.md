# Run T3: OneTurnIsThePeriod

**Spine section:** `The limit u to 1`
**Searched first:** `registry.py find "Gudermannian Mercator observer angle period"`, `seen.py "Mercator period imaginary time"`, `CRY-1258`, `CRY-791`.

## What is tested (predictions before running)
- P1: Over `C` with `Re(phi) > 0`, `tanh(phi + i pi) = tanh(phi)`, `sech(phi + i pi) = -sech(phi)`, `exp(-2(phi + i pi)) = exp(-2 phi)`, `exp(-4(phi + i pi/2)) = exp(-4 phi)`, `Re(1 - exp(-4 phi)) > 0`, so `t(phi + i pi) = t(phi) + 8 pi i M` and `t(phi + i pi/2) = t(phi) + 4 pi i M` hold with no branch-cut crossing.
- P2: `phi -> phi + i pi` maps `(cos theta, sin theta)` to `(-cos theta, sin theta) = (cos(pi - theta), sin(pi - theta))` (reflection across the pole, NOT `theta -> theta + 2 pi` as stated in CRY-1258). Hence:
  - Fourier modes even under `theta -> pi - theta` (`cos(2n theta)`, `sin((2n+1) theta)`, functions of `u = sin theta`) have period `i pi` (`8 pi i M` in `t`);
  - Fourier modes odd under `theta -> pi - theta` (`cos((2n+1) theta)`, `sin(2n theta)`, `tau * f(u)`) have antiperiod `i pi` (`G(phi + i pi) = -G(phi)`, fermionic KMS antiperiodicity);
  - general `2 pi`-periodic functions (e.g. `exp(i theta)`) have period `2 i pi` (`16 pi i M`), NOT `i pi`.
- P3: Converse fails for general analyticity on `S^1`: `H(t) = exp(-t/(4M))` is entire and `8 pi i M`-periodic in `t`, yet `H(t(phi))` has an essential singularity at `theta = 0` (`phi = 0`).

## Limits
Complex analytic continuation of the smooth profile (`u = tanh phi`, `t(phi)`); no quantum state or dynamics yet (tested in T4).
