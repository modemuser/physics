# Run U2: TheCrowdsTemperatureIsTheChart

**Spine section:** `A crowd and its temperature`
**Assumes from Part T:** T1 (`N = exp(-2 phi)`), T2 (`t = 8M phi + corr`).
**Searched first:** `registry.py find "Legendre"`, `CRY-1207`, `CRY-1237`.

## What is tested (predictions before running)
- P1: `1/T_c = ln N = -2 phi = -kappa t + O(1)` (`kappa = 1/(4M)`).
- P2: `H(omega) = -phi sin theta - ln cos theta + ln 2` identically, and `dH/domega = -2 phi = ln N`.
- P3: `N^q = exp(-2 q phi)` is a Boltzmann weight in the chart height `phi`, whereas `exp(-f N) = exp(-f tan^2(pi/4 - theta/2))` is NOT linear in `theta` (they are NOT simply two sides of the Mercator map).

## Limits
Exact algebraic/numerical check of smooth profile formulas (`CRY-1207`, `CRY-1237`).
