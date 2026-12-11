# Run U11: TheStepInW

**Spine section:** `Bridges to the walk` / `The limit u to 1`
**Assumes from Part T:** T2 (`t(phi) = -x*(phi)`).
**Searched first:** `CRY-1205`, `CRY-775`, `sims/run1889/lab_notes.md`.

## What is tested (predictions before running)
- P1: Transforming `H = {N(y), W}/2` to `tilde_psi = sqrt(N) psi` and tortoise coordinate `dx* = dy / N(y)` gives `(-i sigma_z d/dx* - m N(x*) sigma_x) tilde_psi = E tilde_psi`: massless continuum (`m = 0`) is **exact translation-invariant in `x* = -t(phi)`**, and translation-invariant in `phi = -(kappa/2) x* + O(1)` up to (i) mass `m e^{-2 phi}`, (ii) `O(e^{-4 phi})` metric factor `(1 - e^{-4 phi})^{-2}`, and (iii) discrete grid distortion `Delta x* = 1/N(y) = e^{2 phi}`.
- P2: Radial 3D harmonic equation `Delta u = 0` (`CRY-775`) becomes `d/dphi (cosh^2(phi) du/dphi) = 0`, solved by `u = tanh(phi)`.

## Limits
1D continuum reduction of `H = {N, W}/2` + radial 3D Laplace equation; no 3D walk simulation.
