# Run T4: WhatTheObserverSees

**Spine section:** `The limit u to 1` / `The observer's angle`
**Searched first:** `registry.py find "Unruh Bogoliubov thermal two-point"`, `seen.py "Mercator period imaginary time"`, `BOT-126`, `CRY-445`..`CRY-447` (parked, top-down Unruh), `CRY-1279` (run 1896).

## What is tested (predictions before running)
- P1 (part b): Near the limit (`N(y) = kappa y`, `y > 0`), stationary modes of run 1889's walk `H = {N, W}/2` have spatial envelope `|psi(y)| ~ y^{-1/2}` and phase `~ +/- (E/kappa) ln(y)`, hence under `phi -> phi + i pi` acquire `-exp(+/- 2 pi E/kappa)` (NOT periodic/antiperiodic for `E != 0`).
- P2 (part c, static Boulware vacuum `|0_B>`): Filling `E < 0` of `H_R` gives `n_B(E) = 0` for `E > 0`; `G_B^>(-i tau)` decays monotonically and does NOT satisfy KMS `G^>(-i(beta - tau)) = G^<(-i tau)` at `beta = 2 pi / kappa` (it is `T = 0`).
- P3 (part c, parallel-view vacuum `|0_W>`): Filling the negative-frequency band of the uniform parallel walk `W` on the two-sided chain `[-L/2, L/2]` with `N(y) = kappa y` gives right-wedge occupation `n_W(E)` matching the Fermi-Dirac distribution `1 / (exp(2 pi E / kappa) + 1)` at `T = kappa / (2 pi)` for low energies `E << 1` (and for `N(y)` from the curved two-rules profile near the limit), and satisfies KMS `G_W^>(-i tau) ≈ G_W^<(-i(tau - beta))` in the continuum window.
- P4 (part c, open vs two-sided): Checking whether `W` (run 1889's exact `W = i log U_e`, which has `1/r` spatial tails at `m = 0`) vs local Dirac lattice `W_loc = sin(k) sigma_z - m sigma_x` affects wedge decoupling across `y = 0`.

## Limits
1D lattice walk (`L = 400` sites, 800x800 Hermitian diagonalization); Dirac sea (`|0_B>` or `|0_W>`) is put in; two-sided mirror `N(-y) = -N(y)` is required for `|0_W>`.
