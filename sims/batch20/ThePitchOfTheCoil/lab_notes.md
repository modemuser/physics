# Lab Notes — K2 `ThePitchOfTheCoil`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find Mercator area "two-trees" ring sky pitch` -> 1 record (`WAL-027`).
2. `.venv/bin/python scripts/seen.py Mercator coil two-trees ring latitude sky` -> 0 lines.

## Goal
Using H4 (`TheCoil`) and H5 (`PullingTheCoil`), compute the exact coil phase angle `beta`, pitch `d phi / d beta` (`beta = M` or `E t` phase angle vs radial height `phi`), logarithmic spiral angle, and **number of coil turns `Delta beta / (2 pi)` to the pole** along two physical trajectories in isotropic Schwarzschild `u = M / (2 rho)`:
1. **Ingoing radial light ray (`d rho / dt = -N / psi^2`):** `t(phi) = 8 M phi + 2 M ln(1 - e^{-4 phi}) - 2 M / (1 - e^{-4 phi})`.
   With phase evolution at fixed far frequency `E_inf`: `d beta / dt = E_inf` (far observer's phase rate) vs local proper phase `d beta_loc / d tau = E_loc = E_inf / N`.
   Compute pitch `|d phi / d beta|` and turns `N_turns = (beta(phi_1) - beta(phi_0)) / (2 pi)` from `phi_0 = artanh(1/5)` (`rho = 2.5 M`) down to whole-count cap `phi_1 = (1/2) ln(B - 1)` across `B in {30, 100, 10^4, 10^10}` and across particle frequencies `E_inf M in {0.01, 0.1, 1.0}`.
2. **Freely falling massive body (`v_inf = 0`, released from rest at infinity with energy `E_inf = m_0`):**
   Compare proper-time phase `beta_tau = m_0 tau` (finite proper time `tau_pole` and finite coil turns to `u = 1`!) vs far-time phase `beta_t = m_0 t` (logarithmically diverging pitch & turns `~ 4 M m_0 ln(B - 1) / (2 pi)`).

## Predictions (written BEFORE running `run.py`)
- **P1 (Asymptotic light-ray pitch & turns):** Near the limit (`phi >> 1`), `t(phi) ~ 8 M phi`, so **`d phi / d beta = 1 / (8 M E_inf)` is constant** (an exact logarithmic spiral in `(z_lam, beta)` with constant geometric pitch angle!), giving total turns to whole-count cap `B`: `Delta N_turns ~ (4 M E_inf / (2 pi)) ln(B - 1)` (finite for finite `B`, logarithmic `ln B` divergence as `B -> +inf`).
- **P2 (Free-fall body proper vs far clock):** Along a radial plunge (`E = m_0`), local proper time to reach `rho = M/2` (`R = 2M`) from `R_0 = 5M` is **`Delta tau / M = (4/3) ((R_0/2M)^{3/2} - 1) ~ 3.94 M`**, so the falling body completes only **`Delta N_proper = m_0 Delta tau / (2 pi)`** coil turns (finite even as `B -> +inf`!), whereas the outside coordinate clock `t(phi) ~ 4 M ln(B - 1)` sees turns grow logarithmically while the pitch **`|d phi / d beta_proper|` diverges exponentially as `e^{+2 phi}`** near the pole (because finite proper time crosses infinite `phi` height!).
