# Lab Notes — Q5: LightOnTheQueue

- **Searched first:** `registry.py find "places per link" "omega"` (`CRY-660`, `CRY-662`, `CRY-640`), Batch 21 `D1` (`EnergyAndMass.lean`).
- **Tested:** A massless (`m = 0`) Gaussian wavepacket on Q1's decomposed queue chain (`S = 8, scale = 8, M = 25`), launched at `x = 55` and tracked past two probes at `x_1 = 75` and `x_2 = 185`.
- **Predictions:**
  - Local coordinate speed `dx/dt` matches `N / (S * scale * psi^2)` to `< 1%`.
  - Global frequency `Omega` (per global tick) stays conserved (`Omega_1 = Omega_2`), while local proper frequency `w_loc` (per exit/free tick at the probe) redshifts strictly by `w_loc_1 / w_loc_2 = N_2 / N_1 = exp(2(phi_1 - phi_2))`.
  - Total coordinate travel delay matches `S * scale * int (psi^2/N - 1) dx`.
