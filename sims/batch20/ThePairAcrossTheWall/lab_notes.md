# Lab Notes: S1 `ThePairAcrossTheWall`

## 1. Searched first
- `.venv/bin/python scripts/registry.py find pair trace entanglement entropy wall` -> 14 records (`CRY-445` Unruh/Tolman/BMV parked top-down showcase, `CRY-1280` observer's sphere lead, `CRY-1291` crowd temperature `1/T_c = -2 phi`, `CRY-870` binary entropy / `S_eq_area_div_four`).
- `.venv/bin/python scripts/seen.py vacuum Rindler Tolman Born` -> 7 lines (`CRY-445..451` parked target archive).

## 2. Tested and predicted BEFORE running
- **Test:** Check numerically across `rho in (M/2, 10 M]` (`M = 1`, `kappa = 1/(4M) = 0.25`, `T_H = kappa/(2 pi)`) whether the two-rules spatial shares `(alpha(rho), omega(rho))` with `u = M/(2 rho)` match a reduced thermal Boltzmann/Fermi factor `omega/alpha = exp(+E_eff / T_loc)` or `alpha/omega = exp(-E_eff / T_loc)` at fixed far frequency `E_inf` and Tolman local temperature `T_loc = T_H / N(rho)`.
- **Prediction:**
  1. For a fixed mode frequency `E_inf > 0` at `T_loc = T_H / N`: `E_loc / T_loc = (E_inf / N) / (T_H / N) = E_inf / T_H = 8 pi M E_inf` is **constant in `rho`**, whereas `2 phi(rho) = ln(omega/alpha) = -ln N(rho)` **varies monotonically from `0` at infinity to `+inf` at `rho = M/2`**. Therefore `(alpha(rho), omega(rho))` of the spatial profile CANNOT be the reduced state of a single fixed-frequency mode at Tolman temperature!
  2. Matching `2 phi(rho) = E_eff(rho) / T_H` forces `E_eff(rho) = -(ln N(rho)) / (8 pi M)`, which depends on position `rho` and diverges at `rho = M/2`, so it is NOT a mode's far frequency.
  3. Conversely, for a fermionic Unruh/Rindler mode of energy `E`, `tan lambda_mode = exp(-pi E / kappa)` gives `phi_mode = -pi E / kappa` (constant in `rho`, parameterized by `E`), which shares the exact `Hinge` algebra (`S1` Lean) without making the spatial `phi(rho)` a thermal mode.
