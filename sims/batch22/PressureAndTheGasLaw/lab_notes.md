# Lab Notes — D1 `PressureAndTheGasLaw`

- **Searched first:** `registry.py find "pressure" "gas law"` (`CRY-1375`, `STA-060`), `seen.py "pressure" "gas"`.
- **Tested:**
  1. Exact `<v_x^2>` pressure-to-energy ratio on the 4 tetrahedral null links (`1/3`) vs 3D Strang BCC Dirac walk across `m in [0, 0.05, 0.20, 0.60]` and `k_max in [0.25, 0.50, 1.00]`.
  2. Grand-potential pressure `P_gp V / (N T_obs)` and link-hop virial `P_hops V / (N T_obs)` on a `24^3` periodic BCC box across filling `{0.005, 0.10}` and observer temperatures `T_obs in {0.02, 0.08, 0.30, 1.00}`, contrasted against crowd temperature `T_c`.
- **Predicted BEFORE running:**
  - `P = rho/3` holds strictly on the 4 tetrahedral null links (`0.333333`) and approaches `1/3` as `m, k -> 0`, falling below `1/3` at finite mass or higher lattice `k`.
  - Dilute `T_obs = 1.0` approaches ideal gas `P V / (N T_obs) -> 1.00`, low `T_obs` exhibits Fermi degeneracy pressure (`> 1`), and `T` in `P V = N T` is strictly `T_obs`, never `T_c`.
