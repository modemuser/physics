# Lab Notes — T1: TemperatureWithNothingPutIn

- **Searched first:** `registry.py find "Unruh" "Rindler"`, `seen.py "KMS" "image"` (`CRY-1289`, `CRY-1311`, `CRY-1367`, Batch 21 `T1`, `T2`).
- **Tested:** Removing both the Rindler boost generator `H_R` and any hidden calibration from Batch 21 `T1`/`T2`, using an explicit two-level Unruh-DeWitt detector coupled to the flat-chart walk's lowest band `|0_flat>` (`L = 800, 1600, 3200`, 3 distances `s_obs = 10, 20, 40`, `kappa = 0.08`):
  - `1A`: Static detector on `U_e` in `|0_flat>`.
  - `1B`: Static free-tick detector on Q1's actual queue chain `U_queue` starting from `|0_flat>`.
  - `1C`: Two-level UDW detector along proper-tick worldline `(t(tau), x(tau))` in `|0_flat>`, both with Fermi-Walker boost weight (`use_spinor_boost=True`) and bare unboosted spinor (`use_spinor_boost=False`), alongside an exact thermal-by-construction Control on the same discrete mode spectrum and Gaussian window.
- **Predictions:**
  - `1A`: Exact `W_up = 0` (`T_obs = 0`).
  - `1B`: `U_queue` has no horizon cut (`N >= 0.05`) and is time-independent; `|0_flat>` will NOT thermalize to `kappa/(2 pi)` at a static detector (`W_up` tiny or non-thermal).
  - `1C` (with `use_spinor_boost=True`): Uncalibrated `T_obs` will converge toward `T_loc = kappa/(2 pi N(s))` (Tolman `T_obs * N = kappa/(2 pi)`) across `L = 800 -> 3200`, with window/lattice bias visible in both uncalibrated and Control. Without spinor boost (`use_spinor_boost=False`), `T_obs` will deviate systematically from `kappa/(2 pi)`!
  - **Honest distinction:** Even in `1C`, the hyperbolic Rindler worldline `(t(tau), x(tau))` and spinor boost weight come from standard spacetime kinematics, NOT from Q1's static queue alone.
