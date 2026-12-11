# Lab Notes — K3: RedshiftInTheColdStart

- **Tested:** Massless (`m = 0`) uniform walk with K1's time-varying background (`c = 0.0008`, `t = -1000 -> +1000`, `omega: 0.310 -> 0.690`):
  1. `ruler_only` (`psi^2(t)` expanding, clock `N = 1`),
  2. `clock_only` (places fixed, clock `N(t) = exp(-ct)` slowing),
  3. `both` (both ruler and clock following K1).
- **Predictions:**
  - In `ruler_only`: local proper frequency redshifts strictly by `1 + z = psi^2(obs) / psi^2(emit) = (omega_obs / omega_emit)^2 = 4.953`.
  - In `clock_only`: global coordinate frequency `Omega_coord` drops by `N(obs)/N(emit)` (apparent coordinate redshift), while local proper frequency `w_loc` per local tick stays constant (`1 + z_proper = 1.000`).
  - In `both`: `N(t)` cancels in local free ticks (`w_loc = k_coord / psi^2(t)`), leaving exact proper redshift `1 + z = (omega_obs / omega_emit)^2 = 4.953` carried purely by the ruler!
