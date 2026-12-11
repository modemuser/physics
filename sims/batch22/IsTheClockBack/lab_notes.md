# Lab Notes — Q2: IsTheClockBack

- **Searched first:** `registry.py find "places per link" "omega"` (`CRY-649`, `CRY-660`, `CRY-662`), `seen.py "scattering" "crowd"` (`CRY-775`, `CRY-1278`).
- **Tested:** Hostile self-test of Q1 with NO `D[j]` table put in. Replaced fixed `D[j]` by live bit-occupancy streams `b_j(t) in {0, 1}` from circulating field crowds (`omega(x) = (1 + u(x))/2`, `alpha = 1 - omega`):
  1. `2A_det_free` & `2A_rnd_free`: literal "body advances only on a tick when place is free (`b_j(t) = 0`)".
  2. `2B_det_quotient` & `2B_rnd_quotient`: two-rule quotient advancing rate `(1/4) * (alpha/omega)` (`CRY-660`/`662`) driven by deterministic Sturmian vs stochastic fluctuating bit streams.
- **Predictions:**
  - `2A` (literal free-tick gating) gives effective clock `N_eff = 2 alpha = 1 - u` (half the slope of `N = alpha/omega = (1-u)/(1+u)`), so `dx` and `v^2` will be roughly HALF of `CRY-1205`'s `alpha/omega` prediction!
  - `2B_det_quotient` (deterministic periodic bit crowd at rate `alpha/omega`) will reproduce `CRY-1205` fall coherently.
  - `2A_rnd_free` and `2B_rnd_quotient` (fluctuating/random crowd occupancy in time) will dephase the quantum wavepacket (broadening `sig_x` and degrading coherent fall `v^2`).
