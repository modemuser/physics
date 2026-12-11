# Lab Notes — D2 `HeatAndWork`

- **Searched first:** `registry.py find "pressure" "gas law"`, `seen.py "pressure" "gas"`, checked `T6` (`MarksPerHeat`).
- **Tested:**
  1. Pure unitary ramp of a local well on a `48`-site 1D Dirac chain (`Protocol A`, zero mark flips `dQ = 0`).
  2. Coupled body + T6 binary mark register at observer temperature `T_obs = 0.35` with exact resonant `|e,0> <-> |g,1>` bit exchange plus mechanical level work `dW = -0.04` (`Protocol B`).
- **Predicted BEFORE running:**
  - `Protocol A` gives `dE_sys == W_field` to `< 1e-13` with zero mark/entropy change.
  - `Protocol B` preserves exact global count+energy conservation `|dE_sys - (dQ_marks + dW_mech)| < 1e-13` while changing mark bit population `dn_marks` and entropy `dS_marks` in nats (`ln 2` per full thermal bit).
