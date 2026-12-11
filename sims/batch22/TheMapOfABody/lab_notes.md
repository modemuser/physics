# Lab Notes — Q4: TheMapOfABody

- **Searched first:** `registry.py find "places per link" "omega"`, `seen.py "scattering" "crowd"` (`CRY-597`, `CRY-775`, Batch 21 `W8`).
- **Tested:** Couple a massive walker of rest-mass angle `m` (`0.02..0.40`, plus `m=0` control) to 3D BCC field-walker scattering (`S_8`, `CRY-775`) via the candidate occupation rule "body occupies/converts empty ticks at rate `q(m)`" (`q = m`, `q = 2m/pi`, `q = sin m`), and measure active gravitational mass `M_act` from the induced harmonic profile `u(r) = M_act/(2r)`.
- **Predictions:**
  - At `m = 0`, `M_act = 0` identically.
  - At small `m`, `M_act` scales linearly with `m` with constant `G_eff = M_act / m`, rolling over slightly at larger `m` (`0.2..0.4`) due to saturation `(1 - u_in(0))` at the origin!
  - Rest mass `m` (coin angle) and active mass `M_act` (1/r tail amplitude) remain distinct until the occupation rule `q(m)` is derived from the coin dynamics.
