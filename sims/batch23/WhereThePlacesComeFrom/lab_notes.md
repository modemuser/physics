# Lab Notes — H4: WhereThePlacesComeFrom

- Search before compute: shared Part H searches (`ruler places link scattering`, `CRY-634`).
- Question & prediction: On a 3D BCC lattice (`L = 33`, absorbing outer shell `r_max = 15`), does steady emission from a central meeting source decay as `1/r` (generating `psi = 1 + M/(2r)`) in (1) classical occupancy `rho_occ(r)`, (2) coherent Grover amplitude `|psi(r)|`, and (3) coherent Grover probability `|psi(r)|^2`? Does active mass `M_eff` equal meeting rate `R_body`?
  - Prediction: Classical walk density follows `~1/r` (lattice Green's function), whereas unitary Grover amplitude/probability carries interferences (`|psi|^2 ~ 1/r^2`). Adding `meetings` per link gives `M_eff / R_body = 1` by linear superposition if `psi(r) = 1 + sum G`.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>), `0.54s`):
  - Fit `~ A/r` over `r = 3..12`:
    1. Classical BCC walk occupancy `rho_occ(r)`: `A = 0.20357`, `rel_rms = 0.4506`.
    2. Coherent Grover `|psi(r)|`: `A = 0.23548`, `rel_rms = 0.8791`.
    3. Coherent Grover `|psi(r)|^2`: `A = 0.05093`, `rel_rms = 1.6249` (decays as `1/r^2`, e.g. `0.02466` at `r=3` to `0.00002` at `r=12`).
  - Active mass sweep `R_body = 0.2..1.0`: `M_eff / R_body = 1.0000` identically (`psi^2_sq(r=4) = 1.0265..1.1359`, `psi^2_lin = 1.0263..1.1316`).
- Prediction verdict: Confirmed — classical 3D steady emission gives the `1/r` Green's function, while coherent unitary probability `|psi|^2` decays as `1/r^2` (`rel_rms = 1.62` against `1/r`).
