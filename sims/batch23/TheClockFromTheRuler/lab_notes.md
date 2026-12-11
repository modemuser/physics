# Lab Notes — H3: TheClockFromTheRuler

- Search before compute: `.venv/bin/python scripts/registry.py find perihelion bending isotropic` and `.venv/bin/python scripts/seen.py perihelion bending isotropic` (`CRY-087`, `CRY-640`, `CRY-646`).
- Question & prediction: Derive the clock factor implied purely by the 1-rule ruler `psi^2 = (1+u)^2` (`c_light = 1/psi^2`, `clock = 1/psi^2`), compare it analytically to `N = (1-u)/(1+u)`, and score ALL FOUR classical GR tests simultaneously (fall, gravitational redshift, light bending, Shapiro time delay, perihelion precession) across four models (`1_ruler_psi2_only`, `2_light_psi4_body_psi2`, `3_both_psi4`, `4_two_rule_schwarzschild`).
  - Prediction: `1_ruler_psi2_only` matches Fall (`1`) and Redshift (`1`) at `O(u)`, differs from `N` by `u^2/(1+u)^2` at `O(u^2)`, and **fails** Bending (`0.500`), Shapiro (`0.500`), and Perihelion (`1/4 = 0.250`); only `4_two_rule_schwarzschild` (`gamma=1, beta=1`) passes all four.
- Implementation: [run.py](file://<local-path>) — SymPy exact weak-field expansions + orbital effective-potential PPN formula + exact `scipy.integrate.quad` numerical geodesic integrals at `r_min / M = 2000`.
- Observed output ([out.txt](file://<local-path>), `0.45s`):
  - Exact difference: `1/psi^2 - N = u^2 / (u^2 + 2u + 1) = u^2 - 2u^3 + 3u^4 + O(u^5)`.
  - Scoreboard:
    1. `1_ruler_psi2_only`: `Fall=1.000`, `Redshift=1.000`, **`Bend=0.500` (num `0.50059`)**, **`Shapiro=0.500`**, **`Peri=1/4=0.2500` (num `0.25008`)** [`gamma=0.00, beta=1.25`].
    2. `2_light_psi4_body_psi2`: `Fall=1.000`, `Redshift=1.000`, `Bend=1.000` (num `1.00276`), `Shapiro=1.000`, **`Peri=11/12=0.9167` (num `0.91799`)** [`gamma=1.00, beta=1.25`].
    3. `3_both_psi4`: `Fall=2.000`, `Redshift=2.000`, `Bend=1.500` (num `1.50651`), `Shapiro=1.500`, `Peri=5/4=1.2500` (num `1.25269`) [`gamma=1.00, beta=4.50`].
    4. `4_two_rule_schwarzschild`: `Fall=1.000`, `Redshift=1.000`, `Bend=1.000` (num `1.00296`), `Shapiro=1.000`, `Peri=1=1.0000` (num `1.00173`) [`gamma=1.00, beta=1.00`].
- Prediction verdict: Exact match. The single `psi^2` ruler **fails** light bending (`1/2`), Shapiro (`1/2`), and perihelion (`1/4`).
