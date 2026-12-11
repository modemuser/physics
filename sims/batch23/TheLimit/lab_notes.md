# Lab Notes — H6: TheLimit

- Search before compute: shared Part H searches (`ruler places link scattering`, `CRY-634`, `CRY-640`).
- Question & prediction: On the 1-rule ruler-only chain (`n_p = S*(1+u)^2`, `1 place/tick`, no waits), evaluate `c_light` and the H2 Version B massive pair frequency as `u -> 1` (`0.50, 0.80, 0.95, 0.99, 1.00`), vs adopted `N = (1-u)/(1+u)`, and check the dynamic no-re-meeting threshold.
  - Prediction: On a static `psi^2` chain nothing freezes at `u = 1`: `c_light -> 1/4` and pair rate `-> ~0.266` (`1/4` order), while `N -> 0`. Two chi closing at 2 places/tick only fail to re-meet if new places are created at `>= 2` places/tick.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>), `0.14s`):
  - `u=0.50` (`n_p=18`): `c_light = 0.4444` (`1/psi^2 = 0.4444`), `H2_rate = 0.4602`, `N = 0.3333`.
  - `u=0.80` (`n_p=26`): `c_light = 0.3077` (`0.3086`), `H2_rate = 0.3170`, `N = 0.1111`.
  - `u=0.95` (`n_p=30`): `c_light = 0.2667` (`0.2630`), `H2_rate = 0.2761`, `N = 0.0256`.
  - `u=0.99` (`n_p=32`): `c_light = 0.2500` (`0.2525`), `H2_rate = 0.2659`, `N = 0.0050`.
  - `u=1.00` (`n_p=32`): `c_light = 0.2500` (`0.2500`), `H2_rate = 0.2659`, `N = 0.0000`.
  - Dynamic threshold verified: two chi closing at `2` places/tick never re-meet iff `d(places)/dt >= 2` places/tick.
- Prediction verdict: Confirmed cleanly.
