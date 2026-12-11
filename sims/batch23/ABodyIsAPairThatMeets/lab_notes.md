# Lab Notes — H2: ABodyIsAPairThatMeets

- Search before compute: shared Part H searches (`ruler places link scattering`, `CRY-634`, `CRY-640`).
- Question & prediction: Model a body strictly at 1 place/tick (no waits) as: (A) two explicit massless walkers bouncing between walls `L_p` places apart vs `L_link` links apart; (B) a massive Dirac walker (`m = 0.35`, `C(m)` at link joins only, `M = 40, S = 4`). Prediction: fixed-place box `A1` has flat rate and `dx = 0`; fixed-link box `A2` slows as `1/psi^2` and drifts inward; Version B falls inward at all `u_0`, with rest frequency scaling as `m / (S * psi^2)` and coordinate energy `w` conserved (`df = 0`).
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>), `0.57s`):
  - `A1` (`L_p = 16` places): `rate = 0.03125` (exact `1/32`), `dx = +0.00000`.
  - `A2` (`L_link = 4` links, `u = 0.133`): `rate/flat = 0.77108` vs `1/psi^2 = 0.77841`, `dx_drift = -1.8045`.
  - Version B (`u_0 = 0.05, 0.10, 0.20, 0.35`): all four fall inward (`dx = -101.248, -70.338, -7.447, -3.253`); rest frequency matches `m/(S*psi^2)` (`0.07938 vs 0.07937` at `u_0=0.05`, `0.07286 vs 0.07231` at `u_0=0.10`, `0.04372 vs 0.04801` at `u_0=0.35` where `m/(S psi^2)` small-angle linearization departs from `arccos` dispersion); coordinate frequency is conserved during fall (`df = 0.00e+00` at every `u_0`); kinetic ratio `v^2 / Delta(1/psi^2)` is `0.8250, 0.4786, 0.0168, 0.9654` (order-unity at low `u`, suppressed near turning/edge at intermediate `u` due to lattice group-velocity bandwidth).
- Prediction verdict: Confirmed. A join-meeting body slows as `1/psi^2`, conserves coordinate frequency during static fall (yielding gravitational redshift when compared across fixed-link rulers), and falls inward.
