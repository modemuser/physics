# Lab Notes — S1: HistoryOnTheStack

- Search before compute: `.venv/bin/python scripts/registry.py find stack history CRY-080` and `seen.py stack history CRY-080`.
- Question & prediction: Starting all 240 E8 roots at stack level `n = 0`, track the share above level `0` after `d` days on E9 (`T9^30`), and the positive-coordinate share under E10 (`T10^t`). Prediction: on E9 the share jumps on day 1 to `106/240` and stays constant (no logistic law, no `1/2`, no growth in share); on E10 all 240 roots grow exponentially as `rho^t` (`120/240` positive, `120/240` negative), still with no logistic saturation.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - Shift counts: `climb=106, fall=106, stay=28` (sum `240`).
  - E9 (`d = 0, 1, 2, 5, 10, 50, 100`): `share(>0) = 0 -> 0.441667` (`106/240`) identically for every `d >= 1`; `share(>=0) = 1.0 -> 0.558333` (`134/240`) identically for every `d >= 1`; `mean|n| = 2.2500 * d`.
  - E10 (`t = 0..40`): all `240/240` roots have non-zero `c_+` (`120 > 0, 120 < 0`); `share(v_9 > 0)` goes `0 -> 0.2375 -> 0.3833 -> 0.4875 -> 0.5000`; `mean|v_9| / rho^t -> 0.2483` (`rho = 1.17628`).
- Prediction verdict: Confirmed identically.
