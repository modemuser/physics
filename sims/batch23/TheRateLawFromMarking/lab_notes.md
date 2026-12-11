# Lab Notes — S2: TheRateLawFromMarking

- Search before compute: `.venv/bin/python scripts/registry.py find cold start marking logistic` and `seen.py cold start marking logistic`.
- Question & prediction: On a `N_places = 200` lattice holding `B` tick-slots per place (`omega_0 = 0.05`), simulate (A) local pair probing `(i, j)` with neighbor coupling and (B) `n_walkers` ballistic 1-place/tick walkers carrying 1 bit and marking empty slots at probability `q`. Prediction: mean marked share follows the logistic curve `1 / (1 + e^{-c(t - t0)})` with `c_pred = (n_walkers / N_places) * (q / B)` in ticks, up to finite-`B` self-exclusion `(1 - 1/B)` and spatial clustering corrections.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - Local pair (`B=16,32,64`): `c_fit / c_pred = 0.7566, 0.8718, 0.9379`, `rms_logistic = 0.0084, 0.0032, 0.0023`.
  - 1D ballistic walkers (`w/N=1,2`, `B=32,64`): `c_fit / c_pred = 0.9591, 0.9274, 0.9581`, `rms_logistic = 0.0024, 0.0019, 0.0021`.
- Prediction verdict: Confirmed — microscopic mass-action marking of empty ticks reproduces the logistic law with `c ~ (walkers/place) * q / B`, modulo the put-in rule that every mark persists irreversibly and encounters sample slots uniformly.
