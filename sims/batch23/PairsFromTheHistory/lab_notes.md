# Lab Notes — S4: PairsFromTheHistory

- Search before compute: shared Part S searches (`cold start marking logistic`, `CRY-1403`).
- Question & prediction: On the cold-start trajectory (`omega = 1/(1 + e^{-c t}), N = e^{-c t}, psi^2 = (2*omega)^2`), integrate non-adiabatic Dirac Bogoliubov pair creation `|beta_k|^2` across modes `k in [0.05 m, 2.5 m]` (`m = 0.25`) vs `c / m`. Prediction: creation peaks late (as `omega > 0.5`, confirming K4) because `m * N(t)` drops while `|dN/dt / N| = c` stays finite; total pairs scale smoothly with `c / m`, strongly suppressed at `c << m` and still `< 1` per place even up to `c/m ~ 1..3`.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - Late-peaking check (`c = 0.15, m = 0.25`): `p_pair_inst` grows `0.000000` (`t=-25, om=0.023`), `0.000424` (`t=-12.5, om=0.133`), `0.000382` (`t=0, om=0.5`), peaking late at `0.013628` (`t=+12.5, om=0.867`).
  - Integrated yield vs `c/m`: `c=0.02` (`c/m=0.08`) -> `n_pairs_1D = 0.000084` (`n_3D = 1.40e-6`); `c=0.25` (`c/m=1.00`) -> `0.004574` (`1.31e-4`); `c=0.80` (`c/m=3.20`) -> `0.020590` (`4.59e-4`).
- Prediction verdict: Confirmed. Even when `c ~ 3.2 m` (Hubble scale faster than Compton scale), integrated Bogoliubov creation per place is `~ 0.021` (1D) / `4.6e-4` (3D); for cosmological slow expansion `c << m`, creation per Compton volume is negligible.
