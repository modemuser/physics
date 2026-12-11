# O6 The ladder amplified: lab notes

Prediction before run:
- Using PDG masses from `sims/run1884/pdg/*.json` and `P7` copy-ordering counts:
- Equal-step counts across copies `(1, 2, 3)` (`F`, `height`, `R1..R5`) cannot beat `55%` max relative error under `exp(c * x)`.
- Omitting copy 2 (subset `(1, 3, 4)`, step ratio `2:1`) reproduces run 1913's `~5%` (`0.048` `ln m` RMS) charged-lepton baseline (`n_bit = [6, 12, 15]` on `e|0,0` has the same `2:1` step ratio).
- No single `c` fits both quarks and leptons, and cross-kind `c` ratios are not forced cleanly by simple machine integers.

Observed output (`run.py`, exit 0):
- PDG log-spacing ratios `ln(m3/m2)/ln(m2/m1)`: leptons `0.52938`, up quarks `0.76967`, down quarks `1.27615`.
- Strict copies `(1, 2, 3)` (`exp`): best max relative error is `55.62%` (`rms_ln = 0.5914`, `c = -4.0770` on `F`).
- Subset `(1, 3, 4)`: `e^c` `F` `cosh2` gives `rms_ln = 0.0472`, `max_rel = 5.62%` (`c = +1.3550`); `e` `n_bit`/`sum_g2`/`abs1` (`[6, 12, 15]`) and `F` (`[6, 4, 3]`) under `exp` both give `rms_ln = 0.0483`, `max_rel = 5.59%` (`c = +0.9035` / `-2.7106`), matching run 1913's `0.048` baseline without beating it or entering PDG errors (`1e-8`, `5e-5`).
- Cross-kind `exp(c * F)` on `(1, 3, 4)`: `u_LH` fails at `54.72%` (`c_u / c_e = 1.3580`) and `d_LH` fails at `67.89%` (`c_d / c_e = 0.7946`); on `(1, 2, 3)`: `u_LH` fails at `35.16%` (`1.3844`) and `d_LH` fails at `20.31%` (`0.8330`).
