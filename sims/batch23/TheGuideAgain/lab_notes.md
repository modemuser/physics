# Lab Notes — S3: TheGuideAgain

**Marked explicitly: AS A GUIDE ONLY — NOT A PREDICTION. Observational numbers referenced only from memory (`CRY-1410`, Planck-scale Lambda-CDM guide `Om_m0 = 0.315, Om_L0 = 0.685, q0 ~ -0.53`, `(dH/dtau)/H^2 ~ -0.47`).**

- Question & prediction: Outside Batch 22's regular one-parameter family `L = (2*omega)^p`, test (1) integer-rounded discrete BCC volume `n_p^3 ~ (2*omega)^(3p)`, and (2) a two-component mixture of diluting matter (`rho_m ~ a^-3`) plus empty-space vacuum (`Lambda`). Prediction: integer rounding only discretizes the same `+1/2` `(dH/dtau)/H^2` curve into plateaus; obtaining a `q > 0 -> q < 0` transition requires two independent scaling components (`rho_m / a^3` + vacuum).
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - Discrete BCC (`S=32, p=2`): `125` integer jumps over `t in [-250, 250]`, continuum `(dH/dtau)/H^2 = +0.5000` everywhere (`q = -1.5`, never decelerates).
  - Two-component mixture (`Om_m0 = 0.315, Om_L0 = 0.685` from memory): `(dH/dtau)/H^2` stays negative (`-1.4744 -> -0.9717 -> -0.4725 -> -0.1799`) while deceleration `q = -(1 + (dH/dtau)/H^2)` smoothly changes sign from `+0.4744` (`a=0.20`, decelerating) through `0` (`a ~ 0.63`) to `-0.5275` (`a=1.0`, accelerating).
- Prediction verdict: Confirmed — Note also an important definitional point from Batch 22: in standard Lambda-CDM `dH/dtau < 0` always (`-0.47 H^2`, never `+0.5 H^2`), so accelerating expansion means `q = -(1 + H_dot/H^2) < 0` rather than `H_dot > 0`.
