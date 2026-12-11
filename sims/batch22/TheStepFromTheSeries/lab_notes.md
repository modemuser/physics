# Lab Notes — R6 `TheStepFromTheSeries`

- **Searched first:** `registry.py find "lifted" "turn"` (`CRY-1022`), `seen.py "anomaly" "three"`, `sims/batch9/lib_batch9.py`.
- **Tested:** Exact eigenvalue spectra and Jordan powers of `E8` Coxeter element `W`, `E9` affine `T_9`, `E12` generators (`T_1`, `T_1 T_2`, `T_1 T_2 T_3 T_4`, outward Coxeter `C_12`), contrasted against the unitary `4x4` Dirac walk `U_walk(p, m)`.
- **Predicted BEFORE running:**
  - `E8` (`W`): pure rotation (`|lam| = 1`).
  - `E9` (`T_9`): parabolic Jordan shear (`(T_9^30 - I)^2 = 0`, all `|lam| = 1`).
  - `E12` (`T_1 T_2`, `T_1..T_4`, `C_12`): real hyperbolic boost eigenvalues `|lam| > 1` (`det = +1` or `-1` hyperbolic isometries of indefinite `C_12`).
  - Conversely, `U_walk(p, m)` has EVERY eigenvalue strictly on `|lam| = 1`; its "translation" is spatial shift `e^{i p . x}`, NOT E12's non-unitary hyperbolic boost.
