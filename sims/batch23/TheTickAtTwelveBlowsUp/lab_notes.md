# Lab Notes — B2: TheTickAtTwelveBlowsUp

- Search before compute: `.venv/bin/python scripts/registry.py find E12 norm quotient` and `seen.py E12 norm quotient`.
- Question & prediction: Analyze `cartanMat 12` (`T12`) and Batch 22 R3's split `E12 = E8 + L_4` (`T_1..T_4`): exact bilinear form preserved, blowup mechanism, and whether any quotient/subspace on the 4 null link directions `n_1..n_4` admits a positive-definite invariant walk norm.
- Implementation: [run.py](file://<local-path>).
- Observed output ([out.txt](file://<local-path>)):
  - `cartanMat 12`: `det = -3`, signature `(11, 1)` (`neg_eig = -0.013481`). `T12` preserves `G12` (`err = 0`), has Perron boost pair `rho_12 = 1.26123096, 1/rho_12 = 0.79287619`, plus `10` unit-circle eigenvalues.
  - Exact 10D `G12`-orthogonal complement `W_10` of the 2D hyperbolic plane `span(v_+, v_-)`: `min_eig(G12|_W10) = 0.161930 > 0` (strictly positive definite!), and Cholesky-whitened `T12|_W10` is an exact `10×10` orthogonal walk (`unitarity_err = 9.60e-15`).
  - On Batch 22's split `G_split = diag(C8, 1 - J_4)` (`sig = (11, 1)`): all 4 null links `n_1..n_4` have non-zero overlap `[0.2829, 0.2405, 0.5233, 0.5233]` (`T1*T2`, `max|lam| = 1.383637`) and `[0.4232, 0.4004, 0.3717, 0.3355]` (`T1..T4`, `max|lam| = 2.530338`) with the unstable Perron mode, and under `T_1^k`, `n_2..n_4` blow up polynomially (`11.0 -> 26.57 -> 74.3` at `k=60`). Only `2D` transverse link differences like `n_2 - n_3` sit inside the fixed subspace of single `T_1`, still broken by `T_2..T_4`.
- Prediction verdict: Exact match.
