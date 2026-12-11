# Lab Notes — R3 `TheTickAtTwelve`

- **Searched first:** `registry.py find "lifted" "turn"` -> `CRY-1022` (`sims/run1842/run.py`), `sims/batch9/lib_batch9.py`.
- **Tested:** Constructed exact `12x12` integer matrices `T_1..T_4`, `K`, and `(K T_1)^4 = T_1 T_2 T_3 T_4` on `E12 = E8 + L`; checked Gram preservation (`G = diag(C8, 1-J_4)`), `L`-invariance, Euclidean `l^2` amplitude norm growth across `k = 1..60`, Jordan structure of `T_1^30`, and eigenvalue moduli of `T_1`, `T_1 T_2`, and `T_1 T_2 T_3 T_4`.
- **Predicted BEFORE running:**
  - `T_j` preserves indefinite Gram `G` (`sig(1, 3)` on `L`), NOT Euclidean `l^2` (`||T_1^k v||_2` grows unboundedly, linearly for `T_1`, exponentially for `T_1 T_2` and `T_1 T_2 T_3 T_4`).
  - Therefore `T_j` (even with `R1` hands added) does NOT give an `l^2`-unitary quantum walk, does NOT keep `L` invariant (no induced 1-link step on `L` alone), and lacks real-energy mass shells.
