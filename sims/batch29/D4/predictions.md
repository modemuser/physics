# D4 Predictions — Mixing (exact 3 x 3 unitary mismatch U_u^dagger U_d)

Before running `D4/run.py`:
1. Whenever a candidate mass matrix gives `M_u` and `M_d` diagonal in the same place basis `{1, 2, 3}` (such as `B9` link-count scaling `(72,216,432; 32,96,192; 8,24,48)` or uniform diagonal perturbations), `U_u^† U_d` is the `3×3` identity `I_3` (or permutation if reordered).
2. When `M_u` is off-diagonal antisymmetric (`CRY-1626` + lifted diagonal/mirror perturbation giving 3 distinct values) while `M_d` is diagonal (`h_{4X} I_3` + diagonal `M_d` splitting, `CRY-1629`), `U_u` is the singular-vector unitary rotating from the `{1,2,3}` basis into the zero-axis `(a, b, c)/r` and its orthogonal plane, producing non-trivial large mixing angles (`U_u^† U_d` neither identity nor a permutation)! We will compute the exact `3×3` `U_u^† U_d` explicitly for every rank-3 non-degenerate `(M_u, M_d)` pair from `D1`/`D3`.
