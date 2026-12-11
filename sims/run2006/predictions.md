# Run 2006 Predictions: Do the exact mirror factors kappa go down to E1?

Written before writing or running `sims/run2006/run.py`.

## Searched first
- `.venv/bin/python scripts/registry.py find mirror kappa pocket` (43 records; key: `CRY-1759`, `CRY-1766`, `CRY-681`).
- `.venv/bin/python scripts/registry.py find Coxeter polynomial cyclotomic return` (key: `CRY-1753`, `CRY-1752`).
- `.venv/bin/python scripts/seen.py mirror kappa` and `.venv/bin/python scripts/seen.py Coxeter E1 E2 E3`.
- Inspected `SPINE-INDEX.md` (`HL-47: The turn above E8`, key `turn-above-e8`) and `registry/headlines.json`, plus `sims/run1997/run.py`, `sims/run2004/run.py`, `src/python/physics/spacetime.py`.

## Predictions

### 1. Coxeter polynomials of `E_1..E_15` and returns `N <= 39`
Using `edges = [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)] + [(j,j+1) for j>=8]` and prefix `1..k`:
- `E_1 = {1} = A_1`: `charpoly = Phi_2` (`h = 2`). Predict `Phi_2 | charpoly(c_N)` for all odd `N = 1, 3, 5, ..., 39` and for NO even `N >= 4`.
- `E_2 = {1, 2} = A_1 x A_1` (disconnected prefix): `charpoly = Phi_2^2`. Predict `Phi_2^2` divides `charpoly(c_N)` ONLY at `N = 2`, never for `3 <= N <= 39`.
- Connected `A_2 = {1, 3}`: `charpoly = Phi_3` (`h = 3`). Predict `Phi_3 | charpoly(c_N)` at `N = 3, 6, 9, 12, ..., 39` (`N = 0 mod 3`), NOT at `N = 2 + 3j` (`5, 8, 11, ...`).
- `E_3 = {1, 2, 3} = A_2 x A_1`: `charpoly = Phi_2 Phi_3` (`h = 6`). Predict `Phi_2 Phi_3 | charpoly(c_N)` at `N = 3 + 6j = 3, 9, 15, 21, 27, 33, 39`.
- `E_4 = A_4`: `Phi_5` (`h = 5`) at `N = 4 + 5j = 9, 14, 19, 24, 29, 34, 39`.
- `E_5 = D_5`: `Phi_2 Phi_8` (`h = 8`); `Phi_8` at `N = 5 + 8j = 13, 21, 29, 37` (where `Phi_2` also divides).
- `E_6`: `Phi_3 Phi_{12}` (`h = 12`); `Phi_{12}` at `N = 6 + 12j = 18, 30` (where `Phi_3` also divides).
- `E_7`: `Phi_2 Phi_{18}` (`h = 18`); `Phi_{18}` at `N = 7 + 18j = 25` (where `Phi_2` also divides).
- `E_8`: `Phi_{30}` (`h = 30`); `Phi_{30}` at `N = 8 + 30j = 38`.
- `E_9`: `Phi_1^2 Phi_2 Phi_3 Phi_5`. `E_{10}`: Lehmer's irreducible degree-10 Salem polynomial (no cyclotomic factors). `E_{11}..E_{15}`: one Salem factor times the cyclotomic factors matching the residue rules above (`Phi_2` at `11, 13, 15`; `Phi_3` at `12, 15`; `Phi_8` at `13`; `Phi_5` at `14`).
- Open/uncertain: whether any unexpected cyclotomic factor (e.g. `Phi_4`, `Phi_6`, or higher multiplicity of `Phi_2`/`Phi_3`) appears at `N = 10..39`.

### 2. Low-storey pockets (`k = 1, 2, 3, 4`) and repeated returns (`N = k + j*h <= 39`)
- **`E_1 = {1}` (`h = 2`, `N = 3, 5, 7, 9, 11, 13, 15, ...`):** Predict the `(u, 0, w)` cut on node `k + 1 = 2` **BREAKS**. Node 2 connects only to node 4, not node 1. Instead, `ker Phi_2(c_N)` for odd `N >= 5` vanishes on `{1, 3, 4}` (zero on `E_1 = {1}` itself!) and lives on `{2} + {5..N}` (`A_1 + A_{N-4}`), while at `N = 3` it lives on `{2}` alone. So `G_1` restricted to `{1}` is `0` (singular, no `kappa` on `{1}`). However, if `A_1` is taken on node `{2}` (zero node `4`, chain `A_{N-4}`), `|p|^2 / |v_2|^2 = (N - 1)/2 = 1 + j'` for `N = 3 + 2j'` (`j' = 1, 2, ...`, giving `2, 3, 4, 5, 6` for `N = 5, 7, 9, 11, 13`).
- **`E_2 = {1, 2} = A_1 x A_1` vs connected `A_2 = {1, 3}`:**
  - `{1, 2}` has no return for `3 <= N <= 39` (no `Phi_2^2`, and at even `N >= 4` not even `Phi_2`).
  - Connected `A_2 = {1, 3}` (`h = 3`): returns at `N = 6, 9, 12, 15, 18, ...` (`N = 3 + 3j'`, NOT `2 + 3j`). Because `lambda = +-1` is not an eigenvalue of `A_1 = {2}`, `ker Phi_3(c_N)` vanishes on BOTH node `2` and node `4`, giving `(u on {1,3}, 0 on {2,4}, w on {5..N})` with `A_2 + A_{3j'-1}`. Predict `kappa = 1 + j'` (`2, 3, 4, 5, 6` at `N = 6, 9, 12, 15, 18`).
- **`E_3 = {1, 2, 3} = A_2 x A_1`:**
  - Full `E_3` (`Phi_2 Phi_3`, `h = 6`) at `N = 3 + 6j = 9, 15, 21, 27, 33, 39`: node `k + 1 = 4` IS the hub, so the `(u, 0, w)` cut on node 4 **HOLDS**! Predict `kappa = 1 + 2j` on `Phi_3` (dim 2) and `1 + 3j` on `Phi_2` (dim 1), matching `1 + j * h * u_end(m)^2 / (2 sin^2(pi m / h))` (`3, 4` at `N=9`; `5, 7` at `N=15`; `7, 10` at `N=21`).
  - `Phi_3` alone at `N = 6, 9, 12, 15, 18`: vanishes on `{2, 4}`, so `(u, 0, w)` holds on node 4 (and node 2), giving `kappa = 1 + j'` (`N = 3 + 3j'`).
  - `Phi_2` alone at `N = 5, 7, 9, 11, 13`: vanishes on `{1, 3, 4}`, so `(u, 0, w)` holds on node 4 (and `Rk` on `{1, 2, 3}` has rank 1, supported on node 2), giving `kappa = (N - 1)/2 = 1 + j'` (`N = 3 + 2j'`).
- **`E_4`..`E_8` (`k = 4..8`) and repeated returns `N = k + j*h <= 39`:**
  - Predict `(u, 0, w)` cut on node `k + 1` holds for all `(k, j)` with `4 <= k <= 8` and `N = k + j*h <= 39` (in both `standard` and `bipartite` reflection orders).
  - Predict `kappa_m(j) = 1 + j * h * u_end(m)^2 / (2 sin^2(pi m / h)) = 1 + j * (kappa_m(1) - 1)` holds **EXACTLY** for every `j = 1, 2, ...` (`E_4` up to `j = 7` at `N = 39`; `E_5` up to `j = 4` at `N = 37`; `E_6` up to `j = 2` at `N = 30`). Also for `E_5` (`Phi_2` at odd `N >= 5`), `E_6` (`Phi_3` at `N >= 6`, `3|N`), `E_7` (`Phi_2` at odd `N >= 7`), predict `kappa` is `1 + j' * 2 * u_k(m)^2 / (2 sin^2(pi m / 2))` where `j' = (N - k)/h_sub` when `N >= k + h_sub`? Wait: for `E_5` at `N = 7` (`j' = 1`, `N = 5 + 2`), `kappa = 3/2 = 1 + 1/2`; for `E_7` at `N = 9` (`N = 7 + 2`), `kappa = 4/3 = 1 + 1/3`. I predict this holds too!
  - All `sqrt(5)` expressions will be written in `phi` (`phi^2 = phi + 1`, `sqrt(5) = 2*phi - 1`).
