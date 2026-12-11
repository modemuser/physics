# Lab Notes: Run 1556 (Wave 16C)

**Date:** 2026-11-28
**Script:** `sims/run1556/run.py`
**Clean crystal inputs:** `tower/e8.py`, `tower/stack.py`, `tower/standard_model.py`, `sims/run1512/run.py`, `sims/run1519/run.py`, `sims/run1543/run.py`, `sims/run1547/run.py`, `sims/run1550/run.py`, `sims/run1553/run.py`.

## Searched first (carried from coordinator)
1. Coordinator pre-run searches returned `0` records.
2. Builds on `CRY-319` (`Weil16.lean`), `CRY-332` (`run 1543`), `CRY-336` (`run 1546`), `CRY-339` (`run 1550`), `CRY-342` (`run 1553`).

## What is put in
1. **Part 1 (`32D` `K(E_{10})` Spinor Realization, `shape, not a result`):**
   - Lift `16 x 16` Basis B generators `hatT_1..hatT_9` (`hatT_k` for `k = 1..8`, `hatT_9 = hatT(THETA)`) to `32 x 32` real skew-symmetric orthogonal matrices on `R^{32} = R^{16} tensor R^2`:
     - `T_k = hatT_k tensor I_2` (`k = 1..8`),
     - `T_9 = hatT_9 tensor sigma_z` (`sigma_z = [[1, 0], [0, -1]]`),
     - `T_{10} = I_{16} tensor J_2` (`J_2 = [[0, -1], [1, 0]]`, real skew-symmetric `[[0,-1],[1,0]]`),
     - `U_k = (I_{32} + T_k) / sqrt(2)` (`k = 1..10`) in `SO(32)`.
   - Exact checks of all `45` pairs `(i, j)` of `T_i, T_j` and `U_i, U_j`, exact rational commutants `Comm_{M_{32}(Q)}(...)` (`E_8`, `E_9`, `E_{10}`, `E_6`, `E_6 x A_3`, `D_5`, `D_5 x A_4`), `E_{11}` `32D` Schur obstruction test (over `R` vs `C`), exact rational `U_{W10}` (sequential and bipartite) characteristic polynomial, order, and eigenvalues.
   - `3D` `A_3` (`{8, 9, 10}`) Bloch Dirac operator `D_{E6xA3}^{32D}(k) = i sum_{r in A_3^+} sin(k.r) T(r)` (`shape, not a result`), chirality decomposition under `(P_F tensor I_2, T_8 T_{10})`, dispersion bands, and nodal locus vs `CRY-332/336` (`D_5 x A_3`).
   - `4D` `A_4` (`{7, 8, 9, 10}`) Bloch Dirac operator `D_{D5xA4}^{32D}(k)` (`shape, not a result`) commuting with `D_5` (`T_1..T_5`) and `P_F tensor I_2`.
2. **Part 2 (`E_{10}` `D_5 x A_4` Levels `l = 6, 7, 8`):**
   - Exact Peterson + Freudenthal decomposition of `E_{10}` under `D_5 x A_4` (`SO(10) x SU(5)`, deleting Bourbaki node `6`, `l = v_6`) for `l = 0..8`.

## Predictions (written before running `sims/run1556/run.py`)
- **P3a-1 (`E_{10}` `SO(32)` realization):** `T_1..T_{10}` are real skew-symmetric orthogonal (`T_k^2 = -I_{32}`), satisfy all `9` edge anticommutations and `36` non-edge commutations of `E_{10}`, and `U_k = (I_{32} + T_k)/sqrt(2)` lie in `SO(32)` with `U_k^4 = -I_{32}`, `U_i U_j U_i = U_j U_i U_j`, `(U_i U_j)^3 = -I_{32}` on all `9` edges, and `U_i U_j = U_j U_i` on all `36` non-edges.
- **P3a-2 (`32D` irreducibility and `E_{11}` obstruction):** `Comm_{M_{32}(Q)}(T_1..T_{10}) = Q * I_{32}` (`dim = 1`, irreducible over `Q`, `R`, `C`). For `E_{11}` (`T_{11}` commuting with `T_1..T_9` and anticommuting/braiding with `T_{10}`), `Comm_{M_{32}(Q)}(T_1..T_9)` is `2`-dimensional (`span(I_{32}, I_{16} tensor sigma_z)`, purely symmetric, `skew_dim = 0`), so real orthogonal `E_{11}` (`T_{11}` skew-symmetric / `U_{11} in O(32)`) is strictly obstructed on `32D`, whereas over `C` (`U(32)`) `T_{11} = I_{16} tensor (i sigma_z)` may exist and then `E_{12}` is obstructed even over `C`.
- **P3a-3 (`U_{W10}` order and spectrum):** `U_{W10}` (both sequential and bipartite) has entries in `Z / 32`, `det = +1`, and INFINITE order in `SO(32)` (hyperbolic/irrational rotation angles or non-integer characteristic polynomial in `Q[x]`).
- **P3a-4 (`E_6 x A_3` and `D_5 x A_4` in `32D`):** `32D` realizes both `E_6 x A_3` (`{8, 9, 10}`) and `D_5 x A_4` (`{7, 8, 9, 10}`) cleanly. In `E_6 x A_3`, `P_F tensor I_2` and `T_8 T_{10}` commute with `D_{E6xA3}^{32D}(k)` and split it into `2 x 2` Dirac blocks (`shape, not a result`) comparable to `CRY-332/336`'s `16D` `D_5 x A_3`. In `D_5 x A_4`, `Comm_{M_{32}(Q)}(D_5, A_4)` has `dim = 2` (`span(I_{32}, P_F tensor I_2)`).
- **P3b (`D_5 x A_4` levels `l = 6, 7, 8`):** Levels `l = 6, 7, 8` complete cleanly in under `45s` total runtime, every level has `100%` pure `P_F = (-1)^l`, `DELTA10` appears at `l = 4` (`2*DELTA10` at `l = 8`), and `w_9` (`M^2 = 2`, `E_{10}` multiplicity `44`) first appears at `l = 8`.

## Results (`sims/run1556/run.py`, `15.168s`, `2026-11-28`)

### Part 1: Exact `32D` `W(E_{10})` Spinor, `E_{11}` Schur Test, `U_{W10}`, `E_6 x A_3`, and `D_5 x A_4` (`shape, not a result`)
1. **`45` pairs and `SO(32)` realization (`P3a-1` confirmed, `computed`):**
   - All `10` matrices `T_1..T_{10}` satisfy `T_k^T = -T_k`, `T_k^2 = -I_{32}`, `9` edge anticommutations `T_i T_j = -T_j T_i`, and `36` non-edge commutations `T_i T_j = T_j T_i`.
   - All `10` matrices `U_k = (I_{32} + T_k)/sqrt(2)` satisfy `U_k U_k^T = I_{32}`, `det(U_k) = 1` (`SO(32)`), `U_k^2 = T_k`, `U_k^4 = -I_{32}`, `U_i U_j U_i = U_j U_i U_j` and `(U_i U_j)^3 = -I_{32}` on all `9` edges, and `U_i U_j = U_j U_i` on all `36` non-edges.
2. **Exact `M_{32}(Q)` commutants and `E_{11}` Schur test (`P3a-2` confirmed, `computed`):**
   - `Comm(E8_T1_to_8)`: `dim = 4`, `center = 1`, `(skew, sym) = (1, 3)` (`M_2(Q)`), contains `T_10, Z_32`.
   - `Comm(E9_T1_to_9)`: `dim = 2`, `center = 2`, `(skew, sym) = (0, 2)` (`Q x Q`), spanned by `{I_32, Z_32}` (`Z_32 = I_16 tensor sigma_z`).
   - `Comm(E10_T1_to_10)` and `Comm(E10_S1_to_10)`: `dim = 1`, `center = 1`, `(skew, sym) = (0, 1)` (`Q * I_32`). `32D` is irreducible over `Q`, `R`, `C`.
   - `E_{11}` test: Because `Comm(T_1..T_9) = span(I_32, Z_32)` has `skew_dim_R = 0`, NO real skew-symmetric `T_{11}` or real orthogonal `U_{11} in O(32)` exists (`E_{11}` strictly obstructed over `R`). Over `C`, `T_{11} = i * Z_32` (`U_{11} = (I_32 + i Z_32)/sqrt(2) in SU(32) \ SO(32)`) commutes with `T_1..T_9` and anticommutes with `T_10`, after which `Comm(T_1..T_10, Z_32)` has `dim = 1`, obstructing `E_{12}` over `C`.
   - Subalgebras: `Comm(E6_T1_to_6)` has `dim = 16, center = 1, (skew, sym) = (10, 6)` (`M_4(Q)`); `Comm(E6xA3_T)` has `dim = 2, center = 2, (skew, sym) = (0, 2)`, spanned by `{I_32, T_8 T_10}`; `Comm(D5_T1_to_5)` has `dim = 32, center = 2, (skew, sym) = (20, 12)` (`M_4(Q) x M_4(Q)`); `Comm(D5xA4_T)` has `dim = 2, center = 2, (skew, sym) = (0, 2)`, spanned by `{I_32, P_F_32}`.
3. **`U_{W10}` exact order `31` (`P3a-3` REFUTED, `computed`):**
   - Across sequential `U_10..U_1`, reverse `U_1..U_10`, bipartite `U_{G10} U_{F10}`, and Basis-B sign-shifted `U_{W10}^{(B)}`, the exact rational matrix `M_int / 32` has INTEGER characteristic polynomial `(x - 1)(x^{31} - 1) = (x - 1)^2 Phi_{31}(x)` and **EXACT ORDER `31`** (`U_{W10}^{31} = +I_{32}`, no `-I_{32}` half-power), with eigenvalues `+1` (mult `2`) and `e^{2 pi i m / 31}` (`m = 1..30`, mult `1` each; real angles `0` and `2 pi j / 31`, `j = 1..15`).
4. **`E_6 x A_3` (`{8, 9, 10}`) `3D` Dirac dispersion (`P3a-4` confirmed with sharp structural twist, `computed` + `by hand`):**
   - All `6` positive `A_3` roots satisfy `T(-r) = +T(r)`, `U_{-r} = +U_r`, commute with `E_6`, `P_F tensor I_2`, and `T_8 T_10`. `H_{E6xA3}(k) = eps0(k) I_32 + D_{E6xA3}(k)` holds to `< 1e-12`.
   - Unlike `16D` `D_5 x A_3` (where `V_+` and `V_-` split and had `12` `1D` nodal lines), here ALL `4` `8D` sectors `(PF, T_8 T_10) = (+-1, +-1)` have IDENTICAL `D_{sec}(k)^2 = f(k) * I_8`, where `f(k) = 4 (cos^2 ky sin^2 kz + cos^2 kx sin^2 ky + sin^2 kx cos^2 kz)` (`max_err < 1e-9` across `50` random `k`), giving `16`-fold `+-sqrt(f(k))` across `32D`.
   - `T_8 T_10 = +1` vs `-1` gives `d_{+1}(k) = (-2 cos ky sin kz, -2 cos kx sin ky, 2 sin kx cos kz)` vs `d_{-1}(k) = d_{+1}(k - (pi/2, pi/2, pi/2))` (opposite chirality cones at identical `k`). Zero locus on `16^3` grid consists of **`16` isolated `3D` Dirac cones** (`{0, pi}^3` and `{pi/2, 3pi/2}^3`, `8` in primitive FCC BZ: `Gamma`, `3 X`, `4 L`), NOT `1D` nodal lines (`W` is gapped at `E = 2`, `K` at `E = sqrt(3)`).
5. **`D_5 x A_4` (`{7, 8, 9, 10}`) `4D` Dirac dispersion (`computed` + `by hand`):**
   - All `10` positive `A_4` roots commute with `D_5` (`T_1..T_5`) and `P_F_32`. Of the `45` pairs, `30` anticommute and `15` commute, grouping into `5` triples of equal `+-T_a T_b` whose `sin(k.r_a) sin(k.r_b)` and `(k.r_a)(k.r_b)` sums cancel identically.
   - Hence `D_{D5xA4}^{32D}(k)^2 = (sum_{r in A_4^+} sin^2(k.r)) * I_32` (`32`-fold scalar for `sin` and `linear`, e.g. `5.6114624026` and `27.515` at `k4_gen1`), while `cos` (`2.7213384867` x16, `6.0557367082` x16), `exp`, and `random` split `16 + 16`.

### Part 2: `E_{10}` `D_5 x A_4` (`SO(10) x SU(5)`) Levels `l = 0..8` (`P3b` confirmed, `computed`)
- Schur formula: `20 * nrm10 = 5 * norm_4(p) + 4 * norm_5(q) - l^2`.
- `100%` pure `P_F = (-1)^l` across all `l = 0..8`:
  - `l=0`: `dim=30` (`distinct=30`), `PF=+1` (`23` `E_8` roots).
  - `l=1`: `dim=80` (`distinct=80`), `1*(16, 5)` (`PF=-1`, `48` `E_8` matter roots).
  - `l=2`: `dim=100` (`distinct=100`), `1*(10, 10)` (`PF=+1`, `30` `E_8` roots).
  - `l=3`: `dim=160` (`distinct=160`), `1*(16, 10)` (`PF=-1`, `16` `E_8` matter roots).
  - `l=4`: `dim=270` (`distinct=235`), `1*(45, 5) + 1*(1, 45)` (`PF=+1`, `3` `E_8` roots; `DELTA10` `mult=8` on `5` vecs).
  - `l=5`: `dim=528` (`distinct=416`), `1*(144, 1) + 1*(16, 24)` (`PF=-1`, `DELTA10` `mult=8` on `16` vecs).
  - `l=6`: `dim=1100` (`distinct=750`), `1*(120, 5) + 1*(10, 45) + 1*(10, 5)[nrm=0]` (`PF=+1`, `DELTA10` `mult=8` on `50` vecs).
  - `l=7`: `dim=2480` (`distinct=1360`), `1*(144, 10) + 1*(16, 40) + 1*(16, 15) + 1*(16, 10)[nrm=0]` (`PF=-1`, `DELTA10` `mult=8` on `160` vecs).
  - `l=8`: `dim=5800` (`distinct=2395`), `8` irreps: `1*(210, 10) + 1*(45, 40) + 1*(54, 10) + 1*(45, 15) + 1*(45, 10)[nrm=0] + 1*(1, 175) + 1*(1, 40)[nrm=0] + 2*(1, 10)[nrm=-2, M^2=2]` (`PF=+1`). `w_9` (`M^2=2, L=1, f=1`) appears on `10` vectors with total `E_{10}` multiplicity `44` (`10 + 10 + 4 + 5 + 5 + 6 + 2 + 2*1 = 44`), alongside `2*DELTA10` (`mult=8, 5` vecs) and `DELTA10` (`mult=8, 420` vecs).

## Failed predictions
- **P3a-3 (`U_{W10}` infinite order):** REFUTED. Despite `W_{10}` having infinite order in `W(E_{10})` (`10D`), its `32D` `SO(32)` spinor lift `U_{W10}` has **exact finite order `31`** (`(x - 1)^2 Phi_{31}(x)`) for both sequential and bipartite orderings and Basis-B signs.
- **P3a-4 (`E_6 x A_3` dispersion shape):** Partially surprised: `E_6 x A_3` is realized cleanly, but instead of `CRY-332/336`'s `1D` nodal lines and split `V_+ / V_-`, all `4` sectors share the identical `f(k)` with **`16` isolated `3D` Dirac cones** (`8` in primitive FCC BZ).

## Slips fixed during run
1. Initial `16x16x16` grid scan called `skew_hermitian_eigs(64x64)` inside the `4096`-point loop and `compute_commutant_n` solved `1024`-var systems per product; replaced with `free_cols` O(dim) lookup and scalar-sector trace norm (`15.168s` total).
2. `factor_cyclotomic` in `run1512` skipped `d = 31` (`Phi_{31}(x)`); fixed by explicitly detecting `[1]*31` and checking `exact_order` directly in integers.
3. Fixed sign assertion `T_0 * T_1 * T_3 == +I_{32}` (since BFS conjugates `(1,1,0)` via `s_9(e_1) = -T_8 T_9`) and `cluster_eigs` `10`-digit rounding tolerance (`1e-9` instead of `1e-12`).

## Limits
- Exact integer / `Fraction` / `Q(sqrt(2))` arithmetic for all `T_1..T_{10}`, `U_1..U_{10}`, `45` pair checks, `8` `M_{32}(Q)` commutants, `U_{W10}` characteristic polynomial and order `31`, `A_3` / `A_4` root conjugation, `A_4` `5`-triple identities, and all `D_5 x A_4` `l = 0..8` irreps and multiplicities.
- Pure-Python float64 Jacobi eigenvalues (`1e-9` to `1e-12`) for `U_{W10}` cosines and generic-`k` Dirac spectra.
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.

