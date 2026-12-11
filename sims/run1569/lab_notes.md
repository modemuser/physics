# Run 1569 (Wave 20A) Lab Notes: First Bott Return (`256D` `SO(256)` `E_{16}, E_{17}`) and `64D` `E_{11}/E_{12}` Dirac Operators

**Date:** 2026-11-28
**Wave:** 20A
**Standing:** Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1543/run.py`, `sims/run1556/run.py`, `sims/run1558/run.py`, `sims/run1561/script.py`, `sims/run1565/run.py`). All physics labels (`spinor`, `Clifford`, `Bott periodicity`, `Dirac`, `Weyl`, `nodal`, `matter`, `gap`) are **shape, not a result**. No comparisons with experimental measurements. Zero long dashes.

## Searched First (carried from coordinator)
- `python3 scripts/registry.py find SO256 256D E16 conductor 11 17 Jacobi triple product` -> `0` records; `seen.py` -> `0` lines.
- `python3 scripts/registry.py find hyperplane reflection factorization irreducible length 13 sign_pair odd Salem` -> hits `CRY-341`, `CRY-361`, `CRY-365` (`0` lines in `seen.py`).

## What Is Put In
1. From `tower/e8.py` and `sims/run1512/run.py`: the `E_8` Cartan matrix, Bourbaki node order, `240` roots, and `16D` Basis-B spinor generators `hatT_1..hatT_9`, lifted to `32D` `T_1..T_{10}` and `Z_{32}` as in `sims/run1556/run.py` and `sims/run1558/run.py`.
2. **Part 1 (`256D` `SO(256)` First Bott Return for `E_{16}`, `E_{17}`, and `E_{18}`):**
   - Tensor `3` extra real Pauli factors `(I_2, X, Z, J_2)` onto `32D` to build `16` explicit `256 x 256` real skew-symmetric signed-permutation generators `T_1..T_{16}` in `so(256)` (`8` Pauli factors, `H_{16}^+ = 2^{1+16}_+`), plus `T_{17} = T_2 T_5 T_7 T_9 T_{11} T_{13} T_{15}`.
   - Verify all `16` braid edges and `120` commuting non-edges of `E_{17}` (and `E_{16}`) on `T_k` and `U_k = (I_{256} + T_k)/sqrt(2) in SO(256)` using signed-permutation and sparse `256 x 256` integer arithmetic.
   - Enumerate all `65,536` cosets of `H_{16}^+`, compute `q_{16}` counts, `Arf(E_{16})`, `FS`, `<M_1..M_{16}>` and `<M_1..M_{17}>` orbits on `F_2^{16}`, exact `F_2` orders of `M_{W16}` and `M_{W17}`, exact matrices `U_{W16}^{99}` and `U_{W17}^{254}`, and exact multiplicative orders in `SO(256)` (sequential and bipartite).
   - Verify the `256D` `E_{18}` obstruction (`Comm_{M_{256}(R)}(T_1..T_{16}) = R * I_{256}`, `Comm_{so(256)}(T_1..T_{16}) = 0`) and construct explicit `512 x 512` signed-permutation generators `T_1..T_{18}` in `so(512)` verifying all `17` edges and `136` non-edges of `E_{18}`.
3. **Part 2 (`64D` `E_{11}` (`SO(64)`) and `E_{12}` (`SU(64)`) Dirac Operators & Matter Perturbations):**
   - Using exact `64D` generators from `sims/run1561/script.py`, construct:
     * Lifted `E_6 x A_3` (`{8,9,10}`) and `D_5 x A_4` (`{7,8,9,10}`) in `SO(64)` and `SU(64)`.
     * New `E_{11}` (`SO(64)`): `E_6 x A_4` (`{8,9,10,11}`, deleting node `7`) and `D_5 x A_5` (`{7,8,9,10,11}`, deleting node `6`).
     * New `E_{12}` (`SU(64)`): `E_6 x A_5` (`{8,9,10,11,12}`, deleting node `7`) and `E_7 x A_4` (`{9,10,11,12}`, deleting node `8`).
   - Compute exact commutants over the `4,096`-Pauli basis of `M_{64}`, exact positive-root pair anticommutation / triple cancellation identities, exact `D(k)^2` dispersion, exact zero-locus / Dirac-cone Hessians in `[0, 2*pi)^n`, and perturbation spectra / continuous global minimum gaps across all `64` positive `E_8` matter roots (`r[5]` odd).

## Predictions (stated before running code)
- **P1a (`E_{16}` and `E_{17}` in `SO(256)`):** `T_1..T_{16}` generate `H_{16}^+ = 2^{1+16}_+` (`65,536` cosets: `32,896` with `q_{16} = 0`, `32,640` with `q_{16} = 1` spanning `so(256)`), `Arf(E_{16}) = 0`, `FS = +1`. `T_{17} = T_2 T_5 T_7 T_9 T_{11} T_{13} T_{15}` equals `a_8` (`q_{16}(a_8) = 1`, `q_{17}(r_{17}) = 0`), and `U_1..U_{17}` satisfy all `16` braid edges and `120` commuting non-edges of `E_{17}` in `SO(256)`.
- **P1b (`O^+(16, 2)` orbits):** `<M_1..M_{16}>` generates all of `O^+(16, 2)` with orbits `{1, 32895, 32640}` on `F_2^{16}`, and `<M_1..M_{17}>` preserves those exact orbits (does not widen to `Sp(16, 2)`).
- **P1c (`SO(256)` orders of `U_{W16}` and `U_{W17}`):** Since `ord_{F_2^{16}}(M_{W16}) = 99` and `ker(M_{W16} - I_{16}) = 0`, `U_{W16}^{99}` must be `+I_{256}` or `-I_{256}`; we predict `U_{W16}^{99} = -I_{256}` and `ord_{SO(256)}(U_{W16}) = 198` (sequential and bipartite), by analogy with `E_8` (`U_{W8}^{15} = -I_{16}`). For `E_{17}`, `ord_{F_2^{16}}(M_{W17}) = 254` (`ord_{F_2^{17}} = 508`) with `(x+1)^2` in its `F_2` charpoly; we predict `ord_{SO(256)}(U_{W17}) = 508` (`U_{W17}^{254} = -I_{256}` or `+-P(v)` with `q_{16}(v) = 0`).
- **P1d (`E_{18}` obstruction in `256D` vs `512D`):** `Comm_{M_{256}(R)}(T_1..T_{16}) = span(I_{256})` (`dim = 1`, `Comm_{so(256)} = 0`), strictly obstructing `E_{18}` in `SO(256)` and `GL(256, R)`. In `512D`, `T_1..T_{18}` embed cleanly in `so(512)` with all `17` edges and `136` non-edges verified.
- **P2a (`64D` commutants):** Lifted `E_6 x A_3` and `D_5 x A_4` have `dim = 8`; `E_6 x A_4` (`SO(64)`) has `dim = 4` (`M_2(Q)`, `(skew, sym) = (1, 3)`); `D_5 x A_5` (`SO(64)`) has `dim = 4` (`(skew, sym) = (2, 2)`, commutative); `E_6 x A_5` (`SU(64)`) has complex `dim = 2` (`span(I, T_8 T_{10} T_{12})`, commutative); `E_7 x A_4` (`SU(64)`) has complex `dim = 2` (`span(I, T_2 T_5 T_7)`, commutative).
- **P2b (`D(k)^2` scalar cancellation in `4D` and `5D`):** By the telescoping sign identity `T_{[a..b]} = T_b ... T_a` on `A_n`, every 4-index triple `(P_1, P_2, P_3)` equals `(AC, -AC, AC)`, cancelling identically in `D(k)^2`. Hence `D(k)^2 = (sum_{r in A_n^+} sin^2(k.r)) * I_{64}` holds identically (zero non-scalar quartic term!) on ALL four new sub-diagrams (`E_6 x A_4`, `D_5 x A_5`, `E_6 x A_5`, `E_7 x A_4`), with `2^n` isolated Dirac cones at `{0, pi}^n` (`16` in `4D`, `32` in `5D`, isometric `v_F = sqrt(5)` for `A_4` and `sqrt(6)` for `A_5`).
- **P2c (`64` positive `E_8` matter roots):**
  - `E_6 x A_4` and `E_6 x A_5`: `4` classes of `16` (`CCCC`/`CCCCC` nodal hypersurfaces `f(k) = m^2`; `AACC`/`AACCC` and `ACCC`/`ACCCC` strictly gapped; `CACC`/`CACCC` strictly gapped or Weyl, to be determined by exact formula).
  - `E_7 x A_4`: `2` classes of `32` (`CCCC` nodal hypersurfaces and `ACCC` strictly gapped!).
  - `D_5 x A_4` (`32D`/`64D`) and `D_5 x A_5` (`64D`): because `(r, alpha_7)` and `(r, alpha_9)` are always opposite for `E_8` matter roots, no `CCCC` class exists; the `64` roots split into `4` classes of `16` (`ACCC`, `AACC`, `CACC`, `CAAC` plus trailing `C`), predicted strictly gapped (to be verified analytically and numerically!).

## Results (`computed`, `290.501s` total; Part 1 in `25.935s`)

### Part 1: First Bott Return in `256D` `SO(256)` (`E_{16}, E_{17}`) and `E_{18}` Obstruction (`P1a, P1b, P1d` confirmed; `P1c` sub-prediction failed)
1. **Explicit `E_{16}` and `E_{17}` in `so(256)` / `SO(256)` (`P1a` confirmed):**
   - `T_1..T_{16}` (`8` Pauli tensor factors) and `T_{17} = T_2 T_5 T_7 T_9 T_{11} T_{13} T_{15}` are all real skew-symmetric `256 x 256` signed permutations (`T_k^2 = -I_{256}`), and `S_k = I_{256} + T_k` (`U_k = S_k/sqrt(2) in SO(256)`) satisfy all `16` braid edges and `120` commuting non-edges of `E_{17}` (and `E_{16}`).
   - `H_{16}^+ = 2^{1+16}_+` (`order = 131,072`, `65,536` cosets) has `32,896` `q_{16} = 0` symmetric cosets (`32,895` nonzero) and `32,640` `q_{16} = 1` skew-symmetric cosets (`32,640 = dim so(256)`), with `Arf(E_{16}) = 0` and `FS = +1`.
   - `T_{17}` lies inside `H_{16}^+` at `a_8 = e_2 + e_5 + e_7 + e_9 + e_{11} + e_{13} + e_{15}` with `q_{16}(a_8) = 1` (hence `q_{17}(r_{17}) = 0`).
2. **`O^+(16, 2)` orbits and `F_2` Coxeter orders (`P1b` confirmed):**
   - Both `<M_1..M_{16}>` and `<M_1..M_{17}>` act on `F_2^{16}` with exact orbits `{1, 32895, 32640}` (`O^+(16, 2)`).
   - `ord_{F_2^{16}}(M_{W16}) = 99` (`ker(M_{W16} - I_{16}) = 0`), `ord_{F_2^{16}}(M_{W17}) = 254` (`ker(M_{W17} - I_{16})` dim `1`), and `ord_{F_2^{17}}(M_{W17}) = 508`.
3. **Exact `SO(256)` orders of `U_{W16}` and `U_{W17}` (`P1c` sub-prediction FAILED):**
   - **Sequential and bipartite `U_{W16}`:** `U_{W16}^{99} = +I_{256}` (`m_Ud = 1`), giving **`ord_{SO(256)}(U_{W16}) = 99`** (NOT `198` as predicted).
   - **Sequential and bipartite `U_{W17}`:** `U_{W17}^{254} = +I_{256}` (`m_Ud = 1`), giving **`ord_{SO(256)}(U_{W17}) = 254`** (NOT `508` as predicted).
4. **`E_{18}` obstruction in `SO(256)` vs `SO(512)` realization (`P1d` confirmed):**
   - All `65,535` nonzero `x in F_2^{16}` anticommute with at least one `T_k` (`k=1..16`), and the `65,536` cosets `P(x)` form an orthogonal basis of `M_{256}(R)`. Thus `Comm_{M_{256}(R)}(T_1..T_{16}) = span(I_{256})` (`dim = 1`, `Comm_{so(256)} = 0`), obstructing `E_{18}` in `SO(256)`, `GL(256, R)`, and `GL(256, C)`.
   - `det(C_{18}) = -9`, `Arf(E_{18}) = 0` (`FS = +1`), and explicit `512 x 512` real skew signed permutations `T_1..T_{18}` satisfy all `17` edges and `136` non-edges of `E_{18}` in `so(512)`.

### Part 2: `64D` `E_{11}` (`SO(64)`) and `E_{12}` (`SU(64)`) Dirac Operators & `64` Matter Roots (`P2a, P2b` confirmed; `P2c` partially surprised; `shape, not a result`)
1. **Exact commutants (`P2a` confirmed):**
   - `SO64_E6xA3_lifted`: `dim = 8`, `(skew, sym) = (2, 6)`, non-commutative.
   - `SO64_D5xA4_lifted`: `dim = 8`, `(skew, sym) = (2, 6)`, non-commutative.
   - `SO64_E6xA4_new` (`{8..11}`): `dim = 4`, `(skew, sym) = (1, 3)`, non-commutative (`M_2(Q)`).
   - `SO64_D5xA5_new` (`{7..11}`): `dim = 4`, `(skew, sym) = (2, 2)`, **commutative** (`C + C`).
   - `SU64_E6xA5_new` (`{8..12}`): `dim_C = 2`, **commutative** (`span(I_{64}, T_8 T_{10} T_{12})`).
   - `SU64_E7xA4_new` (`{9..12}`): `dim_C = 2`, **commutative** (`span(I_{64}, T_2 T_5 T_7)`).
2. **Exact `D(k)^2` scalar dispersion and Dirac cones (`P2b` confirmed):**
   - Across ALL `6` sub-diagrams, every 4-index orthogonal pair triple (`1` in `A_3`, `5` in `A_4`, `15` in `A_5`) satisfies `P_1 = -P_2 = +P_3` and cancels identically.
   - Thus `D(k)^2 = (sum_{r in A_n^+} sin^2(k.r)) * I_{64}` holds identically (`max err <= 1.78e-15` vs `64 x 64` Jacobi / Hermitian Jacobi), with zero non-scalar quartic term!
   - In `[0, 2*pi)^n`, `D(k)^2` has `2^n` isolated isotropic Dirac cones at `{0, pi}^n` (`8` in `A_3`, `16` in `A_4`, `32` in `A_5`), with `G * C_{A_n} = (n + 1) I_n` (`v_F = sqrt(4) = 2`, `sqrt(5)`, `sqrt(6)`).
3. **`64` positive `E_8` matter roots (`P2c` exact classification, universal gap law, and exact `L : R` nodal manifolds):**
   - **Class splitting:**
     * `E_6 x A_3`: `4 x 16` (`CCC` nodal, `CAC` `0D` Weyl, `AAC/ACC` gapped).
     * `E_6 x A_4`: `4 x 16` (`CCCC` `3D` nodal hypersurface, `CACC` `1D` nodal loop, `AACC/ACCC` gapped).
     * `D_5 x A_4`: `4 x 16` (`CCAC` `1D` nodal loop, `AACC/ACCC/CAAC` gapped).
     * `D_5 x A_5`: `4 x 16` (`CCACC` `2D` nodal surface, `AACCC/ACCCC/CAACC` gapped).
     * `E_6 x A_5`: `4 x 16` (`CCCCC` `4D` nodal hypersurface, `CACCC` `2D` nodal surface, `AACCC/ACCCC` gapped).
     * `E_7 x A_4`: `2 x 32` (`CCCC` `3D` nodal hypersurface, `ACCC` gapped).
   - **Strictly gapped classes (`m in {0.05, 0.1, 0.2, 0.5}`):** All `scalar_KC_gapped` classes obey the universal dimension law `lambda_min^{(n)}(m) = m / sqrt(n + 1) + n / (2 (n + 1)^{7/2}) m^3 + O(m^5)`:
     * `3D` (`A_3`): `0.025001465030`, `0.050011724702`, `0.100093940542`, `0.251483501824`.
     * `4D` (`A_4`): `0.022361574292`, `0.044728517831`, `0.089500054141`, `0.224510236659`.
     * `5D` (`A_5`): `0.020413005206`, `0.040829555619`, `0.081687506167`, `0.204719430778`.
   - **Internal-`A` nodal classes (`L : R` exact sumset theorem, `by hand` + `computed`):** Whenever a single internal simple node splits `A_n` into `A_{L-1}` and `A_{R-1}` (`L + R = n + 1`), exact minimization over `k_p` yields `(L R - 4 sqrt(g_L g_R))^2 = (L^2 - 4 g_L)(R^2 - 4 g_R) <=> sqrt(g_L) = L/(L+R) m` and `sqrt(g_R) = R/(L+R) m`, creating `(n - 3)`-dimensional exact lattice nodal manifolds (`0D` Weyl points in `3D`, `1D` nodal loops in `4D` verified to `2.8e-17` around the circle, `2D` nodal surfaces in `5D`).

## Failed Predictions, Slips, and Limits
- **Failed sub-prediction (`P1c`):** Predicted `U_{W16}^{99} = -I_{256}` (`ord = 198`) and `U_{W17}^{254} = -I_{256}` or `+-P(v)` (`ord = 508`). Actual exact values are `U_{W16}^{99} = +I_{256}` (`ord_{SO(256)}(U_{W16}) = 99`) and `U_{W17}^{254} = +I_{256}` (`ord_{SO(256)}(U_{W17}) = 254`), both sequential and bipartite.
- **Refined expectation (`P2c`):** Expected all `4` classes of `D_5 x A_4` and `D_5 x A_5` to be gapped; instead, `CCAC` (`D_5 x A_4`) and `CCACC` (`D_5 x A_5`) have exact `(n - 3)`-dimensional lattice nodal manifolds (`1D` loop and `2D` surface) by the same `L : R` sumset identity as `CACC` (`E_6 x A_4`) and `CACCC` (`E_6 x A_5`).
- **Slips fixed:** Replaced `assert l_nodal < 1e-10` (which tripped on Jacobi roundoff `sqrt(1e-15) ~ 3e-8` at exact zero eigenvalues) with `assert l_nodal ** 2 < 1e-11`, and added `64 x 64` cyclic real-symmetric and complex-Hermitian Jacobi (`cyclic_sym_eigs`, `hermitian_eigs_cyclic`).
- **Limits:** `256 x 256` characteristic polynomials of `U_{W16}, U_{W17}` were not computed (exact orders and `U^d = +I_{256}` were proved directly); `F_2` charpolys of `M_{W16}, M_{W17}` were already computed in `run 1565`; `O(m^5)` coefficients of the universal `A_n` gap series were measured numerically, not derived analytically; no Lean formalization yet.

