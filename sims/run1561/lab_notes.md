# Lab Notes: Run 1561 (Wave 18A)

## Searched first (carried from coordinator)
- `.venv/bin/python scripts/registry.py find SO64 64D Ising Virasoro antisymmetric square Lambda2 string function` -> 0 records; `seen.py` -> 0 lines.
- `.venv/bin/python scripts/registry.py find Brillouin moment Taylor slope Siegel asymptotic Salem length 19` -> 0 records; `seen.py` -> 0 lines.
- Builds on Wave 17A (`sims/run1558`, `notes/atlas-stack-web/e10-32d-clifford-o10-2-order31-and-e11-su32.md`), Wave 16C (`sims/run1556`), and `tower/e8.py`, `tower/stack.py`.

## What is put in
- Clean crystal modules only: `tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1543/run.py`, `sims/run1556/run.py`, `sims/run1558/run.py`.
- Part 1a: Direct realification of `SU(32) -> SO(64)` via `T_k = I_2 (x) T_k^(32)` (`k = 1..10`) and `T_{11} = J_2 (x) Z_{32}` (`J_2 = [[0, -1], [1, 0]]`), with `U_k = (I_{64} + T_k) / sqrt(2)`.
- Part 1b: Genuine `64D` Clifford group `H_{12}^+ = 2^{1+12}_+` (`6` Pauli tensor factors), exact `E_{12}` Arf-invariant / `so(64)` realizability test, `SU(64)` realization `H_{12}^- = 2^{1+12}_-` (`O^-(12, 2)`), `E_{13}` test in `SU(64)`, and `Sp(12, 2)` comparison.
- Part 2: Continuous `3D` Brillouin-zone optimization and local block-Hamiltonian analysis for all `4` classes (`CCC`, `CAC`, `AAC`, `ACC`, `16` roots each) of `32D` `E_6 x A_3` positive `E_8` matter perturbations `m * (i T(r))` at `m in {0.05, 0.1, 0.2, 0.5}`.
- Physics terms (`spinor`, `Clifford`, `Dirac`, `Weyl`, `chirality`, `Brillouin zone`, `matter`, `nodal`) are strictly `shape, not a result`. No comparisons with experimental measurements.

## Pre-run predictions
- **P1a (Direct realification `SU(32) -> SO(64)` for `E_{11}`):**
  - `T_1..T_{11}` are skew-symmetric in `so(64)` (`T_k^2 = -I_{64}`), and `U_k = (I_{64} + T_k)/sqrt(2)` in `SO(64)` satisfy all `10` braid edges and `45` commuting non-edges of `E_{11}`.
  - Because `U_{W11}^{(64)}` is the `64 x 64` realification of `U_{W11}^{(32)}` in `SU(32)`, it has exact order **`264 = 8 * 33`** and exact real characteristic polynomial `(x^{66} + sqrt(2) x^{33} + 1) / (x^2 + sqrt(2) x + 1)` in `Q(sqrt(2))[x]`.
  - `H_{11} = <T_1..T_{11}>` has order **`4,096`** with center `{+-I_{64}, +- (J_2 (x) I_{32})} ~= Z_4` (central product `Z_4 *_{Z_2} 2^{1+10}_+`, NOT extraspecial).
  - `Comm_{so(64)}(T_1..T_{10})` has dimension **`1`** (spanned by `J_2 (x) I_{32}`), which commutes with `T_{11} = J_2 (x) Z_{32}`, so **NO** skew `T_{12} in so(64)` (`T_{12}^2 = -I_{64}`, `{T_{12}, T_{11}} = 0`, `[T_{12}, T_1..T_{10}] = 0`) exists in this embedding.
- **P1b (Genuine `64D` Clifford `2^{1+12}_+`, `E_{12}` Arf obstruction in `SO(64)`, and `SU(64)` `O^-(12, 2)`):**
  - `H_{12}^+ = 2^{1+12}_+` on `R^{64}` has order `8,192` (`4,096` cosets: `{0}` (`1`), `2,079` nonzero symmetric `q_+ = 0`, `2,016` skew-symmetric `q_+ = 1` spanning `so(64)`), Arf invariant `0` (`+1`), and normalizer `O^+(12, 2)`.
  - **Obstruction prediction:** The `E_{12}` Cartan form mod `2` has `det(C_{12}) = -3` (odd) and **Arf invariant `1` (`-1` multiplicative)** (via the hyperbolic pair `(e_2 + e_5 + e_7 + e_9 + e_{11}, e_{12})` orthogonal to `E_{10}`, both having `q = 1`). Hence any realization of `T_1..T_{12}` (`T_k^2 = -I`) generates **`2^{1+12}_-`**, whose unique faithful complex `64D` irrep has Frobenius-Schur indicator `-1` (quaternionic, minimal real dimension `128`). Thus **NO** `T_1..T_{12}` in `so(64)` (or `GL(64, R)`) can realize `E_{12}`.
  - Instead: (i) `E_{11}` embeds inside `2^{1+12}_+` in `SO(64)` (projecting into `Stab_{O^+(12,2)}(R) = O(11, 2) ~= Sp(10, 2)`, predicting `ord(M_{W11}) = 33`); (ii) `E_{12}` embeds cleanly in **`SU(64)`** (`2^{1+12}_-`), projecting onto **`O^-(12, 2)`**; (iii) `M_{W12}` has order dividing `|O^-(12, 2)|` (expecting a `2^6 + 1 = 65` or `13`-related order, or another divisor); and (iv) `E_{13}` embeds in `SU(64)` via `T_{13} = T_2 T_5 T_7 T_9 T_{11}` (`q_- = 1`), staying inside `O^-(12, 2)` rather than widening to `Sp(12, 2)`.
- **P2a (Continuous 3D BZ minimization for `AAC` and `ACC`):**
  - Across all `m in {0.05, 0.1, 0.2, 0.5}` and all `16` roots in each class, both `AAC` and `ACC` remain **strictly gapped** everywhere in `[0, 2*pi)^3`, with global minimum `lambda_min(m)` scaling as `m / 2` as `m -> 0` (up to `O(m^2)`/`O(m^3)` lattice corrections), attained along face diagonals near the `16` Dirac points.
- **P2b (Continuous 3D BZ zero locus of `CCC` and `CAC`):**
  - `CCC` (`16` roots) has `|E| = ||d(k)| - m|`, vanishing on **`16` closed `2D` nodal surfaces** (`f(k) = m^2`).
  - `CAC` (`16` roots) splits each Dirac cone into **isolated `0D` Weyl point pairs** (`+-1` chirality) along coordinate axes at `t* = arcsin(m/2)`, rather than `1D` nodal lines or `2D` surfaces.

## Results (`computed`, `17.629s`)
1. **P1a CONFIRMED (`SU(32) -> SO(64)` direct realification for `E_{11}`):**
   - `T_1..T_{10} = I_2 (x) T_k^(32)` and `T_{11} = J_2 (x) Z_{32}` are skew-symmetric in `so(64)` (`T_k^2 = -I_{64}`), and `U_k = (I_{64} + T_k)/sqrt(2) in SO(64)` obey all `10` edges (`U_i U_j U_i = U_j U_i U_j`, `(U_i U_j)^3 = -I_{64}`) and `45` commuting non-edges of `E_{11}`.
   - `H_{11} = <T_1..T_{11}>` has exact order `4,096` with center `{+I_{64}, -I_{64}, +J_2 (x) I_{32}, -J_2 (x) I_{32}} ~= Z_4` (two squares `+I`, two `-I`; central product `Z_4 *_{Z_2} 2^{1+10}_+`).
   - Both sequential and bipartite `U_{W11}` have exact order **`264 = 8 * 33`** in `SO(64)` (`U_{W11}^{33} = -(I_{64} + J_2 (x) I_{32})/sqrt(2)`, `U_{W11}^{132} = -I_{64}`) and exact charpoly `(x^{66} + sqrt(2) x^{33} + 1)/(x^2 + sqrt(2) x + 1)` in `Q(sqrt(2))[x]`.
   - Over the exact `4,096`-element orthogonal Pauli basis `{E_a (x) P(x)}` of `M_{64}(R)`, `Comm_{M_{64}(R)}(T_1..T_{10}) = span(I_2, X, Z, J_2) (x) I_{32}` has dimension `4`, `Comm_{so(64)}(T_1..T_{10}) = span(J_2 (x) I_{32})` has dimension `1`, and `J_2 (x) I_{32}` commutes with `T_{11} = J_2 (x) Z_{32}`, so **zero** skew `T_{12} in so(64)` exists.
2. **P1b CONFIRMED for `2^{1+12}_+`, `E_{12}` Arf/FS obstruction in `SO(64)`/`GL(64, R)`, `SU(64)` `O^-(12, 2)`, and `E_{13}` (specific orders `66`, `102`, `68` measured):**
   - `H_{12}^+ = 2^{1+12}_+` on `R^{64}` (`6` tensor factors) has order `8,192`, `4,096` cosets (`1` zero, `2,079` nonzero symmetric `q_+ = 0`, `2,016` skew-symmetric `q_+ = 1` spanning `so(64)`), additive Arf `0`, `FS = +1`, and normalizer `O^+(12, 2)` of order `2^{31} * (2^6 - 1) * prod_{i=1}^4 (2^{2i} - 1) ... = 100,055,114,296,433,049,600` (wait: product `i=1..5` of `(2^{2i}-1)`).
   - **Exact `E_{12}` obstruction:** `det(C_{12}) = -3` (nondegenerate mod `2`), `Arf(E_{12}) = 1` (`-1` multiplicative) via the explicit orthogonal hyperbolic pair `(e_2 + e_5 + e_7 + e_9 + e_{11}, e_{12})`. Direct BFS of `H_{12}^- = <T_1..T_{12}>` (`8,192` elements) gives `4,032` elements with `g^2 = +I_{64}` and `4,160` with `g^2 = -I_{64}` (`2,016` `q_- = 0`, `2,080` `q_- = 1`), yielding **`FS = -1`** (quaternionic, minimal real dimension `128`), proving no `E_{12}` realization exists in `so(64)` or `GL(64, R)`.
   - Inside `H_{12}^+` (`SO(64)`), `E_{11}` embeds cleanly (stabilizing `r_{11} = J_2 (x) I_{32}`), with `ord_{O^+(12,2)}(M_{W11}) = 66 = 2 * 33` (`M_{W11}^{33} = t_{r_{11}}`, `F_2`-charpoly `(x+1)^2 (x^{10} + x^7 + x^5 + x^3 + 1)`), and the unique `E_{12}` completions (`Z (x) I_{32}` and `X (x) I_{32}`) both have `q_+ = 0` (symmetric, not in `so(64)`).
   - Genuine `E_{12}` and `E_{13}` embed in **`SU(64)`** via `T_k = I_2 (x) T_k^(32)` (`k=1..10`), `T_{11} = sigma_z (x) (i Z_{32})`, `T_{12} = sigma_x (x) (i I_{32})`, and `T_{13} = T_2 T_5 T_7 T_9 T_{11}` (`12` edges and `66` non-edges verified in exact `Q(sqrt(2), i)` arithmetic). `<M_1..M_{12}>` acts on `F_2^{12}` with orbits `{0}(1)`, `q_- = 0` nonzero `(2,015)`, `q_- = 1` `(2,080)`, generating all of **`O^-(12, 2)`** (order `103,231,467,131,240,448,000`), and `E_{13}` stays inside `O^-(12, 2)`.
   - Across sequential, reverse, and bipartite orderings: `M_{W12}` and `U_{W12}` BOTH have exact order **`102 = 2 * 3 * 17`** (`U_{W12}^{102} = +I_{64}`, `F_2` charpoly `[1,1,0,1,1,1,1,1,1,1,0,1,1]`, integer `SU(64)` charpoly **`Phi_{17}(x) Phi_{34}(x) Phi_{51}(x)`**); `M_{W13}` and `U_{W13}` BOTH have exact order **`68 = 4 * 17`** (`U_{W13}^{68} = +I_{64}`, `F_2` charpoly `[1,0,0,1,0,1,0,1,0,1,0,0,1]`, integer `SU(64)` charpoly **`Phi_{17}(x) Phi_{34}(x) Phi_{68}(x) = (x^{68} - 1)/(x^4 - 1)`**).
   - Adding `U_{Z64} = (I_{64} + i Z_{64})/sqrt(2)` (`q_+(Z_{64}) = 0`) to `O^+(12, 2)` generators widens the nonzero `F_2^{12}` orbit to all `4,095` vectors, generating **`Sp(12, 2)`** (order `208,114,637,736,580,743,168,000`).
3. **P2a & P2b CONFIRMED with exact analytical gap and topology (`32D` `E_6 x A_3`):**
   - Exact closed-form `lambda_min(k; m)` formulas verified across all `64` positive `E_8` matter roots against `32 x 32` Jacobi (`max err = 4.44e-16`):
     * `CCC` (`16` roots): `|sqrt(f(k)) - m|` (`16`-fold); vanishes on `16` closed `2D` nodal surfaces (`f(k) = m^2`).
     * `CAC` (`16` roots): `min_{chi=+-1} sqrt((|d_{chi,x}(k)| - m)^2 + d_{chi,y}(k)^2 + d_{chi,z}(k)^2)`; splits each Dirac cone into `0D` isolated Weyl point pairs (at `m = 0.2`, FHS Chern `+1` at `(0, 0, +-arcsin(0.1))` near `Gamma`, `-1` near `L_0`).
     * `AAC` (`16` roots, `C={2,3,5}, A={0,1,4}`) and `ACC` (`16` roots, `C={1,2,4}, A={0,3,5}`): `sqrt(g_A(k) + (sqrt(g_C(k)) - m)^2)`. Since `g_A(k) = 0` implies `g_C(k) = 0` everywhere on `T^3`, both are **strictly gapped everywhere** for `m != 0`.
   - Multi-start continuous `3D` optimization (`24^3` grid + Nelder-Mead + Powell) for `AAC` and `ACC` matches the exact `1D` face-diagonal minimum `min_{u in [0,1]} sqrt(8 u - 4 u^2 + m^2 - 2 m sqrt(6 u - 4 u^2)) = m/2 + (3/256) m^3 + O(m^5)` (at `6` face-diagonal rays around each of the `16` Dirac cones, `96` global minima in `[0, 2*pi)^3`):
     * `m = 0.05`: `0.025001465030` (`min/m = 0.5000293006`)
     * `m = 0.10`: `0.050011724702` (`min/m = 0.5001172470`)
     * `m = 0.20`: `0.100093940542` (`min/m = 0.5004697027`)
     * `m = 0.50`: `0.251483501824` (`min/m = 0.5029670036`)

## Failed predictions, Slips, and Limits
- **P1b sub-prediction refuted (`ord(M_{W11})` in `O^+(12, 2)` and `ord(M_{W12})` in `O^-(12, 2)`):** Predicted `ord(M_{W11}) = 33` in `O^+(12, 2)` and expected `M_{W12}` to hit `65 = 2^6 + 1` or `13`. In fact `ord_{O^+(12,2)}(M_{W11}) = 66 = 2 * 33` (because `Stab_{O^+(12,2)}(r_{11}) ~= C_2 x Sp(10, 2)` where `C_2 = <t_{r_{11}}>` and `M_{W11}^{33} = t_{r_{11}}`), while in `O^-(12, 2)` / `SU(64)` we get `ord(M_{W12}) = ord(U_{W12}) = 102 = 6 * 17` and `ord(M_{W13}) = ord(U_{W13}) = 68 = 4 * 17` (both governed by `17 = 2^4 + 1` rather than `13` or `65`).
- **Slips fixed:** (1) Initial `O^+(12, 2)` and `O^-(12, 2)` order formulas had `2^{30}` instead of `2^{31}` (missing the index-`2` transvection extension over `Omega^{+-}(12, 2)`), caught by `ord(M_{W11}) = 66`. (2) Adjusted zero-residual check in `jacobi_abs_eigs_32` (`sqrt(O(1e-15)) ~ 3e-8`). (3) Passed `reversed(cp_c8)` and `max_d = exact_ord_su64` to `factor_cyclotomic`.
- **Limits:** `3D` optimization uses pure-Python float64 Nelder-Mead + Powell cross-checked against exact analytic formulas (`max err 4.44e-16` vs `32 x 32` Jacobi) rather than interval arithmetic; no Lean formalization yet for `Arf(E_{12}) = 1`, `FS(2^{1+12}_-) = -1`, or the `AAC`/`ACC` gap proof.
