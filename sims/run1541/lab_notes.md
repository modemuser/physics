# Run 1541 Lab Notes: Spectral Dimension, Green's Functions, and Return Probabilities

## Searched first (completed by coordinator)
1. `"chirality revival E9_Phi5 256 cuts Vinberg"` -> 0 records.
2. `"E20 entry spectral dimension return probability E61"` -> 0 records.

## What is put in
1. **Clean crystal sources only**:
   - `tower/e8.py`: `CARTAN`, `ROOTS` (240 roots of `E_8`), `THETA`, `pair`, `mirror_node`.
   - `tower/stack.py`: `C9`, `C10`, `DELTA`.
   - `tower/standard_model.py`: copy labels `LAB`, `COPY` on nodes 6, 7, 8.
   - `sims/run1506/run.py`, `sims/run1512/run.py`, `sims/run1519/run.py`: exact `16D` Weil matrices `U_1..U_9`, Basis B (`V_+ / V_-`), Tensor Basis (`C^2 x C^4 x C^2`), `Q(sqrt(2))` and `Q(sqrt(2), i)` exact arithmetic.
2. **Part 1a: Lattice and graph random walks**:
   - `E_8` root lattice (`8D`, 240 steps `r in e8.ROOTS`): exact closed walk counts `N_k` for `k = 0..16` (via `W(E_8)` dominant-weight DP, cross-checked against brute-force at small `k`), return probabilities `P_k(0, 0) = N_k / 240^k`, effective spectral dimension `d_s(t) = -2 * ln(P_{2t+2} / P_{2t}) / ln((t+1)/t)`, and finite `240`-root graph `G_{240}` (`r ~ s` iff `pair(r, s) = 1`, degree 56).
   - `A_3` sublattice (`3D` FCC lattice, 12 steps, realized by `span(alpha_7, alpha_8, -theta)` in `E_8`): exact `N_k` and `P_k(0, 0)` for `k = 0..50` (`t = 1..25`), `d_s(t)`, and static Green's function `G_{A3}(0, x)` (`sum_{k=0}^{K} P_k(0, x)` plus exact 3D heat-kernel tail) tested against `C / |x|` (`shape, not a result`).
   - `E_9` stack walks: (i) level-1 Weyl shift walk `T_r: (x, f) -> (x + r, f + pair(x, r) + 1)`, (ii) symmetric `E_9` cylinder walk `(x, f) -> (x + r, f +- 1)`.
3. **Part 1b: `W(E_9)`, `W(E_{10})`, `W(E_{11})` exact Poincaré word-growth series**:
   - Exact parabolic finite-subgroup polynomial `P_{W_J}(t) = prod (1 - t^{d_i}) / (1 - t)` over all finite ADE subsets `J`.
   - Exact inclusion-exclusion over finite subsets accounting for infinite parabolic subgroups (`E_9` cusp in `E_{10}`; `E_9, E_{10}, E_9 x A_1` in `E_{11}`), cross-checked against direct faithful Tits-representation BFS in `W(E_{10})` and `W(E_{11})` for small word lengths.
   - Exact coefficients `c_n` (`n = 0..50`), smallest positive real root `t_0` of `1 / P_W(t)`, exponential Cayley growth rate `gamma = 1 / t_0`, and comparison against Lehmer's `E_{10}` Coxeter eigenvalue `1.1762808...` (`shape, not a result`).
4. **Part 2: `16D` Weil-walk Green's functions and `U_W9` unitary recurrence**:
   - Exact Faddeev-LeVerrier computation of `G_{ii}(z) = [(I - z S)^{-1}]_{ii}` as reduced exact rational functions of `z` (and `u = z / sqrt(2)`, plus `1/8`-step normalized resolvents) for `S_8 = K_8 / sqrt(2)`, `S_9 = (I + K_9) / sqrt(2)`, `M_9 = (U_F9 + U_F9^T) + (U_G9 + U_G9^T)`, and `W_FG = U_F9 + U_G9`, in both Basis B and Tensor Basis (`shape, not a result`).
   - Exact return amplitudes `<i | S^k | i>` (`k = 0..20`) and unitary walk return probabilities `|<i | U^k | i>|^2` (`k = 0..60`) for `U_W_E8`, `U_W9_bip`, and `U_W9_hub`, plus their exact characteristic polynomials and diagonal resolvents.

## Pre-run Predictions
- **P1a (`A_3`, `E_8`, `E_9` walks)**:
  - On `A_3` (`3D` FCC lattice), `d_s(t) -> 3.00` as `t -> 25`, and `G_{A3}(0, x)` scales as `3 / (2 * pi * |x|)` (`shape, not a result`).
  - On `E_8` (`8D` root lattice), `d_s(t) -> 8.00`, with `N_2 = 240`, `N_3 = 13,440`, and convergent `G_{E8}(0, 0) < infinity`.
  - On the `E_9` level-1 shift walk `T_r: (x, f) -> (x + r, f + pair(x, r) + 1)`, `2f - pair(x, x) = 0` is invariant from `(0, 0)`, so `E[f_k] = k` drifts linearly while `P_k((0,0),(0,0)) = P^{E_8}_k(0,0)` (`d_s -> 8`). On the symmetric cylinder `(x, f) -> (x + r, f +- 1)`, `d_s -> 9`.
- **P1b (`W(E_{10})` Poincaré growth)**:
  - Naive `F_{10}(t) = sum_{J in Fin} (-1)^{|J|} / P_{W_J}(t)` vanishes at `t = 0` because of the `E_9` cusp; the exact cusp-corrected formula `1 / P_{W(E_{10})}(t) = sum_{K subsetneq {1..9}} (-1)^{|K|} / P_{W_{K cup {10}}}(t)` has `P(0) = 1`, `c_1 = 10`, matches BFS word counts `c_n`, and yields a smallest positive real root `t_0` with exponential Cayley growth rate `gamma_{E10} = 1 / t_0` strictly larger than Lehmer's `1.17628` (predict `gamma_{E10}` in `[2, 4]`, confirming `d_s = infinity`).
- **P2a (`S_8` and `S_9` diagonal Green's functions)**:
  - `G_{ii}(z)` for `S_8` and `S_9` is identical across all `16` Basis B states (or splits `8 + 8` by `V_+ / V_-`), and has poles matching `CRY-305`'s exact `A_8, A_9` spectra (rotated by `i` since `S_8 = -i A_8 / sqrt(2)`).
- **P2b (`M_9` and `W_FG` diagonal Green's functions)**:
  - `M_9` splits across its Basis B connected components (`CRY-311`), so `G_{ii}(z)` depends on the component containing `|i>` and cancels all poles belonging to other components.
- **P2c (`U_W9` unitary recurrence)**:
  - `U_W_E8` has finite period `30` (exact full revival `|<i | U^k | i>|^2 = 1` at `k = 30`), whereas `U_W9(bip)` and `U_W9(hub)` do not revive completely at `k = 30` (either larger period or irrational rotation angles).

---
## Results (all computed in `sims/run1541/run.py`, 35.97s, saved to `sims/run1541/results.json`)

### Part 1a: Exact return probabilities, spectral dimension `d_s(t)`, and Green's functions (`shape, not a result`)
1. **`E_8` root lattice (`8D`, 240 root steps, `k = 0..14`, computed)**:
   - Exact closed walk counts `N_k`:
     - `N_0 = 1`, `N_1 = 0`, `N_2 = 240`, `N_3 = 13,440`, `N_4 = 1,260,720`, `N_5 = 137,813,760`, `N_6 = 17,141,798,400`, `N_7 = 2,336,327,078,400`, `N_8 = 341,350,907,713,200`, `N_9 = 52,662,239,747,443,200`, `N_{10} = 8,487,669,918,847,875,840`, `N_{11} = 1,417,964,474,154,395,059,200`, `N_{12} = 244,096,995,454,510,293,849,600`, `N_{13} = 43,101,867,481,614,716,366,592,000`, `N_{14} = 7,778,620,101,160,564,081,010,956,800`.
   - Cross-checked against direct brute-force vector DP for `k = 0..4` and total walk conservation `sum orb_size * c_t = 240^t` for `t = 0..7`.
   - Effective spectral dimension `d_s(t)` (`t = 1..6`): `6.909711, 7.121134, 7.384064, 7.529357, 7.619191, 7.680200` (rising monotonically toward `8`).
   - Partial return Green's function `sum_{k=0}^{14} P_k(0, 0) = 6122767380597880647972381103 / 6086724572676096000000000000 = 1.0059215441` (transient `8D` sum).
2. **Finite 240-root graph `G_{240}` (`r ~ s` iff `pair(r, s) = 1`, degree 56, computed)**:
   - Equitable 5-shell partition of sizes `(1, 56, 126, 56, 1)`.
   - Exact eigenvalues and multiplicities: `56` (mult 1), `28` (mult 8), `8` (mult 35), `-2` (mult 112), `-4` (mult 84); total multiplicity `240`.
   - `P_k(0, 0)` converges rapidly toward `1/240 = 0.00416667` (`P_2 = 1/56`, `P_4 = 0.00632061`, `P_7 = 0.00442726`).
3. **`A_3` sublattice (`3D` FCC lattice, 12 steps, `k = 0..100`, computed)**:
   - Verified `span(alpha_7, alpha_8, -theta)` in `E_8` closes to `12` roots with `A_3` Cartan matrix.
   - Exact `N_{2t}` (`t = 0..9`): `1, 12, 540, 42240, 4038300, 423550512, 46982827584, 5417597053440, 642874989479580, 77991775777488144`; brute-force cross-checked for `k = 0..6`.
   - Effective spectral dimension `d_s(t)`: `3.356144` (`t=1`), `2.862510` (`t=5`), `2.927759` (`t=10`), `2.951245` (`t=15`), `2.963206` (`t=20`), `2.970454` (`t=25`), `2.984813` (`t=49`), converging cleanly to `3`.
   - Static Green's function `G_{A3}(0, x)` (`k = 0..50` exact sum + heat-kernel tail): `G_{A3}(0, 0) = 1.34498599`; at nonzero `x`, `r * G_{A3}(0, x)` approaches `3 / (2 * pi) = 0.47746483` (`0.487865` at `r = sqrt(2)`, `0.478642` at `r = 5*sqrt(2)`, `0.477706` at `r = 8*sqrt(2)`) (`shape, not a result`).
4. **`E_9` stack walks (computed + by hand)**:
   - Level-1 Weyl shift walk `T_r: (x, f) -> (x + r, f + pair(x, r) + 1)`: exact invariant `2 f - pair(x, x) = 0` verified across all `57,600` two-step paths; hence `P_k((0,0),(0,0)) == P^{E_8}_k(0,0)` (`d_s -> 8`) while `f_k = pair(x_k, x_k)/2 >= 0` has exact linear mean `E[f_k] = k` (`0, 1, 2, 3, 4, 5, 6, 7`) and exact variance `Var[f_k] = k(k-1)/4` (`0, 0, 1/2, 3/2, 3, 5, 15/2, 21/2`) for `k = 0..7`.
   - Symmetric `E_9` cylinder walk `(x, f) -> (x + r, f +- 1)`: `d_s(t)` rises `7.739786 -> 8.020455 -> 8.312390 -> 8.473687 -> 8.573674 -> 8.641700` (`t = 1..6`, approaching `9`).

### Part 1b: Exact Poincaré word-growth series for `W(E_9)`, `W(E_{10})`, `W(E_{11})` (computed)
- **`E_9` (`9` nodes, affine `E_8`)**:
  - `P_{W(E_9)}(t)` is a reduced rational function with numerator degree `114` and denominator degree `114` (roots on the unit circle; polynomial growth rate `gamma_{E9} = 1`).
  - Matches direct Tits-representation BFS `c_0..c_6`: `[1, 9, 44, 156, 450, 1122, 2508]`.
- **`E_{10}` (`10` nodes, hyperbolic)**:
  - Verified naive `F_{10}(0) = 0` (due to the `E_9` cusp among `1022` finite parabolic subsets).
  - Exact cusp-corrected `P_{W(E_{10})}(t)` has palindromic numerator of degree `129` (`1 + 9t + 43t^2 + ... + 9t^{128} + t^{129}`) and denominator of degree `128` (`1 - t - t^2 + ... - t^{126} + t^{128}`).
  - Matches direct faithful Tits BFS `c_0..c_7` exactly: `[1, 10, 54, 210, 660, 1782, 4290, 9439]`.
  - Smallest positive real root of denominator: `t_0 = 0.878673822...` (to `2^{-55}`), giving exact exponential Cayley word-growth rate **`gamma_{E10} = 1 / t_0 = 1.1380787434`** (`c_n / c_{n-1}` verified up to `n = 500`, where `c_{500}/c_{499} = 1.1380787648`).
  - Exact `E_{10}` Coxeter element `c = s_1 ... s_{10}` characteristic polynomial verified as Lehmer's polynomial `x^{10} + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`, with spectral radius `1.1762808183`.
  - Ratio `gamma_{E10} / Lehmer = 0.96752299`: **`gamma_{E10}` is strictly smaller than Lehmer's number** (`1.13808 < 1.17628`).
- **`E_{11}` (`11` nodes, hyperbolic)**:
  - `2044` finite parabolic subsets (`2048 - 4` containing `E_9`).
  - `P_{W(E_{11})}(t)` has numerator degree `142` and denominator degree `139`; matches direct BFS `c_0..c_5 = [1, 11, 65, 275, 935, 2717]`.
  - Exact exponential growth rate **`gamma_{E11} = 1.182916586`** (`t_0 = 0.845368144...`), which crosses just above Lehmer's number.

### Part 2: Exact `16D` Weil-walk resolvents `G_{ii}(z) = [(I - z S)^{-1}]_{ii}` and `U_W9` recurrence (computed)
- **All Taylor expansions `<i | S^k | i>` (`k = 0..16`) verified identically** against `N_i(z) / D_i(z)` for all `16` states in every operator and basis.
- **`S_8 = K_8 / sqrt(2)` and `S_9 = (I + K_9) / sqrt(2)`**:
  - **All `16` Basis B states have distinct `G_{ii}(z)`** (16 distinct rational functions in both Basis B and Tensor Basis!).
  - For `S_8`, full denominator `det(I - z S_8) = 1 + 32 z^2 + 364 z^4 + 1904 z^6 + 4838 z^8 + 5696 z^{10} + 2604 z^{12} + 304 z^{14} + z^{16}` (matches `A_8` characteristic polynomial via `z = -i sqrt(2) / x`); second moments `<i | S_8^2 | i>` take 5 distinct values across the 16 Basis B states (`-1, -3, -5, -9, -11`), and higher moments distinguish all 16 states.
  - For `S_9`, full denominator `det(I - z S_9) = 1 - 8 sqrt(2) z + 96 z^2 - ... + 2465 z^{16}` (in `u = z / sqrt(2)`: integer polynomial with leading `631040 u^{16} = 2^8 * 2465 u^{16}`, matching `I + K_9`).
- **`M_9 = (U_F9 + U_F9^T) + (U_G9 + U_G9^T)` vs `W_FG = U_F9 + U_G9`**:
  - In **Basis B**, `M_9` splits into **10 distinct `G_{ii}(z)`** matching the `4 x (2x2) + 2 x (4x4)` block structure (`CRY-311`):
    - Four `2x2` blocks: `{0, 14}` and `{4, 10}` (degree `(1, 2)` over `Q(sqrt(2))`, denominators `1 + (-2 +- 2 sqrt(2)) z + (2 -+ 2 sqrt(2)) z^2`); `{2, 8}` and `{6, 12}` (degree `(1, 2)`, both with denominator `1 - 2z - 2z^2`).
    - Two `4x4` blocks: `{1, 3, 9, 15}` (states `[1, 15]` have degree `(3, 4)`, while `[3]` and `[9]` cancel one root and drop to degrees `(2, 3)` and `(1, 3)`) and `{5, 7, 11, 13}` (states `[5, 11]` have degree `(3, 4)`, `[7]` and `[13]` drop to `(2, 3)` and `(1, 3)`).
  - In **Tensor Basis**, `M_9` collapses to **4 distinct `G_{ii}(z)`** grouped by `{0,1,2,3}, {4,5,6,7}, {8,9,10,11}, {12,13,14,15}`, all of reduced degree `(11, 12)` (sharing the degree-12 minimal denominator `1 - 6z - 8z^2 + ... - 64z^{12}`, cancelling the 4 repeated eigenvalues of `M_9`).
  - `W_FG = U_F9 + U_G9` has `16` distinct `G_{ii}(z)` in both bases, with full degree-16 integer denominator `1 - 4z + 8z^2 - ... + z^{16}`.
- **Unitary recurrence on `U_W(E_8)`, `U_W9(bip)`, `U_W9(hub)`**:
  - `U_W(E_8)`: charpoly `Phi_1(x)^2 Phi_3(x) Phi_5(x) Phi_{15}(x)` (`det(I - z U) = 1 - z - z^{15} + z^{16}`), minimal denominator `1 - z^{15}`, **exact order `15`** (`(U_W(E_8))^{15} = +I`), `12` distinct `G_{ii}(z)` in Basis B, and uniform mean return probability `mean_p = 1/16` for every `k = 1..14`, jumping to `1.0` at `k = 15`.
  - `U_W9(bip)` and `U_W9(hub)`: both have charpoly `Phi_{15}(x) Phi_{30}(x)` (`det(I - z U) = 1 - z^2 + z^6 - z^8 + z^{10} - z^{14} + z^{16}`), **exact order `30`** (`(U_W9)^{30} = +I`).
  - Basis-dependent half-period contrast at `k = 15`: in Basis B, `U_W9(bip)` has `|<i | U^{15} | i>|^2 = 1/2` for all 16 states (`16` distinct `G_{ii}`), whereas `U_W9(hub)` has `|<i | U^{15} | i>|^2 = 0` for all 16 states (`10` distinct `G_{ii}`). In Tensor Basis, both have `mean_p = 0` at `k = 15` and `1.0` at `k = 30`.

## Failed Predictions (reported plainly)
1. **Prediction P1b FAILED on `gamma_{E10}`**: Predicted `gamma_{E10} > 1.17628` and in `[2, 4]`. Computed exact value is `gamma_{E10} = 1.1380787434`, which is **strictly smaller** than Lehmer's number `1.1762808183` (note: Lehmer's number is the spectral radius per 10-reflection Coxeter element `c`, whereas `gamma_{E10}` is the Cayley word-growth rate per single simple reflection; `gamma_{E11} = 1.182916586` is the first to exceed `1.17628`).
2. **Prediction P2a FAILED on `S_8` and `S_9`**: Predicted `G_{ii}(z)` in Basis B would be identical across all `16` states or split `8 + 8` by `V_+ / V_-`. In fact, `S_8` and `S_9` give **16 distinct `G_{ii}(z)`** in Basis B (`<i | S_8^2 | i>` already takes 5 distinct values `-1, -3, -5, -9, -11`), because Basis B is not vertex-transitive under `K_8` or `I + K_9`.
3. **Prediction P2c FAILED on unitary periods**: Predicted `U_W(E_8)` has period `30` and `U_W9(bip), U_W9(hub)` do not revive completely at `k = 30`. In fact, `U_W(E_8)` has **exact order `15`** (`U^{15} = +I`), and BOTH `U_W9(bip)` and `U_W9(hub)` have **exact order `30`** (`U^{30} = +I`, full revival at `k = 30`).

## Slips
- First implementation of `run_poincare_growth()` timed out (>60s) due to sequential `poly_gcd` over `Fraction`s on degree-140 polynomials; fixed by grouping subsets by cyclotomic exponent vector, using a single exact integer common denominator `L(t) = prod Phi_m^{L_exp[m]}`, and cancelling `Phi_m` factors directly in `Z[t]`.
- Missing import of `q2_mat_add` in initial draft (`NameError` on line 1454), fixed by defining `q2_mat_add` locally.

## Limits
- `E_8` root lattice walk was computed exactly up to `k = 14` (`t_max = 7`); at `t = 6`, `d_s(6) = 7.6802` is still approaching `8` (finite-time pre-asymptotic offset `~0.32`).
- `G_{A3}(0, x)` uses exact walk probabilities for `k = 0..50` combined with the continuous 3D heat-kernel tail integral (`k > 50.5`), introducing a small truncation error (`~3e-4` at `x = 0` relative to Watson's integral).
- No comparison with experimental measurements is made; all physics analogies (`propagator`, `spectral dimension`, `Green's function`, `quantum walk`) are `shape, not a result`.

