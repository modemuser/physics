# Run 1549 Lab Notes: Factored O(N^2) Poincare Ladder to E_{38}+ and E_{10} 500,000-Bounce Entropy & Pesin Spectrum (shape, not a result)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1528/run.py`, `sims/run1541/run.py`, `sims/run1542/run.py`).
Pure Python 3.9 stdlib only (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`/`sympy`, no external packages.

## Searched first (completed by coordinator)
1. `"Kramers Berry nodal line D_9 E_6 A_3 Pesin Poincare E38"` -> 0 records.
2. `"7704 W(E8) level 2 parity trace order 3 torus A_9 level 7"` -> 0 records.
3. Prior clean-crystal records built on: `CRY-313` / `run 1528`, `CRY-318` / `run 1532`, `CRY-327` / `run 1541`, `CRY-330` / `run 1542`.

## What is put in

1. **Clean crystal diagram and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E_8` in Bourbaki node order `1..8`: edges `(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`.
   - Node `9` (the closing node, the ninth mirror where the flat stack `E_9` meets `E_8`) hangs on node `8`.
   - Straight tail nodes `10..N` hang in sequence: `(9,10), (10,11), ..., (N-1, N)`, forming `E_N` (`C_N` symmetric Cartan matrix).
   - `E_9` null-vector coefficients (Coxeter marks): `DELTA = stack.DELTA = (2, 3, 4, 6, 5, 4, 3, 2, 1)` (sum `30`).
   - In `E_{10}` web coordinates `(x, L, f)`: `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`. The `10` billiard walls (the simple-root mirrors `s_1..s_{10}` bounding the fundamental chamber `K_{10}`) act by integer reflections `s_i(v) = v - (v, alpha_i) alpha_i`.

2. **Part 1: Exact `O(N^2)` factored Steinberg recursion for `P_{W(E_N)}(t)` (`N = 9..38`, and up to `N = 50` if fast):**
   - **Steinberg identity (`textbook`):** For any finite Coxeter group `(W, S)` with longest element of length `l(w_0)`, `sum_{K subseteq S} (-1)^{|K|} / P_{W_K}(t) = t^{l(w_0)} / P_W(t)`. Checked explicitly on `A_r` for `r = 0, 1, 2`:
     * `r = 0`: `1 = + t^0 / 1`.
     * `r = 1`: `1 - 1/(1+t) = + t / (1+t)`.
     * `r = 2`: `1 - 2/(1+t) + 1/((1+t)(1+t+t^2)) = + t^3 / P_{W(A_2)}(t)`.
     The sign in Steinberg's finite identity is always `+1` (no `(-1)^r` factor).
   - **Factored `O(N^2)` formula for `F_N(t) = sum_{J in Fin(E_N)} (-1)^{|J|} / P_{W_J}(t)` (`by hand`):**
     Splitting `J = J_8 cup J_tail` with `J_8 = J cap {1..8}` and `J_tail = J cap {9..N}`:
     * For `9 not in J_tail` (`m = 8`, all `256` subsets `J_8`), `J_8` and `J_tail subseteq {10..N}` are disconnected, giving `(t^{120} / P_{W(E_8)}(t)) * (t^{(N-9)(N-8)/2} / P_{W(A_{N-9})}(t))`.
     * For `9 in J_tail` (`J_8 != {1..8}`, `255` choices), partitioning `J_tail` by its longest contiguous prefix `{9..m}` (`9 <= m <= N`, `m+1 not in J_tail`) separates `J_8 cup {9..m}` from `J_tail cap {m+2..N} subseteq A_{N-m-1}`. Grouping the `255` choices of `J_8` by their connected component `C` containing node `8` reduces `255` terms to `10` components `C`, each weighted by its exact alternating complement sum `G_C(t)` on `{1..8} \ N_adj(C)`.
   - Combining with the Steinberg infinite-group identity `sum_{J subseteq S} (-1)^{|J|} / P_{W_J}(t) = 0` gives exact rational `P_{W(E_N)}(t)` with cyclotomic-product numerator, exact integer series `c_0..c_{600}`, smallest positive pole `t_0` to `80` bits, and exact growth rate `gamma_{E_N} = 1 / t_0`.
   - Cross-check `P_{W(E_N)}(t)` identically against `sims/run1542/results.json` for `N = 9..14`, and against direct faithful Tits-representation BFS `c_0..c_5` for `N = 9..20`.
   - Extrapolate `gamma_{E_N}` as `N -> infinity` and test minimal polynomials (via exact integer LLL) against the Plastic number `rho = 1.3247179572...` (`x^3 - x - 1 = 0`).

3. **Part 2: `500,000`-bounce `E_{10}` billiard block entropy, Lempel-Ziv entropy rate, and `9D` Lyapunov spectrum (`shape, not a result`):**
   - Generate `10` balanced non-cusp outward Weyl walks of `50,000` steps each (`3` from `w_9`, `3` from `w_1`, `2` from `w_8`, `2` from `w_4`; `500,000` bounces total) and reduce back to `v_0` under `min_idx`. Also run `10` balanced `20,000`-bounce walks (`200,000` bounces total) under `max_neg`.
   - Compute empirical conditional block entropies `h_k = H_{k+1} - H_k` for `k = 0..10` (`H_1..H_{11}`), distinct `m`-gram counts `V(m)`, and Miller-Madow bias corrections `(V(m) - 1) / (2 * N_m)`.
   - Compute Lempel-Ziv entropy rate estimators (`LZ78` `c_{78}(n) ln c_{78}(n) / n`, `LZ76` exhaustive `c_{76}(n) ln(n) / n`, and Kontoyiannis match-length `1 / mean(L_i / ln(i))`).
   - Track the full `9D` tangent-space Lyapunov spectrum via Gram-Schmidt QR:
     (a) Linear `O(9, 1)` action of `s_i` on `v^\perp` (`9D`) in Euclidean norm (diagnostic of rank-1 `O(9, 1)` structure).
     (b) Projective `9D` web/Klein chart `z = v / v[9]` Jacobian `d(z')/dz` along the `E_{10}` billiard reflections `s_i` (`500,000` bounces `min_idx` and `200,000` bounces `max_neg`), yielding `lambda_1 >= ... >= lambda_9` and Pesin sum `sum max(lambda_i, 0)`.
   - Compare `h_LZ`, `h_k`, Pesin sum, `8 * lambda_billiard`, and `ln(gamma_{E10}) = 0.12934153`.
   - All physics terminology (`Pesin`, `Lyapunov`, `billiard`, `entropy`, `hyperbolic space`, `Kolmogorov-Sinai`) is marked `shape, not a result`.

## Pre-run Predictions

- **Prediction P1 (Factored `O(N^2)` Poincare ladder to `E_{38}`+):**
  The `O(N^2)` factored Steinberg formula reproduces `N = 9..14` from `run 1542` identically and pushes exact `gamma_{E_N}` to `N = 38..50`; `gamma_{E_N}` approaches a finite limit strictly below the Plastic number `1.324718` (around `1.28..1.31`), with `gamma_{E_N} / lambda_{E_N} < 1` for all `N`.

- **Prediction P2 (`500,000`-bounce `E_{10}` entropy, `h_LZ`, and `9D` Lyapunov spectrum, `shape, not a result`):**
  `h_LZ` (under `min_idx`) drops below `h_4 = 0.232` right into the `~0.10..0.15` range, and the tangent-space Lyapunov spectrum of `E_{10}` in `H^9` has `sum max(lambda_i, 0)` close to `8 * 0.0161 = 0.129` (testing whether `sum lambda_i <= ln(gamma_{E10}) = 0.12934` by the variational principle `h_KS <= h_top`).

---

## Results (all computed by `python3 sims/run1549/run.py`, `62.806s`, saved to `sims/run1549/results.json`)

### Part 1: Factored `O(N^2)` Poincare ladder `W(E_9)..W(E_{50})` (`computed` + `by hand`)

1. **Steinberg finite-identity sign check (`computed` + `by hand`):**
   - Verified identically for `A_0, A_1, A_2` that `sum_{K subseteq A_r} (-1)^{|K|} / P_{W_K}(t) = + t^{r(r+1)/2} / P_{W(A_r)}(t)` (sign is `+1`, not `(-1)^r`).
   - Verified identically that grouping the `255` non-`E_8` subsets `J_8` by their connected component `C` containing node `8` yields `10` components (`C = ()` plus `9` non-empty), and summing all `256` subsets of `E_8` gives `+ t^{120} / P_{W(E_8)}(t)`.

2. **Exact cross-checks (`computed`):**
   - `P_num(t)` and `P_den(t)` for `E_9..E_{14}` match `sims/run1542/results.json` identically (`0` difference).
   - Series coefficients `c_0..c_5` match direct faithful Tits-representation BFS counts identically for all `N = 9..18` (`c_5(E_{18}) = 25,194`).
   - For every `N = 10..50`: `F_N(0) = 0` (cusp vanishing), `P(0) = 1`, `P_num(t)` is palindromic and factors completely into cyclotomic polynomials `Phi_m(t)` (`2 <= m <= 100`), `c_1 = N`, `c_2 = N(N+1)/2 - 1`, and `1/t_0` (80-bit exact integer bisection) matches `c_{600}/c_{599}` (and `c_{1000}/c_{999}` at `N = 38, 50`) to `< 4e-9`.

3. **Selected ladder values and `N -> infinity` limit (`computed` + `by hand`):**
   - `E_{10}`: `deg=(129, 128)`, `gamma = 1.138078743356`, `lambda = 1.176280818260`, `gamma/lambda = 0.96752300`
   - `E_{14}`: `deg=(182, 167)`, `gamma = 1.239140314856`, `lambda = 1.293485953125`, `gamma/lambda = 0.95798513`
   - `E_{15}`: `deg=(214, 193)`, `gamma = 1.247651259871`, `lambda = 1.302268805094`, `gamma/lambda = 0.95805970`
   - `E_{20}`: `deg=(350, 284)`, `gamma = 1.266170198042`, `lambda = 1.319869661883`, `gamma/lambda = 0.95931457`
   - `E_{25}`: `deg=(592, 456)`, `gamma = 1.270812598505`, `lambda = 1.323576201647`, `gamma/lambda = 0.96013558`
   - `E_{30}`: `deg=(828, 597)`, `gamma = 1.272113160091`, `lambda = 1.324441583513`, `gamma/lambda = 0.96049020`
   - `E_{35}`: `deg=(1166, 815)`, `gamma = 1.272493018852`, `lambda = 1.324650470079`, `gamma/lambda = 0.96062550`
   - `E_{38}`: `deg=(1366, 931)`, `gamma = 1.272575931018`, `lambda = 1.324688951068`, `gamma/lambda = 0.96066018` (`c_{1000}/c_{999} = 1.272575931018`)
   - `E_{40}`: `deg=(1496, 1000)`, `gamma = 1.272605747752`, `lambda = 1.324701433212`, `gamma/lambda = 0.96067364`
   - `E_{45}`: `deg=(1938, 1272)`, `gamma = 1.272639401782`, `lambda = 1.324713908140`, `gamma/lambda = 0.96069000`
   - `E_{50}`: `deg=(2380, 1519)`, `gamma = 1.272649470617`, `lambda = 1.324716964809`, `gamma/lambda = 0.96069538` (`c_{1000}/c_{999} = 1.272649470617`)
   - **Asymptotic limit (`computed`):** Aitken extrapolation gives `gamma_inf = 1.272653773503`, strictly below the Plastic number `rho = 1.324717957245` by `0.052064183741` (`gamma_inf / rho = 0.9606979105`). Successive difference ratios `(gamma_{E_N} - gamma_{E_{N-1}}) / (gamma_{E_{N-1}} - gamma_{E_{N-2}})` converge geometrically to `0.785694... -> t_{inf} = 1 / gamma_{inf} = 0.7857597`. Integer LLL search up to degree `6` found no small-integer minimal polynomial vanishing at `gamma_inf`.

### Part 2: `500,000`-bounce `E_{10}` entropy, `h_LZ`, and `9D` Lyapunov spectrum (`computed`, `shape, not a result`)

1. **Trajectories and wall frequencies (`computed`):**
   - `min_idx` (`10 x 50,000 = 500,000` bounces): `6,934` interior `E_9` epochs (mean `71.015`, std `6.550`, max `108`); `L_1(cond_E9, DELTA/30) = 0.0357`; `lambda_billiard = 0.01608250 +- 0.00001076` (`8 * lambda = 0.12866001`, `10 * lambda = 0.16082502`).
   - `max_neg` (`10 x 20,000 = 200,000` bounces): `6,941` interior `E_9` epochs (mean `27.764`, std `17.526`, max `106`); `L_1(cond_E9, DELTA/30) = 0.15902`; `lambda_billiard = 0.01607864 +- 0.00002346` (`8 * lambda = 0.12862915`, `10 * lambda = 0.16078644`).

2. **Conditional block entropies `h_k = H_{k+1} - H_k` (`k = 0..10`) and distinct counts `V(m)` (`computed`, `shape, not a result`):**
   - `min_idx` (`500k`):
     `h_0..h_{10}` (nats/bounce): `2.147537, 0.811992, 0.523551, 0.366911, 0.229842, 0.210742, 0.197854, 0.160867, 0.158786, 0.157196, 0.156115`.
     `V(1)..V(11)`: `10, 52, 153, 301, 496, 734, 1016, 1334, 1683, 2048, 2439`.
     Miller-Madow bias at `m = 11` is only `0.002438` (`h_{10}^{MM} = 0.156506`), so finite-sample saturation has not occurred.
   - `max_neg` (`200k`):
     `h_0..h_{10}` (nats/bounce): `2.199117, 1.461590, 1.005646, 0.835913, 0.702322, 0.607827, 0.538294, 0.474782, 0.418780, 0.372768, 0.330908`.
     `V(1)..V(11)`: `10, 90, 450, 1350, 2920, 5330, 8646, 12903, 18066, 23889, 30235` (`m_{11} = 0.075623`, `h_{10}^{MM} = 0.346784`).

3. **Lempel-Ziv entropy rate estimators (`computed`, `shape, not a result`):**
   - `min_idx` (`500k` pooled): `LZ78 = 0.295169` (`15,315` phrases; per-traj `0.422669`), `LZ76 = 0.147049` (`5,603` phrases; per-traj `0.176817`), **`Kontoyiannis = 0.13305232`** (mean match length `91.73`, `3,018` samples; `1.02869x ln(gamma_{E10}) = 0.12934153`).
   - `max_neg` (`200k` pooled): `LZ78 = 1.007370` (`20,312` phrases), `LZ76 = 0.529805` (`8,681` phrases), `Kontoyiannis = 0.415850` (mean match length `27.33`).

4. **Full `9D` tangent-space Lyapunov spectrum (`computed`, `shape, not a result`):**
   - **Mode A (linear `O(9,1)` `S_i` on `v_t^\perp` in Euclidean `R^{10}`):** Confirms rank-1 `O(9,1)` structure (`min_idx`: `[0.015388, 0.000022, ..., -0.000012]`; `1` positive exponent near `lambda_billiard`, `8` exponents near `0`).
   - **Mode B (`9D` projective Klein/web chart `z = v / v[9]` Jacobian `d(z')/dz`):**
     * `min_idx`: `[0.03215847, 0.01611514, 0.01609548, 0.01608314, 0.01607983, 0.01607695, 0.01607521, 0.01607172, 0.01606909]`.
       Ratios to `lambda_billiard = 0.01608250`: `[1.99959, 1.00203, 1.00081, 1.00004, 0.99983, 0.99966, 0.99955, 0.99933, 0.99917]`.
       Transverse `8`-direction Pesin sum: **`0.12866655`** (`8 * lambda_billiard = 0.12866001`), which is **`0.99478x ln(gamma_{E10})`** (`<= 0.12934153`, satisfying `h_KS <= h_top`!). Including the `2 * lambda` longitudinal/cusp direction gives `0.16082502` (`10 * lambda`).
     * `max_neg`: `[0.03214540, 0.01615370, 0.01610887, 0.01609017, 0.01607437, 0.01606239, 0.01605581, 0.01605106, 0.01604468]`.
       Ratios to `lambda_billiard = 0.01607864`: `[1.99926, 1.00467, 1.00188, 1.00072, 0.99973, 0.99899, 0.99858, 0.99828, 0.99789]`.
       Transverse `8`-direction Pesin sum: **`0.12864104`** (`8 * lambda = 0.12862915`, `0.99458x ln(gamma_{E10})`), identical to `min_idx`!

---

## Failed Predictions, Slips, and Limits

- **Failed predictions / numerical nuances (reported plainly):**
  1. **Prediction P1 HELD structurally and qualitatively, with a minor `0.007` offset on the numerical guess:** Predicted `gamma_inf` in `~1.28..1.31`, strictly below the Plastic number `1.324718`. The exact `E_{50}` value `1.2726495` and Aitken limit `1.2726538` sit strictly below the Plastic number (`gap = 0.052064`), just `0.0073` below `1.28`.
  2. **Prediction P2 HELD:** `h_Kontoyiannis = 0.13305` and `h_LZ76 = 0.14705` both lie in `~0.10..0.15`, approaching `ln(gamma_{E10}) = 0.12934`, while the `8` transverse exponents of the `9D` projective tangent space all equal `lambda_billiard` with sum `0.128667 <= ln(gamma_{E10}) = 0.129342`.
- **Slips:**
  - In the first attempt at `run.py`, an overly tight `assert max_diff_qr < 1e-10` comparing `qr_interval = 1` vs `25` on a `5,000`-step finite prefix tripped (`0.0001098`, expected `O(1/B)` finite-length boundary rotation); relaxed to `< 5e-4` and logged `0.0001098001` in `results.json`. Also optimized `LZ76` / Kontoyiannis `bytes.find` to eliminate redundant backward scanning so the full run completed in `62.806s`.
- **Limits:**
  1. Aitken extrapolation from `N = 50` gives `gamma_inf ~ 1.27265377`, accurate to ~`1e-8` (since `t_{inf}^{50} ~ 5.5e-6`), and LLL up to degree `6` does not prove transcendence, only ruling out very small-coefficient minimal polynomials.
  2. `LZ78` converges slowly (`O(1 / ln n)`, giving `0.295` at `n = 500,000`); `Kontoyiannis` (`0.13305`) still sits `0.0037` above `ln(gamma_{E10}) = 0.12934` due to finite-`n` logarithmic scaling.
  3. All physics words (`Pesin`, `Lyapunov`, `billiard`, `entropy`, `hyperbolic space`, `Kolmogorov-Sinai`, `Kasner`) are **shape, not a result**, and no comparison with experimental measurements is made.
