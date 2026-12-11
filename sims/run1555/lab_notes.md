# Run 1555 Lab Notes: E_{10} 500k Geodesic Billiard Entropy, 9D/16D Lyapunov Spectra, and Exact Minimal Odd-Length Hyperbolic Weyl Words (shape, not a result)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1549/run.py`, `sims/run1552/run.py`).
Pure Python 3.9 stdlib only (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `itertools`, `json`). No `.venv`, no `numpy`/`sympy`, no external packages.

## Searched first (completed by coordinator)
1. Coordinator pre-run searches completed: `0` records.
2. Prior clean-crystal records built on: `CRY-337` (`run 1549`), `CRY-341` (`run 1552`).

## What is put in

1. **Part 1: True `H^9` Geodesic Billiard (`525,000` continuous bounces + `5 x 50,000` independent seeds) in `E_{10}` (`shape, not a result`):**
   - Start at normalized interior timelike point `x_0 = sum_{i=1}^9 w_i / ||...||` (`(x_0, x_0) = -1`) and random unit tangent `v_0` (`(x_0, v_0) = 0, (v_0, v_0) = 1`).
   - Optimized sparse Cartan pairing `px[i] = 2 x[i] - sum_{j in nbrs[i]} x[j]` (degree `<= 3` per node), advancing along the geodesic `x(s) = cosh(s) x + sinh(s) v` to the first future wall `t = tanh(s) = -px[i]/pv[i] in [0, 1)` (`l_geo = atanh(t)`), and reflecting `v` across `alpha_i`.
   - Periodic Gram-Schmidt re-orthonormalization every `50` bounces (logging max drift in `|(x, x) + 1|`, `|(v, v) - 1|`, `|(x, v)|`, and `max_i px[i]`, asserting `< 1e-12`).
   - Measure:
     * Fixed-window Kontoyiannis entropy `h_Kont_geo_win(T)` on tail `500,000..524,500` (`1,000` samples) and expanding-prefix `h_Kont_geo_exp(T)` on `seq[:T]` at `T = 20k, 50k, 100k, 250k, 500k`, with `1 / ln(T)` and power-law `T^{-a}` fits, compared directly to `min_idx` from `run 1552` and exact `ln(gamma_{E10}) = 0.12934153`.
     * Exact wall-hit frequencies `p_1..p_{10}`, conditional `E_9` wall frequencies `p_i / (1 - p_{10})` vs `DELTA / 30`, Shannon single-step entropy `H_0`, and conditional block entropies `h_1..h_6`.
     * Kasner `E_9`-epoch return-time distribution `tau` (mean, std, median, p95, p99, max, `P(tau >= 100, 150, 200)`, OLS and Hill tail exponents).
     * `9D` projective Klein-chart Lyapunov spectrum of the reflection sequence `s_{i_1}..s_{i_T}` (`z = v / v[9]` Jacobian with exact integer vector tracking and bit-shift ratio scaling to avoid cancellation/overflow, cross-checked against inward `w_T(x_0) -> x_0` on a `20k` prefix).
     * Exact `16D` continuous/bounce-time `H^9` geodesic flow tangent cocycle `(dx, dv) in span(x, v)^perp x span(x, v)^perp` (`C_{10}` Riemannian metric QR every `50` bounces, plus Euclidean `R^{20}` cross-check on a `20k` prefix), free-flight length `<l_geo>` statistics, and Pesin sum `sum_{k=1}^8 lambda_k^{per bounce}` vs `8 * <l_geo>`, `h_Kont_geo`, and `ln(gamma_{E10})`.

2. **Part 2: Algebraic Parity & Odd-Length Hyperbolic Word Search in `W(E_{10})`:**
   - Algebraic check of `det(w) = -1` on `R^{10}` for odd-length words in `O(9, 1)`: characteristic polynomial symmetry `p(1/x) = -x^{-10} p(x)`, forced `{+1, -1}` eigenvalue pair leaving `8` eigenvalues for `{mu, 1/mu}` plus 3 unit-circle complex pairs.
   - **100% exhaustive check at `|w| = 11`:** Every word of length `11` using `<= 9` generators lies in a finite/affine proper parabolic subgroup (`mu = 1`). Any word using all `10` generators has `1` repeated generator `r` and `9` singletons. Up to cyclic conjugation and word inversion (both preserving `charpoly`), `w` reduces to `r * u * r * v` with `u` on `L` (`|L| in {1, 2, 3, 4}`), `v` on `R = ({0..9} \ {r}) \ L`, both `L` and `R` containing at least one neighbor of `r`. Because `L` and `R` are forests in `E_{10}`, distinct elements `u in W(L)` and `v in W(R)` correspond bijectively to the `2^{|E(L)| + |E(R)|}` acyclic orientations of their edges, giving **exactly `15,309` representatives** covering ALL cyclically reduced length-11 elements of `W(E_{10})` using all 10 generators. We test all `15,309` with exact `charpoly_int_fast`.
   - Also test ALL `s_i * W` and `W * s_i` across `10` distinct Coxeter elements `W`, PLUS `5,000` random reduced words of length `11` using all `10` generators.
   - At `|w| = 13, 15, 17`: test `2,000` (and up to `5,000` at `|w| = 13`) random reduced words each using all `10` generators, plus systematic length-13 perturbations of Coxeter elements (`s_i s_j s_k * W`), to find the **exact minimal odd length** `|w|` of a hyperbolic element in `W(E_{10})`, its exact integer characteristic polynomial, exact `80`-bit root `mu > 1`, and rate `ln(mu) / |w|` vs `ln(lambda_{Lehmer}) / 10`.

## Pre-run Predictions

- **Prediction P2a (`H^9` Geodesic Billiard `500k` Entropy, `9D`/`16D` Lyapunov Spectra, Wall Frequencies, and Kasner Tail; shape, not a result):**
  1. `h_Kont_geo_win(T)` at `T = 20k, 50k, 100k, 250k, 500k` stays strictly higher than `min_idx`'s `0.12203` (`1M`) and `0.12693` (`500k`), sitting close to `ln(gamma_{E10}) = 0.12934153` (likely slightly below `ln(gamma_{E10})` by the variational principle since the Liouville measure maximizes continuous-time entropy rather than discrete bounce-count topological entropy, though finite-sample Kontoyiannis bias at `500k` could sit slightly above or below `0.12934`).
  2. Conditional `E_9` wall frequencies `p_i / (1 - p_{10})` match `DELTA / 30` much more closely than `min_idx`, with block entropies `h_0 > h_1 > ... > h_6` decreasing monotonically toward the asymptotic rate.
  3. The `525k`-bounce Kasner epoch tail exhibits heavy power-law cusp excursions (`mean ~ 45..47`, `p99 > 150`, `max > 250`, tail exponent `alpha ~ 3..4`).
  4. The `16D` `T^1 H^9` geodesic flow Lyapunov spectrum per unit hyperbolic length `L_geo` is `[+1 (x8), -1 (x8)]` (with `0` for the flow direction), and per bounce is `[+<l_geo> (x8), -<l_geo> (x8)]` with positive Pesin sum `8 * <l_geo>`. The `9D` Klein-chart Jacobian of `s_{i_1}..s_{i_T}` yields `[-<l_geo> (x8), -2*<l_geo>]` outward (and `[+2*<l_geo>, +<l_geo> (x8)]` inward), and `8 * <l_geo>` agrees closely with `h_Kont_geo` and sits close to `ln(gamma_{E10}) = 0.12934153`.

- **Prediction P2b (Odd-Length Hyperbolic Word Search & Exact Minimal Odd Length in `W(E_{10})`):**
  1. Algebraic parity allows odd-length hyperbolic words (`det = (mu)(1/mu)(+1)(-1)(1)^3 = -1`).
  2. Exhaustive testing of all `15,309` cyclically reduced length-11 representatives (plus `5,000` random length-11 words and Coxeter perturbations) will yield **ZERO** hyperbolic words at `|w| = 11` (exact impossibility proof at `|w| = 11`).
  3. Hyperbolic odd-length elements first appear at **`|w| = 13`** (or if `|w| = 13` is also empty, at `|w| = 15`), with minimal `ln(mu) / |w|` strictly below `ln(lambda_{Lehmer}) / 10 = 0.01623576`.

---

## Results (computed by `python3 sims/run1555/run.py`, `48.33s`, saved to `sims/run1555/results.json`)

### Part 1: `E_{10}` `525,000`-Bounce True `H^9` Geodesic Billiard (`computed`, `shape, not a result`)

1. **Numerical stability (`525,000` continuous bounces, Gram-Schmidt every `50` bounces):**
   - `max|(x, x) + 1| = 5.40e-14`, `max|(v, v) - 1| = 3.75e-14`, `max|(x, v)| = 4.07e-14`, `max_i (x, alpha_i)_+ = 7.11e-15` (all strictly `< 1e-13`).

2. **Hyperbolic free-flight length `<l_geo>` (`525,000` bounces + `5 x 50,000` seeds):**
   - Continuous `525k`: total `L_geo = 8383.7396`, mean **`<l_geo> = 0.01596903`** (`median = 0.0115`, `std = 0.0151`, `p95 = 0.0463`, `p99 = 0.0683`, `max = 0.195013`).
   - `5 x 50k` independent seeds: `<l_geo> = 0.01599034 +- 0.00002821`.
   - **`8 * <l_geo> = 0.12775222`** vs exact `ln(gamma_{E10}) = 0.12934153`: ratio **`0.987712`** (`1.23%` below `ln(gamma_{E10})`).

3. **Kontoyiannis symbolic entropy scaling (`T = 20k, 50k, 100k, 250k, 500k`):**
   - Fixed-window (`1,021` samples in `500,000..524,500`) and expanding-prefix (`1,002..1,048` samples in `seq[:T]`):
     * `T = 20,000`: `h_win = 1.62615966` (`mean_L = 6.0901`), `h_exp = 1.62066309` (`mean_L = 5.6469`)
     * `T = 50,000`: `h_win = 1.63368732` (`mean_L = 6.6229`), `h_exp = 1.62291201` (`mean_L = 6.2012`)
     * `T = 100,000`: `h_win = 1.63373133` (`mean_L = 7.0470`), `h_exp = 1.61201888` (`mean_L = 6.6145`)
     * `T = 250,000`: `h_win = 1.61782633` (`mean_L = 7.6827`), `h_exp = 1.63846989` (`mean_L = 7.0209`)
     * `T = 500,000`: **`h_win = 1.62458264`** (`mean_L = 8.0774`), **`h_exp = 1.62294753`** (`mean_L = 7.4940`)
   - `5 x 50k` independent seeds: `h_Kont_exp(50k) = 1.62534917 +- 0.00691404`.
   - Fits on `h_win(T)`: `1 / ln(T)` gives `h_inf = 1.60227562` (`rmse = 0.005466`); power-law gives `h_inf = 1.56818233` (`alpha = 0.04`, `rmse = 0.005372`).
   - **Diagnostic explanation of why `h_Kont_geo(500k) = 1.625` stays `12.56x` above `ln(gamma_{E10}) = 0.12934` and `8 * <l_geo> = 0.12775`:**
     * By Pesin + Abramov on the finite-volume orbifold `H^9 / W(E_{10})`, the true asymptotic metric entropy per bounce IS `8 * <l_geo> = 0.12775222`.
     * However, `K_{10}` has `10` walls (`36/45` orthogonal pairs): `58.666%` of consecutive geodesic bounces commute (`(alpha_i, alpha_j) = 0`), creating `30.2x` raw-word commutation multiplicity already at length `m = 7` (`V_7 = 284,819` raw 7-grams vs `c_7 = 9,439` Weyl elements; on `10,000` 7-grams, `9,638` raw vs `4,761` distinct Weyl elements).
     * Even in the group `W(E_{10})` without commutation, the exact Poincaré counts grow as `c_{10} = 68,278`, `c_{14} = 532,919 > T = 500,000`, `c_{50} = 7.810e9` (`ln c_{50} = 22.779`, local slope `0.1842`), `c_{100} = 1.725e13` (`ln c_{100} = 30.479`, local slope `0.1386`), `c_{150} = 1.387e16` (`ln c_{150} = 37.169`, local slope `0.1311`). At `T = 500,000` (`ln T = 13.12`), Kontoyiannis match lengths (`mean_L = 8.08`) remain locked inside the pre-asymptotic `O(L^9)` / commuting-corner regime (`~ 1.62` nats/bounce), whereas `min_idx` collapsed commuting permutations into `E_9` normal forms.

4. **Wall-hit frequencies & block entropies (`525,000` continuous bounces + `5 x 50k` pooled):**
   - Wall percentages `p_1..p_{10}` (`525k`): `[6.1829, 9.3798, 12.5286, 18.9051, 15.8863, 12.9377, 10.1029, 7.3160, 4.6293, 2.1314]%`.
   - Conditional `E_9` percentages `p_i / (1 - p_{10})`: `[6.3175, 9.5841, 12.8014, 19.3169, 16.2323, 13.2195, 10.3229, 7.4753, 4.7302]%` vs `DELTA / 30 = [6.6667, 10.0000, 13.3333, 20.0000, 16.6667, 13.3333, 10.0000, 6.6667, 3.3333]%`, `L1 = 0.050567` (`5 x 50k`: `L1 = 0.051863`).
   - Shannon single-step entropy `H_0 = 2.17325403` (`5 x 50k`: `2.17274016`), conditional block entropies `h_1..h_6` (`525k`): `h_1 = 2.00180095`, `h_2 = 1.90529086`, `h_3 = 1.81795398`, `h_4 = 1.72031169`, `h_5 = 1.50063253` (`h_5_mm = 1.59550778`), `h_6 = 1.06865224` (`h_6_mm = 1.21035030`, downward sample-biased at `V_7 = 284,819 / 524,994`).

5. **Kasner `E_9`-epoch return-time distribution (`11,189` epochs in `525,000` bounces):**
   - `min = 1`, `p10 = 6`, `p25 = 16`, `median = 38`, `p75 = 66`, `p90 = 95`, `p95 = 115`, `p99 = 165`, **`max = 436`**, `mean = 45.9163`, `std = 37.5460`.
   - Survival: `P(tau >= 100) = 0.086245` (`965` epochs), `P(tau >= 150) = 0.016266`, `P(tau >= 200) = 0.003843` (`43` epochs), `P(tau >= 300) = 0.000357`.
   - Tail exponents (`k_min = 66`, `2,863` tail epochs): `tail_ols_alpha = 4.3002`, `tail_hill_alpha = 2.8485`.

6. **`9D` Klein-chart & `16D` `T^1 H^9` geodesic flow Lyapunov spectra:**
   - **Exact `16D` `T^1 H^9` flow cocycle (`C_{10}` Riemannian metric, `100,000` bounces):**
     * Per unit hyperbolic length `L_geo`: **`[+0.99978322 (x8), -0.99978322 (x8)]`** (`[+1 (x8), -1 (x8)]` with `0` along the 1D flow direction).
     * Per bounce: **`[+0.01598398 (x8), -0.01598398 (x8)]`**, positive Pesin sum **`0.12787182`** (`0.999783 * 8 * <l_geo>_{100k}` = `0.988637 * ln(gamma_{E10})`).
     * Euclidean `R^{20}` cross-check (`20k` bounces): `[+0.030239, +0.016023..+0.015500 (x8), -0.001522, -0.001832, -0.015828..-0.015917 (x5)]`.
   - **Projective `9D` Klein-chart Jacobian (`525,000` bounces):**
     * Cross-check vs `run 1552` exact `Fraction` routine on `20k` prefix: `max_diff = 0.0` (to 13 decimals); inward reverse reduction on `20k` gives exact negated signs `[+0.03148750, +0.01584693..+0.01573306 (x8)]`.
     * Full `525k` outward spectrum: `[-0.01596232..-0.01597551 (x8), -0.03192675]`.
     * Magnitudes: longitudinal `0.03192675` (`1.999419x` transverse mean), `8` degenerate transverse magnitudes `0.01596232..0.01597551`, transverse 8-sum = **`0.12774412`** (`99.994%` of `8 * <l_geo> = 0.12775222`).

---

### Part 2: Parity Analysis & Exact Minimal Odd-Length Hyperbolic Words in `W(E_{10})` (`computed`)

1. **Algebraic parity check (`det(w) = -1`):**
   - Verified identically on `50+` length-11 representatives, `160` Coxeter `s_i * W` words, and all hyperbolic odd-length words: `cp[10] = -1`, `cp[10 - k] == -cp[k]`, `cp[5] == 0`, and `(x^2 - 1)` divides `cp(x)`, leaving a degree-8 palindromic quotient.

2. **Length `|w| = 11` (100% exhaustive proof):**
   - Exhaustive check of ALL **`15,309`** cyclically reduced equivalence classes `r * u * r * v` using all `10` generators: **`0 / 15,309` hyperbolic**.
   - Plus `0 / 160` Coxeter `s_i * W` / `W * s_i` and `0 / 5,000` random reduced length-11 words. Thus **no hyperbolic element of length `11` exists in `W(E_{10})`**.

3. **Lengths `|w| = 13, 15, 17`:**
   - **`|w| = 13`**: **`0 / 34,729` hyperbolic** (`0 / 5,000` random exact `charpoly`, `0 / 729` systematic `s_i s_j s_k W_{10}`, `0 / 4,000` `s_i * w_{12}` from `200` hyperbolic length-12 words, `0 / 25,000` `tr(M^{64})` screen).
   - **`|w| = 15`**: **`4 / 27,000` hyperbolic** (`1 / 2,000` random exact `charpoly` = `0.05%`, `3 / 25,000` `tr(M^{64})` screen = `0.012%`).
     * All `4` hits share exact Coxeter reduced length `15` AND cyclic minimal length `15`, and the **exact same** irreducible degree-8 Salem polynomial **`x^8 - x^5 - x^4 - x^3 + 1`** (`[1, 0, 0, -1, -1, -1, 0, 0, 1]`, full `charpoly = [1, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1]`)!
     * Example minimal odd-length word (1-based): `[1, 3, 6, 4, 5, 9, 1, 6, 10, 3, 4, 2, 7, 8, 5]`.
     * Exact hyperbolic root: **`mu = 1.2806381563`**, growth rate per letter **`ln(mu) / 15 = 0.0164905676`**, which is **`1.015694x`** (`+1.569%` ABOVE) `W_{10}`'s Lehmer rate (`mu = 1.1762808183`, `ln(mu)/10 = 0.0162357612`)!
   - **`|w| = 17`**: **`9 / 12,000` hyperbolic** (`3 / 2,000` exact `charpoly` = `0.15%`, `6 / 10,000` `tr(M^{64})` screen = `0.06%`). All `9` hits share the same Salem polynomial `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.2806381563`, `ln(mu)/17 = 0.0145505008`, `0.8962x` Lehmer; note one length-17 string reduced to `cyclic_min_len = 15`, while others had `cyclic_min_len = 17`).

---

## Failed Predictions, Slips, and Limits

- **Prediction P2a: REFUTED on finite-`T` `h_Kont_geo(T)` convergence target; HELD on `<l_geo>`, `9D`/`16D` Lyapunov spectra, wall frequencies, and Kasner tail:**
  1. **Refuted:** `h_Kont_geo(T)` at `T = 20k..500k` stayed flat around `1.625` (`1.62616 -> 1.62458`), NOT converging toward `0.12934` by `T = 500k`. This is because `K_{10}`'s `36/45` orthogonal walls (`58.67%` commuting consecutive bounces) plus `W(E_{10})`'s large pre-asymptotic Poincaré counts (`c_{14} = 532,919 > 500,000`) trap `500k`-bounce Kontoyiannis match lengths at `mean_L = 8.08`, measuring local 8-step branching entropy rather than the asymptotic KS metric entropy `8 * <l_geo> = 0.12775222`.
  2. **Held:** `8 * <l_geo> = 0.12775222` (`0.9877 * ln(gamma_{E10})`), `16D` flow spectrum `[+0.99978 (x8), -0.99978 (x8)]` per unit `L_geo`, `9D` Klein-chart transverse 8-sum `0.12774412`, conditional `E_9` wall frequencies close to `DELTA / 30` (`L1 = 0.0506`), and Kasner epoch return tail `mean = 45.92`, `p99 = 165`, `max = 436`, `tail_ols_alpha = 4.3002`, `tail_hill_alpha = 2.8485`.

- **Prediction P2b: HELD on `|w| = 11` impossibility and odd-parity algebra; REFINED on minimal odd length (`15` vs `13`); REFUTED on rate vs Lehmer:**
  1. **Held:** `|w| = 11` has `0 / 15,309` hyperbolic elements (100% exhaustive proof).
  2. **Refined:** `|w| = 13` had `0 / 34,729` across random and structured searches, and the minimal odd hyperbolic length observed is **`|w| = 15`** (`4 / 27,000` hits, cyclic minimal length `15` verified).
  3. **Refuted (rate):** The `|w| = 15` minimal odd hyperbolic element (`x^8 - x^5 - x^4 - x^3 + 1`, `mu = 1.2806381563`) has rate `ln(mu) / 15 = 0.0164905676`, which **exceeds** `W_{10}`'s Lehmer rate (`0.0162357612`) by `+1.569%` rather than sitting below it.

- **Slips:**
  1. First run of `run1555/run.py` took `64.395s` (`> 60s`) and sampled only `2,000` at `|w| = 15` (missing the `0.015%` hit rate at `15`). Optimized `16D` tracking to `100k` steps and expanded `|w| = 13, 15, 17` screens (`34.7k, 27k, 12k`), bringing final runtime to `48.33s`.

- **Limits:**
  1. Geodesic billiard `(x, v)` and QR Lyapunov spectra use float64 (drift verified `< 5.4e-14` via periodic Gram-Schmidt every 50 bounces); Weyl group matrices, characteristic polynomials, `80`-bit root bisection, and Coxeter length reductions are exact integer / `Fraction`.
  2. Length `11` was checked 100% exhaustively (`15,309` classes), whereas `|w| = 13` (`34,729` words) is a large systematic + random sample rather than an exhaustive proof over all length-13 words.
  3. All physics labels (`billiard`, `geodesic`, `Kasner`, `Lyapunov`, `Pesin`, `entropy`, `hyperbolic space`) mark structural analogues only (`shape, not a result`), with zero comparisons to experimental measurements.
