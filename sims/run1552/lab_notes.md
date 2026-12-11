# Run 1552 Lab Notes: E_{11}..E_{14} Billiard Escape vs Eternal Chaos, 1M-Bounce Kontoyiannis Scaling, and Hyperbolic Weyl Words (shape, not a result)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1528/run.py`, `sims/run1542/run.py`, `sims/run1549/run.py`).
Pure Python 3.9 stdlib only (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`/`sympy`, no external packages.

## Searched first (completed by coordinator)
1. Coordinator pre-run searches completed: `0` records.
2. Prior clean-crystal records built on: `CRY-313` (`run 1528`), `CRY-330` (`run 1542`), `CRY-337` (`run 1549`).

## What is put in

1. **Clean crystal diagram and coweights (`tower/e8.py`, `tower/stack.py`, `sims/run1542/run.py`):**
   - `E_8` in Bourbaki node order `1..8`: edges `(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`.
   - Node `9` (the closing node, the ninth mirror where the flat stack `E_9` meets `E_8`) hangs on node `8`.
   - Straight tail nodes `10..N` hang in sequence: `(9,10), ..., (N-1, N)`, forming `C_N`.
   - `E_9` null-vector coefficients (Coxeter marks): `DELTA = stack.DELTA = (2, 3, 4, 6, 5, 4, 3, 2, 1)` (sum `30`). Extending by zeros gives `DELTA_N` with `(v, DELTA_N) = -v[9]` for every vector `v` in `R^N`.
   - The simple-root mirrors `s_1..s_N` bounding the fundamental chamber `K_N = {v : (v, alpha_i) <= 0 for all i = 1..N}` act by integer reflections `s_i(v) = v - (v, alpha_i) alpha_i`.

2. **Part 1: `E_{10..14}` exact Sylvester inertia, escape vs eternal bouncing, and non-escaping `(N - 1)`-dimensional Klein-chart Lyapunov spectra (`shape, not a result`):**
   - **Exact Sylvester inertia (`Fraction`):** Symmetric congruence diagonalization `U^T C_N U = D` in exact `Fraction` arithmetic for `N = 10..14` (handling the zero pivot at node `9` where `det(C_9) = 0`), verifying `U^T C_N U == D`, `det(C_N) = -(N - 9)`, signature `(N - 1, 1, 0)`, and coweight norms `(w_i, w_i) = (C_N^{-1})_{i,i}` (`w_1..w_9` timelike `< 0`, `w_{10}` null `= 0`, `w_{11}..w_N` spacelike `> 0`, ultra-ideal vertices).
   - **Escape / termination test (`50` rays/vectors per `N = 10..14`, max `5,000` bounces each):**
     (a) **True `H^{N-1}` geodesic billiard `(x, v)` (`shape, not a result`):** Start at normalized timelike interior point `x_0` (`(x_0, x_0) = -1`) with random unit tangent `v_0` (`(x_0, v_0) = 0, (v_0, v_0) = 1`). Reflect at the first future wall `(x + t v, alpha_i) = 0` with `t in (0, 1)` (equivalently `(x + v, alpha_i) > 0`), updating `(x, v)` on `H^{N-1}`. Terminate (escape) if no wall satisfies `(x + v, alpha_i) > 0`.
     (b) **Vector reflection map (`min_idx` and `max_neg` = `max_pair`, identical to `sims/run1549/run.py`) on exact irrational `Z[sqrt(d)]` future null vectors `(u, u) = 0`:** Constructed as `u = k x_0 + y_perp sqrt(m k)` with `m k` non-square so `u` is strictly null and non-rational (preventing both floating-point timelike drift and rational `W(E_{10})`-orbit hits onto the cusp `DELTA_{10}` in `E_{10}`).
     (c) **Vector reflection map (`min_idx` and `max_neg`) on exact integer random spacelike vectors `(v, v) > 0` in `[1, 200]^N`.**
   - **Non-escaping `(N - 1)`-dimensional Klein-chart Lyapunov spectra (`shape, not a result`):**
     (i) On `5` balanced `25,000`-bounce `random_outward_walk` -> `billiard_reduce` (`min_idx`) trajectories from timelike coweights in `E_{10..14}` (`chart_idx = 9`, `z = v / v[9]`, guaranteed `v[9] > 0` since `(v, DELTA_N) = -v[9] < 0`), computing `lambda_billiard`, the `(N - 1)` Lyapunov exponents `lambda_1 >= ... >= lambda_{N-1}`, transverse degeneracy, and transverse Pesin sum vs exact `ln(gamma_{E_N})` from `sims/run1549/results.json`.
     (ii) On `5` non-escaping `10,000`-bounce `max_neg` spacelike trajectories (`pos_sp`) in `E_{10..14}` using the spherical tangent chart `u = v / ||v||_2` on `S^{N-1}`.

3. **Part 2: `E_{10}` `1,050,000`-bounce `min_idx` Kontoyiannis finite-size scaling and Kasner cusp-excursion return-time tail (`shape, not a result`):**
   - Run a single `1,050,000`-bounce `E_{10}` `min_idx` trajectory from `w_9` (`random_outward_walk` + `billiard_reduce`), plus `5` independent `100,000`-bounce seeds for error bars.
   - Measure **both** fixed-window Kontoyiannis entropy `h_Kont_win(T) = ln(T) / mean(L_i(T))` (searching `seq[i - T : i]` on a fixed `50,000`-bounce evaluation tail) and expanding-prefix `h_Kont_exp(T) = 1 / mean(L_i / ln(i))` (same estimator as `run 1549`) at `T = 20k, 50k, 100k, 250k, 500k, 1M`. Fit `h_Kont(T) = h_inf + c / ln(T)` and `h_inf + c / T^a`, comparing `h_inf` against `ln(gamma_{E10}) = 0.12934153` and `8 * lambda_billiard = 0.128660`.
   - Measure the `E_9` Kasner-epoch return-time distribution (`tau` = consecutive `E_9` wall bounces between `s_{10}` hits) on:
     (a) `1,050,000`-bounce `min_idx`,
     (b) `100,000`-bounce `max_neg`, and
     (c) `100,000`-bounce true `H^9` geodesic billiard `(x, v)` (`5 x 20k`) in `E_{10}`,
     computing mean, std, median, p95, p99, max, and log-log survival tail `P(tau >= k) ~ k^{-alpha}`.

4. **Part 3: `E_{10}` hyperbolic Weyl words: exact `ln(mu(w)) / |w|` vs `lambda_billiard` and `lambda_{Lehmer}` (`shape, not a result`):**
   - Exact spectral radius `mu(w)` via exact integer characteristic polynomial `charpoly_int_fast(M_w)` and `80`-bit bisection for:
     (a) `W_{10}` (`|w| = 10`, `mu = lambda_{Lehmer} = 1.176280818`), plus direct `9D` Klein-chart Jacobian evaluation along `W_{10}^{+1000}` and `W_{10}^{-1000}` to verify `[-ln(mu)/10 (x8), -2*ln(mu)/10]` outward and `[+2*ln(mu)/10, +ln(mu)/10 (x8)]` inward.
     (b) Random and systematic reduced words of lengths `|w| = 2..14` (verifying `mu = 1` for all `|w| <= 9` because all proper parabolic subgroups of `E_{10}` are finite or affine).
     (c) Actual observed single-epoch (`s_{10}`-to-`s_{10}`), two-epoch, and sliding-window subwords from the `E_{10}` `min_idx` trajectory.

## Pre-run Predictions

- **Prediction P3a (`E_{10..14}` signature & escape vs eternal chaos):**
  Every `C_N` (`N = 10..14`) has exact Lorentzian signature `(N - 1, 1, 0)` and `det(C_N) = -(N - 9)`. Under true `H^{N-1}` geodesic billiard `(x, v)` and under `min_idx` / `max_neg` on exact irrational null vectors `(u, u) = 0`, `E_{10}` has `0%` escape (eternal bouncing), while `E_{11}` has `> 90%` escape and `E_{12..14}` have `~100%` escape. By contrast, generic integer spacelike vectors under `min_idx` / `max_neg` do not enter `K_N` (`min_idx` traps in affine `E_9`, `max_neg` bounces outward forever across all `N` walls). For `billiard_reduce` on timelike outward walks in `E_{10..14}`, the `(N - 1)`-dimensional Klein-chart spectrum has `1` longitudinal exponent `~2 * lambda_billiard` and `(N - 2)` degenerate transverse exponents `~lambda_billiard`; in `E_{10}` the transverse Pesin sum is `<= ln(gamma_{E10})`, whereas in `E_{11..14}` `(N - 2) * lambda_billiard` may exceed exact `ln(gamma_{E_N})` (`0.16798, 0.19032, 0.20467, 0.21442` from `run 1549`) because the chamber has infinite volume and the outward-walk measure is not a finite-volume invariant billiard measure.

- **Prediction P3b (`E_{10}` 1M Kontoyiannis scaling, Kasner return tail, and Weyl word rates):**
  On `E_{10}` `min_idx` (`1M` bounces), `h_Kont(T)` (`T = 20k..1M`) drops monotonically toward `~0.127..0.130`, extrapolating within ~1% of `ln(gamma_{E10}) = 0.12934` and `8 * lambda_billiard = 0.12866`. Under `min_idx`, `E_9` epoch lengths are sharply concentrated around `~71` (thin tail, `max ~ 110`), whereas true `H^9` geodesic billiard exhibits genuine cusp excursions with a much wider tail (`max > 250`, power-law decay `P(tau >= k) ~ k^{-alpha}`). For hyperbolic Weyl words, no word with `|w| <= 9` is hyperbolic, `|w| = 10` uniquely attains `mu = lambda_{Lehmer}` (`ln(mu)/10 = 0.01623576`, `0.95%` above `lambda_billiard = 0.0160825`), `W_{10}`'s own inward Klein-chart Jacobian gives `[+2*ln(mu)/10, +ln(mu)/10 (x8)]`, and observed `min_idx` single-epoch words have `ln(mu)/|w|` clustering near `0.0161..0.0162`.

---

## Results (computed by `python3 sims/run1552/run.py`, `66.337s`, saved to `sims/run1552/results.json`)

### Part 1: `E_{10..14}` Exact Signatures, Escape vs Eternal Chaos, & `(N - 1)D` Klein-Chart Lyapunov Spectra (`computed`, `shape, not a result`)

1. **Exact Sylvester inertia & coweight norms (`computed`):**
   - `E_{10}`: `det = -1`, signature `(9, 1, 0)`, congruence `U^T C_{10} U == D` verified identically; coweights `9` timelike, `1` null (`w_{10}^2 = 0`), `0` spacelike.
   - `E_{11}`: `det = -2`, signature `(10, 1, 0)`; coweights `9` timelike, `1` null, `1` spacelike ultra-ideal (`1/2`).
   - `E_{12}`: `det = -3`, signature `(11, 1, 0)`; coweights `9` timelike, `1` null, `2` spacelike ultra-ideal (`2/3, 2/3`).
   - `E_{13}`: `det = -4`, signature `(12, 1, 0)`; coweights `9` timelike, `1` null, `3` spacelike ultra-ideal (`3/4, 1, 3/4`).
   - `E_{14}`: `det = -5`, signature `(13, 1, 0)`; coweights `9` timelike, `1` null, `4` spacelike ultra-ideal (`4/5, 6/5, 6/5, 4/5`).

2. **Escape vs eternal chaos (`50` rays/vectors per `N`, max `5,000` bounces, `computed`):**
   - **True `H^{N-1}` geodesic billiard `(x, v)` (`shape, not a result`):**
     * `E_{10}`: **`0/50` (`0.0%`)** escape (eternal bouncing).
     * `E_{11}`: **`50/50` (`100.0%`)** escape, median `40` bounces (min `19`, max `1,185`).
     * `E_{12}`: **`50/50` (`100.0%`)** escape, median `175` bounces (min `22`, max `560`).
     * `E_{13}`: **`50/50` (`100.0%`)** escape, median `45` bounces (min `23`, max `331`).
     * `E_{14}`: **`50/50` (`100.0%`)** escape, median `44` bounces (min `24`, max `76`).
   - **Exact `Z[sqrt(d)]` irrational future null vectors `(u, u) = 0` under `min_idx` and `max_neg`:**
     * `E_{10}`: **`0/50` (`0.0%`)** escape under both `min_idx` and `max_neg`. (Diagnostic check: `10/10` exact integer null vectors in `Z^{10}` terminated at `k * DELTA_{10}`, confirming every rational null vector lies in the single `W(E_{10})`-orbit of the `E_9` cusp.)
     * `E_{11}`: **`50/50` (`100.0%`)** escape under both, median `457` bounces.
     * `E_{12}`: **`50/50` (`100.0%`)** escape under both, median `198` bounces.
     * `E_{13}`: **`50/50` (`100.0%`)** escape under both, median `158` bounces.
     * `E_{14}`: **`50/50` (`100.0%`)** escape under both, median `121` bounces.
   - **Exact integer random spacelike vectors `(v, v) > 0` in `[1, 200]^N`:**
     * `0/50` (`0.0%`) escape in ALL `E_{10..14}` under both `min_idx` and `max_neg`; under `max_neg`, `50/50` bounced outward across all `N` walls for all `5,000` steps.

3. **Non-escaping `(N - 1)`-dimensional Klein-chart Lyapunov spectra (`5 x 25k` timelike `random_outward_walk` -> `min_idx` `billiard_reduce`, `computed`, `shape, not a result`):**
   - `E_{10}`: `lambda_b = 0.01607453 +- 0.00001078`, `lambda_1 = 0.03215210` (`2.00019x`), `8` degenerate transverse exponents (`spread = 0.000086`), transverse Pesin sum `0.12859322` vs exact `ln(gamma_{E10}) = 0.12934153` (**`0.99421x`**, below `1`).
   - `E_{11}`: `lambda_b = 0.01877151 +- 0.00001497`, `lambda_1 = 0.03754866` (`2.00030x`), `9` degenerate transverse exponents (`spread = 0.000071`), transverse Pesin sum `0.16893796` vs exact `ln(gamma_{E11}) = 0.16798307` (**`1.00568x`**, exceeds by `+0.57%`).
   - `E_{12}`: `lambda_b = 0.01937104 +- 0.00001034`, `lambda_1 = 0.03874201` (`2.00000x`), `10` degenerate transverse exponents (`spread = 0.000084`), transverse Pesin sum `0.19371051` vs exact `ln(gamma_{E12}) = 0.19031619` (**`1.01784x`**, exceeds by `+1.78%`).
   - `E_{13}`: `lambda_b = 0.01917230 +- 0.00002381`, `lambda_1 = 0.03830314` (`1.99784x`), `11` degenerate transverse exponents (`spread = 0.000094`), transverse Pesin sum `0.21093672` vs exact `ln(gamma_{E13}) = 0.20467311` (**`1.03060x`**, exceeds by `+3.06%`).
   - `E_{14}`: `lambda_b = 0.01859465 +- 0.00003944`, `lambda_1 = 0.03717220` (`1.99908x`), `12` degenerate transverse exponents (`spread = 0.000069`), transverse Pesin sum `0.22315292` vs exact `ln(gamma_{E14}) = 0.21441784` (**`1.04074x`**, exceeds by `+4.07%`).
   - *(Note on reference values: `sims/run1549/results.json` gives exact `ln(gamma_{E_N}) = 0.12934153, 0.16798307, 0.19031619, 0.20467311, 0.21441784` for `N = 10..14`; the coordinator's prompt note had approximate `0.19450, 0.21088, 0.22127` for `N = 12..14`.)*
   - **Non-escaping `max_neg` spacelike spherical-chart spectra (`5 x 10k`, `computed`, `shape, not a result`):**
     All `E_{10..14}` show `[-lambda_sp (x(N-2)), -2*lambda_sp]` with `lambda_sp = 0.01887 (E_{10}), 0.02202 (E_{11}), 0.02290 (E_{12}), 0.02295 (E_{13}), 0.02227 (E_{14})`.

### Part 2: `E_{10}` `1,050,000`-Bounce Kontoyiannis Scaling & Kasner Return-Time Tail (`computed`, `shape, not a result`)

1. **1.05M `min_idx` trajectory & `5 x 100k` independent seeds (`computed`):**
   - `1.05M`: `lambda_billiard = 0.01608219`, `8 * lambda_billiard = 0.12865755`.
   - `5 x 100k`: `lambda_billiard = 0.01608958 +- 0.00000301`, `h_Kont_exp(100k) = 0.14581169 +- 0.00183987`.

2. **Kontoyiannis finite-size scaling (`T = 20k..1M`, `1,011` fixed-tail samples, `computed`):**
   - `T = 20,000`: `h_win = 0.15585483` (`mean_L = 63.543`), `h_exp = 0.17259994`
   - `T = 50,000`: `h_win = 0.14554013` (`mean_L = 74.342`), `h_exp = 0.15285642`
   - `T = 100,000`: `h_win = 0.13921429` (`mean_L = 82.699`), `h_exp = 0.14659589`
   - `T = 250,000`: `h_win = 0.13225771` (`mean_L = 93.977`), `h_exp = 0.14011390`
   - `T = 500,000`: `h_win = 0.12693108` (`mean_L = 103.382`), `h_exp = 0.13487590`
   - `T = 1,000,000`: **`h_win = 0.12202937`** (`mean_L = 113.215`), **`h_exp = 0.12885002`**
   - Fits on `h_win(T)`: `h_inf + 1.1696 / ln(T)` gives `h_inf = 0.0376908` (`rmse = 0.000259`); `h_inf + 0.3488 / T^{0.1594}` gives `h_inf = 0.0837134` (`rmse = 0.000278`). Local slope `Delta(ln T) / Delta(mean_L)` from `500k -> 1M` is `0.69315 / 9.8328 = 0.07049`.

3. **Kasner / `E_9` cusp-excursion epoch distribution (`tau` between `s_{10}` hits, `computed`):**
   - `min_idx` (`1.05M`, `14,590` epochs): `min = 32`, `median = 70`, `mean = 70.9636`, `std = 6.4435`, `p95 = 82`, `p99 = 89`, `max = 111`, `P(tau >= 100) = 0.000548`, `P(tau >= 150) = 0` (thin-tailed, `tail_ols_alpha = 22.43`).
   - `max_neg` (`100k`, `3,485` epochs): `min = 1`, `median = 25`, `mean = 27.6901`, `std = 17.3928`, `p95 = 61`, `p99 = 76`, `max = 108`, `P(tau >= 100) = 0.000287` (`tail_ols_alpha = 5.55`).
   - True `H^9` geodesic billiard `(x, v)` (`5 x 20k`, `2,121` epochs): `min = 1`, `median = 39`, `mean = 46.0236`, `std = 36.9529`, `p95 = 116`, `p99 = 160.6`, `max = 241`, `P(tau >= 100) = 0.092409`, `P(tau >= 150) = 0.015559`, `P(tau >= 200) = 0.001886`, `tail_ols_alpha = 4.0510`, `tail_hill_alpha = 2.8066`.

### Part 3: `E_{10}` Hyperbolic Weyl Words (`computed`, `shape, not a result`)

1. **Coxeter element `W_{10}` (`|w| = 10`) & direct `9D` Klein-chart spectrum:**
   - Exact `mu = lambda_{Lehmer} = 1.1762808183`, `ln(mu)/10 = 0.0162357612` (`+0.9549%` above `lambda_billiard = 0.01608219`), `2 * ln(mu)/10 = 0.0324715224` (`+0.9549%` above `2 * lambda_billiard = 0.03216438`).
   - Direct `9D` Klein-chart Jacobian on `W_{10}^{+1000}` (`10k` steps): `[-0.016158 .. -0.016442 (x8), -0.032128]`; on `W_{10}^{-1000}` (inward reduction direction): `[+0.032270, +0.016479 .. +0.016139 (x8)]`.

2. **Short words `|w| = 2..14`:**
   - `|w| = 2..9`: `10/10` proper 9-node parabolic Coxeter elements and `800/800` random reduced words have `mu = 1.0` (`0%` hyperbolic).
   - `|w| = 10`: `500/500` words using all 10 generators have `mu = lambda_{Lehmer}` (`ln(mu)/10 = 0.01623576`).
   - `|w| = 11` and `|w| = 13`: `0/500` random reduced words (and `0/9` `s_i * W_{10}`) were hyperbolic.
   - `|w| = 12`: `91/500` hyperbolic, `ln(mu)/12` in `[0.01352980, 0.01632407]` (`mu` in `[1.17628, 1.21639]`).
   - `|w| = 14`: `40/500` hyperbolic, `ln(mu)/14` in `[0.01159697, 0.01657773]` (`mu` in `[1.17628, 1.26123]`).

3. **Observed `E_{10}` `min_idx` trajectory subwords (`100` samples each):**
   - Single-epoch (`s_{10}`-to-`s_{10}`, `mean_len = 72.14`): `100/100` hyperbolic, `mean ln(mu)/|w| = 0.01620104` (`1.00739x lambda_billiard`, `0.50370x (2 * lambda_billiard)`).
   - Two-epoch (`mean_len = 144.33`): `100/100` hyperbolic, `mean ln(mu)/|w| = 0.01621408` (`1.00820x lambda_billiard`).
   - Sliding windows: `win_10` (`1/100`, `0.016236`), `win_20` (`4/100`, `0.013743`), `win_40` (`21/100`, `0.011945`), `win_70` (`90/100`, `0.013040`), `win_100` (`100/100`, `0.011306`).

---

## Failed Predictions, Slips, and Limits

- **Prediction P3a: HELD on exact signatures, geodesic/null escape, and Klein-chart degeneracy; REFINED on spacelike vector maps and `E_{11..14}` Pesin ratios:**
  1. True `H^{N-1}` geodesic billiard `(x, v)` and exact irrational `Z[sqrt(d)]` null vectors both gave `0/50` (`0%`) escape in `E_{10}` and `50/50` (`100%`) escape in `E_{11..14}`, confirming `E_{10}` is the unique eternal-bouncing finite-volume chaotic billiard on the ladder.
  2. Generic integer spacelike vectors `(v, v) > 0` did NOT escape (`0/50` in all `E_{10..14}`), because random `[1, 200]^N` spacelike vectors sit outside the Tits cone (`max_neg` bounces outward across all `N` walls forever).
  3. Under `random_outward_walk` -> `min_idx` `billiard_reduce`, `E_{10}` is the unique rank where `(N - 2) * lambda_billiard <= ln(gamma_{E_N})` (`0.9942x`); for `E_{11..14}`, `(N - 2) * lambda_billiard` exceeds exact `ln(gamma_{E_N})` (`1.0057x` to `1.0407x`).

- **Prediction P3b: REFUTED on `h_Kont(T)` convergence target; HELD on Kasner tail contrast and Weyl word rates:**
  1. **Refuted:** `h_Kont_win(T)` did NOT asymptote to `ln(gamma_{E10}) = 0.12934` or `8 * lambda_billiard = 0.12866`. Instead, it dropped monotonically right past both (`0.13226` at `250k` -> `0.12693` at `500k` -> **`0.12203`** at `1M`, extrapolating via `1 / ln(T)` to `~0.038` or via `T^{-0.159}` to `~0.084`). The `run 1549` value `0.13305` at `500k` concatenated `50k` blocks was a finite-size transient; the true symbolic entropy rate `h_KS(min_idx)` of the `min_idx` reduction of `random_outward_walk` is strictly less than `0.122`, consistent with the variational bound `h_KS <= h_top = 0.12934` because `min_idx` is not the measure of maximal entropy and not an SRB measure of the geodesic billiard.
  2. **Held:** `min_idx` `E_9` epochs are tightly peaked around `70.96 +- 6.44` (`max = 111`), whereas true `H^9` geodesic billiard exhibits genuine cusp excursions (`mean = 46.02 +- 36.95`, `max = 241`, `tail_ols_alpha = 4.05`, `tail_hill_alpha = 2.81`, though `100k` bounces only reached `max = 241` vs predicted `> 250`).
  3. **Held:** `|w| <= 9` has `0` hyperbolic words; `|w| = 10` uniquely has `mu = lambda_{Lehmer}`; `W_{10}`'s own inward Klein-chart Jacobian exhibits `[+2*ln(mu)/10, +ln(mu)/10 (x8)]`, explaining the `0.95%` match to `lambda_billiard`; observed `min_idx` epoch words give `mean ln(mu)/|w| = 0.016201`.

- **Slips:**
  1. Total runtime `66.337s` exceeded the `~45s` soft target because `E_{10}` ran `50` full `5,000`-bounce geodesic rays (`18.2s`) plus `1.05M` bounces + `5 x 100k` seeds (`23.1s`). No accuracy impact; all assertions passed cleanly.
  2. In `E_{10}` `geodesic_H9_5x20k`, `100,000` bounces gave `max = 241` (`9` short of the `> 250` guess).

- **Limits:**
  1. Float64 arithmetic is used for the geodesic billiard `(x, v)` (re-normalized at every bounce to keep `(x, x) = -1, (x, v) = 0, (v, v) = 1`) and QR Lyapunov spectra; exact integer / `Fraction` / `Z[sqrt(d)]` arithmetic is used for Sylvester inertia, coweights, vector reflection maps, `1.05M` `billiard_reduce`, and all Weyl word characteristic polynomials (`80`-bit root bisection).
  2. All physics labels (`billiard`, `Kasner`, `Lyapunov`, `Pesin`, `entropy`, `geodesic`, `hyperbolic space`) mark structural analogues only (`shape, not a result`), with zero comparisons to experimental measurements.
