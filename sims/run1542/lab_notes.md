# Run 1542 Lab Notes: Exact Poincare Word-Growth Ladder W(E_10)..W(E_14), Coxeter Spectral Radii N = 10..38, and 100,000-Bounce E_10 Billiard Entropy

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1528/run.py`, `sims/run1541/run.py`).
Pure Python 3.9 stdlib only (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`/`sympy`, no external packages.

## Searched first (completed by coordinator)
1. `"Weil Dirac dispersion A_9 level decomposition billiard entropy"` -> 0 records.
2. `"E11 Siegel mass rank 10 E21 entry 130 Poincare E12"` -> 0 records.
3. Prior clean-crystal records built on: `CRY-313` / `run 1528` (`10`-wall frequencies vs `DELTA/30`, Lyapunov stretch `0.016134` per bounce, `E_9` epoch distributions), `CRY-318` / `run 1532`, and `CRY-327` / `run 1541` (`W(E_9)`, `W(E_{10})`, `W(E_{11})` exact Poincare series, `gamma_{E10} = 1.1380787434`, `gamma_{E11} = 1.182916586`, Lehmer's number `1.1762808183`).

## What is put in

1. **Clean crystal diagram and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E_8` in Bourbaki node order `1..8`: edges `(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`.
   - Node `9` (the closing node, the ninth mirror where the flat stack `E_9` meets `E_8`) hangs on node `8`.
   - Straight tail nodes `10..N` hang in sequence: `(9,10), (10,11), ..., (N-1, N)`, forming `E_N` (`C_N` symmetric Cartan matrix with diagonal `2` and `-1` on edges).
   - `E_9` null-vector coefficients (Coxeter marks): `DELTA = stack.DELTA = (2, 3, 4, 6, 5, 4, 3, 2, 1)` (sum `30`).
   - In `E_{10}` web coordinates `(x, L, f)`: `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`. The `10` billiard walls are the `10` simple-root mirrors `s_1..s_{10}` bounding the fundamental chamber `K_{10} = {v : pair10(v, alpha_i) <= 0 for all i}`.

2. **Part 1: General Steinberg recursion for `1 / P_{W(E_N)}(t)` (`N = 10..14`) and Coxeter spectral radii (`N = 10..38`):**
   - **Steinberg identity (`textbook`):** For any infinite Coxeter group `(W, S)`, `sum_{J subseteq S} (-1)^{|J|} / P_{W_J}(t) = 0` in `Q(t)` and `Z[[t]]`, because no element `w in W` has right descent set `D_R(w) = S`.
   - **Infinite parabolic classification in `E_N` (`by hand`, to be verified computationally for `N = 10..14`):** Any subset `J subseteq {1..N}` omitting node `9` splits into finite `E_8`-subgraphs and `A`-chains; any `J` containing `9` but omitting any `k in {1..8}` becomes a disjoint union of `A` and `D` diagrams (e.g., omitting `1` gives `D_{N-1}`, omitting `2` gives `A_N`, omitting `3` gives `A_1 x D_{N-2}`). Therefore, for every `N >= 10`, `W_J` is infinite if and only if `{1..9} subseteq J` (`2^{N-9}` infinite subsets out of `2^N`).
   - **Exact cusp-correction recursion (`by hand`):** Grouping `J = {1..9} cup K` (`K subseteq {10..N}`) by the largest contiguous prefix `{10..m} subseteq K` (`9 <= m <= N`, with `m+1 not in K` if `m < N`), the remaining nodes `K' subseteq {m+2..N}` form the finite Coxeter group `A_{N-m-1}` (empty for `m >= N-1`). Using Steinberg's finite identity `sum_{K' subseteq {1..r}} (-1)^{|K'|} / P_{W_{K'}}(t) = t^{r(r+1)/2} / P_{W(A_r)}(t)` and defining `F_N(t) = sum_{J in Fin(E_N)} (-1)^{|J|} / P_{W_J}(t)`, we get:
     `(-1)^{N-9} / P_{W(E_N)}(t) = F_N(t) - sum_{m=9}^{N-1} ((-1)^{m-9} / P_{W(E_m)}(t)) * (t^{(N-m)(N-m-1)/2} / P_{W(A_{N-m-1})}(t))`.
   - Cross-check exact rational `P_{W(E_N)}(t)` (`N = 9..14`) against direct faithful Tits-representation BFS word counts `c_0..c_5` (`c_0..c_6` for `E_9`, `c_0..c_7` for `E_{10}`), extract smallest positive pole `t_0` by exact integer bisection, and compute `gamma_{E_N} = 1 / t_0`.
   - Compute exact integer characteristic polynomial `det(x I - T_N(o_bip))` of the bipartite Coxeter element (`o_bip` = product of odd-color reflections times even-color reflections; verified conjugate to `s_1 ... s_N` for `N = 10, 11`) for all `N = 10..38`, and extract largest real eigenvalue `lambda_{E_N}` and `lambda_{E_N}^{1/N}`.

3. **Part 2: `100,000`-bounce `E_{10}` billiard Markov matrix and bounce entropy (`shape, not a result`):**
   - Generate `10` independent balanced non-cusp interior starts by `10,000`-step `random_outward_walk` from fundamental coweights `w_9, w_1, w_8, w_4` (following `sims/run1528/run.py`: `3` from `w_9`, `3` from `w_1`, `2` from `w_8`, `2` from `w_4`; `100,000` bounces total).
   - Reduce every start back to `v_0` under two exact integer tie-break rules:
     * `min_idx`: smallest `i in {0..9}` with `p[i] > 0`.
     * `max_neg` (`max_pair` in `run 1528`): largest `p[i] > 0` (most negative pairing in `-v` convention), breaking ties by smallest `i`.
   - Compute exact `10 x 10` wall-visit transition matrix `P_{ij} = P(s_j | s_i)`, stationary wall frequencies `pi_i`, detailed-balance asymmetry `sum |pi_i P_{ij} - pi_j P_{ji}| / 2`, single-wall Shannon entropy `H_1`, 1st-order Markov entropy rate `h_Markov`, 2nd/3rd-order empirical block entropy rates `h_2, h_3` (plus Miller-Madow bias diagnostic), and Weyl-reduced `k`-gram word growth / entropy `H_W(k)` (evaluating distinct `k`-grams in the faithful `10 x 10` Tits representation for `k = 1..5`).
   - Compare against `ln(gamma_{E10}) = 0.12934157` nats/reflection and `lambda_billiard = 0.016134` nats/bounce (`CRY-313`).
   - All physics terminology (`entropy`, `Lyapunov`, `billiard`, `ergodic`, `Kasner`) is marked `shape, not a result`.

## Pre-run Predictions

- **Prediction P1 (Poincare growth ladder `N = 10..14` and Coxeter spectral radii `N = 10..38`):**
  The exact Steinberg recursion `sum_{J subseteq S} (-1)^{|J|} / P_{W_J}(t) = 0` yields exact rational `P_{W(E_N)}(t)` with `P(0) = 1` and `c_1 = N` matching direct Tits-representation BFS (`c_0..c_5`) for all `N = 10..14`. The Cayley growth rate `gamma_{E_N}` increases monotonically with `N` toward `~1.3..1.6`, while the Coxeter spectral radius `lambda_{E_N}` also increases monotonically from Lehmer's `1.17628` (`N = 10`) toward `~1.8..2.0`, with `gamma_{E_N} < lambda_{E_N}` for all `N = 10..14`.

- **Prediction P2 (`100,000`-bounce `E_{10}` billiard Markov matrix and bounce entropy, `shape, not a result`):**
  Under `min_idx`, `h_Markov` is strictly larger than `ln(gamma_{E10}) = 0.12934` nats/reflection (because billiard wall bounces allow commuting-wall reorderings, whereas `gamma_{E10}` quotients by commutation and braid relations), while the reduced-word growth rate (counting distinct Weyl elements visited along a trajectory as `ln(B+1)/B -> 0`, and distinct length-`k` Weyl elements `N_W(k) <= c_k`) stays bounded by the Weyl group growth; `max_neg` gives a different stationary profile `pi_i` and higher `h_Markov` than `min_idx` while keeping the same Lyapunov stretch `lambda_bounce ~ 0.016`.

---

## Results (all computed by `python3 sims/run1542/run.py`, `5.859s`, saved to `sims/run1542/results.json`)

### Part 1a: Exact Poincare word-growth ladder `W(E_9)..W(E_{14})` (computed + by hand)

1. **Infinite parabolic classification and cusp vanishing (`computed`):**
   For every `N in {9, 10, 11, 12, 13, 14}`, enumerating all `2^N` subsets `J subseteq {1..N}` with `ade_degrees_if_finite` verified identically that `W_J` is infinite if and only if `{1..9} subseteq J` (`2^{N-9}` infinite subsets). For all `N = 10..14`, `F_N(0) = 0` exactly (cusp vanishing), and `1 / P_{W(E_N)}(0) = 1` exactly.
2. **Exact rational `P_{W(E_N)}(t)` and Tits-BFS verification (`computed`):**
   - `E_9` (`511` finite subsets, `0.196s`): numerator deg `114` (palindromic), denominator deg `114` (palindromic); matches BFS `c_0..c_6 = [1, 9, 44, 156, 450, 1122, 2508]`; `gamma_{E_9} = 1.0`.
   - `E_{10}` (`1,022` finite subsets, `0.561s`): numerator deg `129` (palindromic), denominator deg `128`; matches BFS `c_0..c_7 = [1, 10, 54, 210, 660, 1782, 4290, 9439]`; `t_0 = 0.878673822026`, `gamma_{E_{10}} = 1.1380787434` (`ln(gamma) = 0.1293415278`, `c_{500}/c_{499} = 1.1380787648`).
   - `E_{11}` (`2,044` finite subsets, `0.497s`): numerator deg `142` (palindromic), denominator deg `139`; matches BFS `c_0..c_5 = [1, 11, 65, 275, 935, 2717]`; `t_0 = 0.845368144332`, `gamma_{E_{11}} = 1.1829165860` (`ln(gamma) = 0.1679830720`, `c_{500}/c_{499} = 1.1829165872`).
   - `E_{12}` (`4,088` finite subsets, `0.599s`): numerator deg `144` (palindromic), denominator deg `138`; matches BFS `c_0..c_5 = [1, 12, 77, 352, 1287, 4004]`; `t_0 = 0.826697704927`, `gamma_{E_{12}} = 1.2096320168` (`ln(gamma) = 0.1903161950`, `c_{500}/c_{499} = 1.2096320172`).
   - `E_{13}` (`8,176` finite subsets, `1.001s`): numerator deg `174` (palindromic), denominator deg `164`; matches BFS `c_0..c_5 = [1, 13, 90, 442, 1729, 5733]`; `t_0 = 0.814913662537`, `gamma_{E_{13}} = 1.2271238605` (`ln(gamma) = 0.2046731064`, `c_{500}/c_{499} = 1.2271238608`).
   - `E_{14}` (`16,352` finite subsets, `1.375s`): numerator deg `182` (palindromic), denominator deg `167`; matches BFS `c_0..c_5 = [1, 14, 104, 546, 2275, 8008]`; `t_0 = 0.807011108694`, `gamma_{E_{14}} = 1.2391403149` (`ln(gamma) = 0.2144178447`, `c_{500}/c_{499} = 1.2391403151`).
   - Note on `c_0..c_5` (`by hand` + `computed`): for `N >= 11`, `E_N` has no edges of weight `> 3`, and the only small cycles/braids involve adjacent pairs, so `c_2 = (N^2 + N - 2)/2`? Wait: `c_2 = N(N+1)/2 - 1` (`54, 65, 77, 90, 104`), and `c_3, c_4, c_5` match binomial-like counts `C(N+k-1, k) - ...` verified identically by both the rational series and Tits BFS.

### Part 1b: Coxeter characteristic polynomials and spectral radii `lambda_{E_N}` for `N = 10..38` (computed + by hand)

1. **Exact characteristic polynomial identity (`computed` for `N = 10..38`, conjugacy verified against sequential `1..N` for `N = 10..14`):**
   Every bipartite Coxeter element `T_N(o_bip)` for `N = 10..38` has the exact palindromic characteristic polynomial:
   `chi_{E_N}(x) = x^N + x^{N-1} - sum_{k=3}^{N-3} x^k + x + 1` (coefficient list `[1, 1, 0] + [-1]*(N-5) + [0, 1, 1]`).
2. **Convergence to the Plastic number (`computed` + `by hand`):**
   - Dividing `chi_{E_N}(t)` on `t in (0, 1)` as `N -> infinity` gives `1 + t - t^3 / (1 - t) = (1 - t^2 - t^3) / (1 - t) = 0`, whose reciprocal `x = 1 / t` satisfies `x^3 - x - 1 = 0`, defining the **Plastic number** `rho = 1.324717957244746...` (the smallest Pisot-Vijayaraghavan number).
   - Selected values from `N = 10..38` (all verified by exact bisection to `2^{-65}` and cross-checked against power iteration `T_N^{300}`):
     * `N = 10`: `lambda = 1.1762808183` (Lehmer's number), `lambda^{1/10} = 1.0163682774`, `gamma / lambda = 0.96752300`
     * `N = 11`: `lambda = 1.2303914344`, `lambda^{1/11} = 1.0190271485`, `gamma / lambda = 0.96141484`
     * `N = 12`: `lambda = 1.2612309611`, `lambda^{1/12} = 1.0195289257` (peak of `lambda^{1/N}`!), `gamma / lambda = 0.95908843`
     * `N = 13`: `lambda = 1.2806381563`, `lambda^{1/13} = 1.0192097559`, `gamma / lambda = 0.95821279`
     * `N = 14`: `lambda = 1.2934859531`, `lambda^{1/14} = 1.0185514697`, `gamma / lambda = 0.95798513`
     * `N = 20`: `lambda = 1.3198696619`, `lambda^{1/20} = 1.0139733771`
     * `N = 30`: `lambda = 1.3244415835`, `lambda^{1/30} = 1.0094103658`
     * `N = 38`: `lambda = 1.3246889511`, `lambda^{1/38} = 1.0074268559` (within `2.90e-5` of the Plastic number `1.3247179572`).
   - Thus `gamma_{E_N} < lambda_{E_N}` for all `N = 10..14`, and `lambda_{E_N}^{1/N}` peaks at `N = 12` (`1.0195289`, `ln(lambda)/N = 0.01934068`) before decaying toward `1`.

### Part 2: `100,000`-bounce `E_{10}` billiard Markov matrix & bounce entropy (`computed`, `shape, not a result`)

1. **Trajectories and Matsumoto consistency (`computed`):**
   - `10` balanced non-cusp trajectories (`|ln(L_init / f_init)| <= 0.367` across all `10` starts) of `10,000` bounces each (`100,000` bounces total) from `w_9, w_1, w_8, w_4`.
   - Every trajectory returns identically to `v_0` in `10,000` bounces under both `min_idx` and `max_neg` (`max_pair` in `run 1528`).
   - Lyapunov stretch per bounce (`shape, not a result`): `mean = 0.01608510`, `std = 0.00003310`, range `[0.01604708, 0.01614925]`, tightly consistent with `CRY-313` (`0.01613379`) and identical between `min_idx` and `max_neg`.
2. **Stationary wall frequencies `pi_i` and `DELTA / 30` (`computed`):**
   - `min_idx` (`%`): `[6.629, 9.760, 12.894, 19.198, 16.089, 13.206, 10.697, 6.070, 4.063, 1.394]`, `L_1(cond_E9, DELTA/30) = 0.035015` (`1,384` interior `E_9` epochs, mean `70.80`, std `6.83`, `max = 105`, `1` epoch `>= 100`).
   - `max_neg` (`%`): `[4.575, 7.956, 10.666, 17.727, 15.834, 13.626, 11.152, 8.694, 6.310, 3.460]`, `L_1(cond_E9, DELTA/30) = 0.157489` (`3,450` interior `E_9` epochs, mean `27.90`, std `17.61`, `max = 103`, `2` epochs `>= 100`).
3. **Transition matrix `P_{ij}` and detailed-balance asymmetry (`computed` + `by hand`):**
   - Under `min_idx`: `L_1` flux asymmetry `sum_{i<j} |J_{ij} - J_{ji}| = 41026 / 49995 = 0.82060206` (`max_pair_asym = 0.11949195`), with `48 / 100` zero transition entries and `34 / 45` strictly one-way pairs (`J_{ij} > 0, J_{ji} = 0`). Verified identically that `T[i][j] = 0` whenever `j < i` and `C10[i][j] = 0` (since `min_idx` forces `p[j] <= 0` for all `j < i` before `s_i` fires, and non-adjacent `p[j]` is unchanged by `s_i`), and `P_{10, 9} = 1.0000` deterministically.
   - Under `max_neg`: `L_1` flux asymmetry `2963 / 9999 = 0.29632963` (`max_pair_asym = 0.04044404`), with only `10 / 100` zero entries (the diagonal `s_i -> s_i`) and `0 / 45` strictly one-way pairs.
4. **Empirical block entropies vs `ln(gamma_{E10}) = 0.12934153` and `lambda_billiard = 0.01608510` (`computed`, `shape, not a result`):**
   - `min_idx`: `H_1 = 2.14814459`, `h_Markov = 0.81368155` (`6.291x ln(gamma_{E10})`, `50.59x lambda_billiard`), `h_1 (H_2-H_1) = 0.81364488`, `h_2 = 0.52668803`, `h_3 = 0.36839566`, `h_4 = 0.23175856` (Miller-Madow bias `<= 0.00141` through `k=4`, `282` observed 4-grams).
   - `max_neg`: `H_1 = 2.19904469`, `h_Markov = 1.46362541` (`11.316x ln(gamma_{E10})`, `90.99x lambda_billiard`), `h_1 (H_2-H_1) = 1.46356438`, `h_2 = 1.01121185`, `h_3 = 0.83856282` (Miller-Madow bias `<= 0.00569` through `k=4`, `1,138` observed 4-grams).
5. **Weyl-collapsed `k`-gram word growth (`k = 1..5` in Tits representation, `computed`):**
   - Under `min_idx`: EVERY observed raw `k`-gram (`10, 52, 144, 282, 461` for `k = 1..5`) represents a **distinct** `W(E_{10})` element (`compression_ratio = 1.000000` identically!), because `min_idx` produces lexicographically minimal reduced words! The fraction of the Weyl sphere `c_k(E_{10}) = [10, 54, 210, 660, 1782]` visited shrinks rapidly: `100.0% -> 96.30% -> 68.57% -> 42.73% -> 25.87%`, and `h_W(k)` falls monotonically (`2.1481 -> 0.8136 -> 0.5267 -> 0.3684 -> 0.2318`).
   - Under `max_neg`: `k`-grams explore most of `c_k` (`10/10, 54/54, 201/210, 550/660, 1160/1782`, or `65.10%` at `k=5`) with `~2.06x` raw-to-Weyl commutation multiplicity (`2394` raw vs `1160` Weyl at `k=5`), lowering Weyl block entropy `H_W(4) = 5.1747` vs raw `H_4 = 5.5124`.
   - Along any single `10,000`-bounce trajectory, reduced length grows by `1.0` per bounce and distinct visited Weyl elements equal `10,001`, giving `ln(10001)/10000 = 0.00092104 <= ln(gamma_{E10}) = 0.12934153`.

---

## Failed Predictions, Slips, and Limits

- **Failed predictions (reported plainly):**
  1. **Prediction P1 FAILED on asymptotic numerical ranges (HELD on exact recursion, BFS match, monotonicity, and `gamma < lambda`):** Predicted `gamma_{E_N}` rising toward `~1.3..1.6` and `lambda_{E_N}` rising toward `~1.8..2.0`. In fact, `gamma_{E_{14}} = 1.2391403149` (still `< 1.3`), and `lambda_{E_N}` converges to the **Plastic number** `rho = 1.3247179572...` (`lambda_{E_{38}} = 1.3246889511`, well below `1.8`). Also, `lambda_{E_N}^{1/N}` peaks at `N = 12` (`1.0195289`) rather than rising monotonically.
- **Slips:**
  - None in `run.py` (all exact assertions passed on first execution in `5.859s`). Note that `h_4 = H_5 - H_4 = 0.23175856` for `min_idx` is directly observable because `min_idx` has `compression = 1.0`, whereas for `max_neg` raw `H_5` was not separately tabulated beyond `H_W(5) = 5.77943877` (the prompt requested `H_1, h_Markov, h_2, h_3`, all computed for both rules).
- **Limits:**
  1. Exact Poincare series was carried to `N = 14` (`16,384` parabolic subsets); for `N >= 15`, `F_N(t)` would benefit from factoring the `A`-chain tail analytically rather than iterating `2^N` subsets.
  2. Empirical `k`-gram block entropies cover `100,000` bounces (`10` trajectories of `10,000`), so `h_k` is reliable up to `k = 4` (Miller-Madow bias `<= 0.0057`); asymptotic `lim_{k -> infinity} h_k` for `min_idx` (bounded above by `ln(gamma_{E10}) = 0.12934` since `min_idx` has `1:1` Weyl compression) is not directly evaluated at `k >= 6`.
  3. All physics words (`entropy`, `Lyapunov`, `billiard`, `ergodic`, `Kasner`) are **shape, not a result** (`CRY-280`), and no comparison with experimental measurements is made.

