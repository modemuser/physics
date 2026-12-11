# Lab Notes: Run 1560 (Wave 17C)

**Date:** 2026-11-28
**Script:** `sims/run1560/run.py`
**Output:** `sims/run1560/results.json`
**Runtime:** `52.094s` (`python3` 3.9.6, clean crystal stdlib only)
**Standing:** Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1549/run.py`, `sims/run1552/run.py`, `sims/run1555/run.py`). Physics labels (`geodesic`, `billiard`, `Kasner`, `entropy`, `Lyapunov`, `Pesin`) are structural analogues only (`shape, not a result`), with zero comparisons to experimental measurements.

---

## Searched first (from coordinator)

- `registry.py find SO32 finite order 31 Clifford Salem ShortLex geodesic` -> 1 record (`CRY-341`), `seen.py` -> 0 lines.
- `registry.py find exponential Koide modular residue Poincare pole Selberg` -> 0 records, `seen.py` -> 0 lines.
- Builds on Wave 16B (`sims/run1555`, `notes/atlas-stack-web/e10-geodesic-500k-entropy-lyapunov-and-odd-hyperbolic-words.md`) and `CRY-341` (`sims/run1552`).

---

## What is put in

1. **Part 1 (True `H^9` geodesic billiard canonicalization and Kontoyiannis scaling, `225,000` bounces):**
   - Put in: `C10 = stack.C10`, `x0_f` from `sum_{i=1}^9 w_i / ||...||`, initial unit tangent `v0` (`seed = 155501`), `run_geodesic_billiard_fast` (`gs_interval = 50`).
   - Five symbolic representations of the exact same `225,000`-bounce trajectory:
     1. `1_raw_geodesic`: raw bounce sequence (`225,000` bounces).
     2. `2_commutation_sorted`: exact global lexicographically minimal trace-monoid normal form (Cartier-Foata / trace-monoid canonicalization without braid moves, computed via Kahn's topological sort picking the globally minimum available generator on the exact non-commuting precedence DAG).
     3. `3_epoch_1_shortlex`: exact `min_idx` Coxeter ShortLex reduction of each `E_9` Kasner epoch (`s_{10}` hits kept fixed as epoch boundaries).
     4. `4_epoch_5_block_shortlex`: exact `min_idx` Coxeter ShortLex reduction over consecutive `5`-epoch blocks (`5` epochs plus their `s_{10}` hits reduced together as a single `W(E_{10})` word).
     5. `5_global_shortlex`: exact `min_idx` Coxeter ShortLex reduction of the full `225,000`-bounce `W(E_{10})` group element `M_{seq}(v_in)`.

2. **Part 2 (Exhaustive `|w| = 11` obstruction, deep `|w| = 13` search, and Salem spectrum at `|w| = 10, 12, 14, 15, 16, 17`):**
   - Put in: `stack.C10`, exact integer reflection matrices, `tr(M^{32})` screening, exact 1-matmul / 2-matmul characteristic polynomials (cross-checked against `charpoly_int_fast` on 20 odd + 20 even words), cyclotomic factorization, and exact Coxeter/cyclic minimal length via `min_idx` reduction.

---

## Pre-run Predictions

- **Prediction P3a (ShortLex solves the `1.625` vs `0.128` Kontoyiannis gap):**
  Commutation-sorting alone (`commutation_sorted`) will drop `h_Kont_geo` dramatically (from `~1.625` down into `~0.6..0.9`), and exact epoch / multi-epoch / global Coxeter ShortLex (`min_idx`) will drop `h_Kont_geo` all the way down into the `~0.12..0.15` band right next to `8 * <l_geo> = 0.12775` and `ln(gamma_{E10}) = 0.12934`.
- **Prediction P3b (`|w| = 11` tree obstruction, `|w| = 13` test, and `|w| = 12..17` Salem diversity):**
  Either `|w| = 13` stays `0` across `100,000+` structured tests (and the exhaustive `|w| = 11` charpoly/length census uncovers the exact tree/trace/parabolic obstruction explaining why `|w| = 11` had `0 / 15,309`), OR we catch a rare `|w| = 13` odd hyperbolic hit; and across `|w| = 12, 14, 15, 16, 17`, `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.280638`) is NOT the only odd Salem polynomial at `|w| = 15, 17` once `35,000+` words are sampled.

---

## Results

### Part 1: Geodesic ShortLex and Commutation-Sorting (`225,000` bounces, `shape, not a result`)
- Geodesic stability: `|(x,x)+1| <= 5.40e-14`, `|(v,v)-1| <= 2.63e-14`, `|(x,v)| <= 3.16e-14`; `<l_geo> = 0.01596603`, `8 * <l_geo> = 0.12772822`, `ln(gamma_{E10}) = 0.12934153`.
- Exact geometric invariance: `0` letters shortened in `epoch_1_shortlex` (`4,798` epochs), `0` shortened in `epoch_5_block_shortlex` (`960` blocks), and `0` shortened in `global_shortlex` (`exact_coxeter_length = 225,000`), confirming that the continuous `H^9` geodesic crosses `225,000` distinct hyperplanes without backtracking or braid reduction.
- Note on `commutation_sorted`: greedy adjacent swapping `{ b a -> a b | a < b, [a,b]=0 }` is NOT confluent on `E_{10}` (example `[9, 4, 8]` has local minima `[4, 9, 8]` and `[9, 8, 4]`), so Kahn's min-generator topological sort on the exact precedence DAG was used and verified (`apply_word` matched identically, `83.7453%` of positions shifted, mean displacement `4.2342`, max `78`).
- Scaling table across all 5 encodings (`T = 10k -> 200k`, fixed-window evaluation on `[200000, 224500]`):
  1. `1_raw_geodesic`: `comm = 58.77%`, `V_7 = 154,185`, `h_6 = 0.8240`, `h_Kont_win(10k -> 200k) = 1.61359 -> 1.63799` (`mean_L = 5.71 -> 7.45`), log fit `h_inf = 1.7587`.
  2. `2_commutation_sorted`: `comm = 24.61%`, `V_7 = 10,090`, `h_6 = 0.7943`, `h_Kont_win(10k -> 200k) = 0.87182 -> 0.83294` (`mean_L = 10.56 -> 14.65`), log fit `h_inf = 0.7151`.
  3. `3_epoch_1_shortlex`: `comm = 31.33%`, `V_7 = 11,114`, `h_6 = 0.5226`, `h_Kont_win(10k -> 200k) = 0.49344 -> 0.44958` (`mean_L = 18.67 -> 27.15`), log fit `h_inf = 0.3085`.
  4. `4_epoch_5_block_shortlex`: `comm = 26.83%`, `V_7 = 5,310`, `h_6 = 0.3294`, `h_Kont_win(10k -> 200k) = 0.29362 -> 0.26843` (`mean_L = 31.37 -> 45.47`), log fit `h_inf = 0.1914`; `s_{10}` count drops from `4,797` to `3,053` via `s_9 s_{10} s_9 <-> s_{10} s_9 s_{10}` braid moves.
  5. `5_global_shortlex`: `comm = 25.54%`, `V_7 = 1,113` (`138.5x` reduction), `h_6 = 0.23160` (`h_6_mm = 0.23236`), `h_Kont_win(10k -> 200k) = 0.21463 -> 0.19496` (`mean_L = 42.91 -> 62.61`), `h_Kont_exp(10k -> 200k) = 0.22944 -> 0.19934` (`mean_L = 37.04 -> 56.81`); log `1/ln(T)` extrapolations give `h_inf = 0.14077425` (fixed-window, `rmse = 0.001729`) and `h_inf = 0.10850121` (expanding-prefix, `rmse = 0.002673`). Conditional `E_9` wall frequencies converge to `DELTA / 30` with `L1 = 0.024301` (vs `0.050857` raw).

### Part 2: `|w| = 11` Obstruction, `|w| = 13` Deep Search, and `|w| = 10..17` Salem Census
- **`|w| = 11` exhaustive (`15,309` cyclically reduced classes):**
  - `0 / 15,309` hyperbolic; **only `3` distinct characteristic polynomials** across all `15,309` classes:
    1. `Phi_1^3 Phi_2 Phi_3 Phi_5` (`11,664 = 16 * 729` classes, parabolic infinite order, `E_9`-type).
    2. `Phi_1 Phi_2 Phi_{16}` (`2,916 = 4 * 729` classes, finite order `16`, `D_9`-type).
    3. `Phi_1 Phi_2 Phi_5 Phi_{10} = x^{10} - 1` (`729` classes, finite order `10`, `A_9`-type).
  - Even though `12,277` classes have `cyclic_min_len == 11` under single-letter conjugation + cyclic shifts (and multi-step conjugacy BFS up to depth 4 verified `[4, 5, 4, 10, 9, 8, 7, 6, 3, 1, 2]` stays at length 11 across `526` states), every `w = s_r u s_r v` rewrites as `(s_r u s_r) v`: a `9`-reflection product in the `9` linearly independent roots `{ s_r(alpha_i) : i in Lset } U { alpha_j : j in Rset }`, whose Gram matrix is the Cartan matrix of the `9`-node contracted tree `E_{10} / (r, a)` (`A_9`, `D_9`, or `E_9`, verified exhaustively for `r = 4` by lone neighbor `2 -> A_9`, `3 -> D_9`, `5 -> E_9`). All three are finite or affine (`mu = 1`).
- **`|w| = 13` deep search (`102,960` words):**
  - `0 / 20,000` in `(4, 1^9)`, `0 / 30,000` in `(3, 2, 1^8)`, `0 / 35,000` in `(2, 2, 2, 1^7)`, `0 / 6,560` in `s_i s_j s_k W_{10}`, `0 / 6,400` in `s_i * w_{12}`, `0 / 5,000` uniform random (`0 / 102,960` total; `0 / 137,689` combined with `run 1555`).
- **Salem census by exact length (`|w| = 10, 12, 14, 15, 16, 17`):**
  - `|w| = 10` (`500 / 500`): `1` core, Lehmer deg-10 `[1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]`, `mu = 1.1762808183`, rate `0.0162357612` (`1.0000x`).
  - `|w| = 12` (`1,641 / 10,000`): `2` cores (`1` true `cmin = 12`): `[1, 0, 0, 0, -1, -1, -1, 0, 0, 0, 1]`, `mu = 1.2163916611`, rate `0.0163240685` (`1.0054x` Lehmer).
  - `|w| = 14` (`767 / 10,000`): `3` cores (`2` true `cmin = 14`), max rate from deg-10 `[1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1]`, `mu = 1.2612309611`, rate `0.0165777284` (`1.0211x` Lehmer).
  - `|w| = 15` (`13 / 28,200`): `1` core ONLY, deg-8 `x^8 - x^5 - x^4 - x^3 + 1`, `mu = 1.2806381563`, rate `0.0164905676` (`1.0157x` Lehmer).
  - `|w| = 16` (`475 / 10,000`): `5` cores (`3` true `cmin = 16`), including deg-8 `mu = 1.2806381563` and deg-10 `[1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1]`, `mu = 1.2934859531` (rate `0.0160838039`).
  - `|w| = 17` (`19 / 18,200`): `1` core ONLY, deg-8 `x^8 - x^5 - x^4 - x^3 + 1`, `mu = 1.2806381563`, rate `0.0145505008` (`0.8962x` Lehmer).

---

## Failed predictions, slips, and limits

1. **Failed finite-T part of P3a:** Commutation-sorting did drop `h_Kont_win(200k)` into `0.6..0.9` (`1.63799 -> 0.83294`), and global ShortLex dropped it an order of magnitude to `0.19496` (with `1/ln(T)` extrapolations `0.1408` and `0.1085` straddling `8 * <l_geo> = 0.12773`). However, at `T = 200k`, even global ShortLex stayed at `0.19496` (not inside `0.12..0.15`), because `mean_L = 62.61` still carries `O(1/ln T)` finite-sample bias (`c/ln(T) ~ 0.69..1.09`).
2. **Failed second part of P3b:** Contrary to prediction, `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.2806381563`) remained the ONLY odd Salem polynomial across all `32` odd hits (`13` at `|w| = 15`, `19` at `|w| = 17`, or `45 / 45` combined with `run 1555`).
3. **Slips / caught bugs before run:** Initially noticed naive adjacent commutation-swapping is non-confluent on `E_{10}` (`[9, 4, 8]` case); replaced it with exact DAG Kahn min-generator topological sort and verified `[9, 4, 8] -> [4, 9, 8]` and exact `225,000`-step group-element equality. Also caught that `cyclic_min_len_fast` only checks cyclic shifts + single-generator conjugations, so multi-step conjugations can still shorten some length-11 words (though `[4, 5, 4, 10, 9, 8, 7, 6, 3, 1, 2]` stayed at length 11 over 526 states up to depth 4).
4. **Limits:** `|w| = 13` is tested across `102,960` structured/stratified words (`0` hits) rather than an exhaustive enumeration of all cyclic equivalence classes; `tr(M^{32})` screening detects all `mu > 1.096` (and all degree-8/10 Salem roots down to Lehmer `1.176`), though hypothetical Salem roots in `(1, 1.096)` are outside that threshold. Runtime was `52.094s`.
