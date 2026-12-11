# Run 1537 Lab Notes: `E10` `sigma_4(m)` & `s_{11}` Descent Taxonomy to `M^2 = 100`, `E11`/`E12` Positive-Cone Weights, and Large-`L` `s_9` Overshoot Statistics

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, plus exact helpers from `sims/run1525/run.py` and `sims/run1528/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files.

## Searched first

Carried from coordinator pre-run searches:
1. `"GHZ 61 double pocket theta weak"` -> 0 records.
2. `"E38 cuts 137 billion modular trace"` -> 0 records.
3. Prior clean-crystal records used directly: `sims/run1525` (`partition-lockout-sequence-and-higher-siegel-weights.md`: complete zero-partition lockout `{1, 4, 7, 13, 19, 25}`, `E11`/`E12` positive-cone weights through `M^2 = 16` / `10`), `sims/run1528` (`e10-billiard-ergodicity-lyapunov-and-cusp-returns.md`: `L / f <= 4` regime on typical trajectories), and `sims/run1533` (`E10` census & `sigma_4(m)` through `M^2 = 80`, three `s_{11}` descent-failure mechanisms, and multi-epoch `L / f >> 4` cascade examples on `L = 10^4, 10^5`).

## What is put in

1. **Diagrams, coweights, and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E8` in Bourbaki order (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`); node `9` (the closing node, the ninth mirror where the flat stack `E9` meets `E8`) hangs on `8`; node `10` hangs on `9`; extensions `E_N` (`N >= 11`) append nodes `11..N` in a chain.
   - `C_10 = stack.C10` (`det = -1`), fundamental coweights `w_1..w_10` = columns of `W_10 = -C_10^{-1}`, fundamental chamber `K_10 = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, `M^2 = -pair_10(v, v) = 2*L*f - pair_8(x, x) = 2*m`, `h_x = pair_8(x, x) / 2 = L*f - m`.
   - In `E11` (`det = -2`) and `E12` (`det = -3`), `W_10[i][j] >= L_10[i] * L_10[j]` entrywise implies `M^2_{E10}(y_10) >= L(y_10)^2` on `K_10`, and `u_min(w_i) >= L(w_i)` implies that the forward-tail cone `k >= 0` coincides with the non-negative crystal cone `y >= 0` (`E11`: `M^2_{E10} <= 42`, `k_1 <= 3` for `M^2_{E11} <= 24`; `E12`: `M^2_{E10} <= 42`, `qA <= 28` for `M^2_{E12} <= 14`).
   - Exact `s_9` overshoot identity (`by hand`): under `min_idx`, at the final `s_9` bounce before `s_{10}`, `z_pre = -x_pre` lies in `K_8` with `z_pre[7] > L`, `z_post = s_THETA(z_pre - L*THETA)`, `f_post = (M^2 + |z_pre - L*THETA|^2) / (2*L)`, and `L / f_post = 2*L^2 / (M^2 + |z_pre - L*THETA|^2)`.
2. **Textbook inputs:**
   - Matsumoto theorem (bounce count `B` and `v_0 in K_10` invariant across wall-selection rules), Lagrange four-square theorem (`h_x = c_1^2 + c_2^2 + c_3^2 + c_4^2` on orthogonal `E8` nodes `1, 2, 5, 7`), Tits cone finite ADE Weyl group orders, Smith-Minkowski-Siegel mass scaling (**shape, not a result**).
3. **Physics analogies marked as shape, not a result:** "Kasner epoch", "Kasner swap", "BKL", "mass shell", "Siegel-Minkowski weight".

## Predictions (stated before running `sims/run1537/run.py`)

### P1: `E10` `K_10` census, `sigma_4(m)`, and `s_{11}` descent-failure taxonomy to `M^2 = 100` (`m = 1..50`)
- **P1a (`sigma_4(m)` to `m = 50`):** Extending `K_10` orbit enumeration to `M^2 = 100` (`m = 1..50`), `Omega(m) / Omega(1) == sigma_4(m)` holds identically as exact `Fraction` values for ALL `m = 1..50`.
- **P1b (Taxonomy & rung bound):** Run 1533's three descent-failure mechanisms:
  1. `nrm(y') = 0` with `gcd(y') >= 2` null wall,
  2. step-1 `s_{11}` drops onto a smaller locked `K_10` orbit,
  3. step-1 `s_{11}` drops onto an ENTERING `K_10` orbit with non-monotonic post-`s_{11}` tail (`k'_2 > k'_1`),
  exhaust all exceptional descent failures through `M^2 = 100` (`0` fourth mechanisms), and the maximal minimal-entering rung stays `<= E_{19}` (since `qA <= 102` implies `s <= 9`, so `E_{20+}` is impossible below `M^2 = 108`).

### P2: `E11` (`M^2 = 2..24`) and `E12` (`M^2 = 2..14`) positive-cone (`y >= 0`) weights and denominator anatomy
- **P2:** Splitting `K_{11} intersect Z_{>= 0}^{11}` by `k_1 = 0` vs `k_1 >= 1` and normalizing by `Omega_{E10}(1) = 1 / (2 * |W(E8)|)` (or `1 / |W(E8)|`) recovers exact `sigma_4(m)` cleanly on the `k_1 = 0` slice. The factor `7` in the denominator of `Omega_{E11}^+(m) / Omega_{E11}^+(1)` comes from `Omega_{E11}^+(1) / Omega_{E10}(1) = 7 / 4` (because the `k_1 = 1` orbit at `m = 1` has `D_10` stabilizer with `|W(D_10)| / (2 * |W(E8)|) = 4 / 3`, giving `1 + 3/4 = 7/4`), while `E12` at `k = (0, 0)` gives `(1/2) * sigma_4(m)` relative to `Omega_{E10}(1)` (or exact `sigma_4(m)` relative to `1 / |W(E8 + A1 + A1)|`).

### P3: Statistical and analytic map of large-`L` `s_9` overshoot (`100` perturbed cusp starts)
- **P3:** Across `100` independent `40`-step `W(E8)`-scrambled four-square starts (`50` at `L = 10^4, f = 10^8, m = 1`; `50` at `L = 10^5, f = 10^9, m = 1`) reduced under `min_idx` (with `10` Matsumoto cross-checks under `max_pair`), most starts (`> 70%`) settle into `L / f <= 10` at swap `1` (`<= 1` long `>= 100`-bounce epoch), while a small power-law tail (`~10%` to `25%`) lands close enough to `L * THETA` (`|z_pre - L*THETA|^2 << L^2`) to produce `2..3` (and rarely `4`) consecutive `>= 100`-bounce epochs before relaxing into Run 1528's `L / f <= 4` regime.

---

## Results (computed by `python3 sims/run1537/run.py`, `2.262s`, exit code `0`)

### Part 1 (P1): `E10` `K_10` census, `sigma_4(m)`, and `s_{11}` descent-failure taxonomy to `M^2 = 100` (`m = 1..50`) (`0.605s`)
- **P1a HELD IDENTICALLY:**
  - Incremental `enumerate_K10_orbits_fast` matched `run 1525`'s `enumerate_K10_orbits` identically on `M^2 = 2..40` and enumerated `684` total `K_10` orbits for `M^2 = 2..100` (`m = 1..50`; `255` new orbits in `M^2 = 82..100`).
  - Raw orbit counts show `5` more drops (`19` total in `1..50`: `m = 7, 9, 13, 15, 17, 19, 21, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 46, 49`), including the **first even-`m` raw-count drop** at `m = 46` (`25 -> 24`).
  - `Omega(m)` and `Omega_prim(m)` remain strictly increasing, the square-divisor decomposition `Omega(m) = sum_{d^2 | m} Omega_prim(m / d^2)` holds identically, and **`Omega(m) / Omega(1) == sigma_4(m)` holds identically as exact `Fraction` values for ALL `m = 1..50`** (`m = 41..50`: `2825762, 3348388, 3418802, 3997266, 4158518, 4757314, 4879682, 5732210, 5767203, 6651267`).
  - Smallest `|Stab|` in `m = 41..50` reached **`576`** (`M100_22`: `A2 + A1 + A3 + A1`).
- **P1b HELD IDENTICALLY (`0` fourth mechanisms, max minimal rung `= E_{19}`):**
  - Across `M^2 = 82..100` (`255` orbits): **`53` enter** real roots, **`190` fail `L < min k_1`**, `0` fail partition existence, and **`12` are new exceptional descent-failures** (`26` total across `M^2 = 2..100`, alongside `134` entering, `29` `no_partition`, and `495` `L_lt_min_k1`).
  - **Maximal entering rung:** `M88_29 = 3*w_1 + w_2` (`L = 9`) enters at **`E19`** via `[1^9]` (`k = [9,8,7,6,5,4,3,2,1]`). Since `max qA = 102` limits partitions to `s <= 9`, `max_N_min_all = max_N_any_witness = 19` (`<= E_{19}`; `E_{20}` requires `qA >= 110`, i.e. `M^2 >= 108`).
  - **Exhaustiveness of the three mechanisms (`0` fourth mechanisms):** Across all `53` valid tail traces of all `26` exceptional orbits in `M^2 = 2..100` (`30` new traces in `M^2 = 82..100`):
    1. `6` hit `nrm(y') = 0` with `gcd(y') >= 2` (`1` new: `M96_30 = 4*w_1 + 2*w_10` `[7]` -> `4*DELTA10`),
    2. `36` drop at step 1 (`s_{11}`) onto a smaller **locked** `K_10` orbit (`21` new, including `M100_30 = 5*w_1` `[8,2,1] -> M20_3`, `[9,6,4,2] -> M60_14`, `[9,6,3,2,1] -> M60_14`, `[9,5,4,3,2,1] -> M40_9`),
    3. `11` drop at step 1 (`s_{11}`) onto an **entering** `K_10` orbit with non-monotonic post-`s_{11}` tail `k'_2 > k'_1` (`8` new: `M88_27 -> M56_15`, `M90_23 -> M42_10`, `M92_22 -> M44_10`, `M100_24 -> M36_8, M36_8, M20_5`, `M100_26 -> M36_9, M36_9`).
    Note: several traces in `M^2 = 82..100` have `L < k_1 <= u_min` (so `c_10` pairing `k_1 - L > 0`), yet `p_{11} = 2*k_1 - L - k_2 > k_1 - L` and `step1_node = 11` held in every case under `trace_real_root_descent`.

### Part 2 (P2): `E11` (`M^2 = 2..24`) and `E12` (`M^2 = 2..14`) positive-cone (`y >= 0`) weights and denominator anatomy (`0.148s`)
- **P2 HELD EXACTLY:**
  - Verified entrywise `W_10[i][j] >= L_10[i]*L_10[j]` and `u_min(w_i) >= L(w_i)`, proving `M^2_{E10}(y_10) >= L(y_10)^2` and `y >= 0 <=> k >= 0` in `E11` (`110` orbits for `m = 1..12`, `k_1 <= 3`, `M^2_{E10} <= 42`) and `E12` (`51` orbits for `m = 1..7`, `M^2_{E10} <= 42`).
  - **Splitting `E11` by `k_1` and normalizing by `Omega_{E10}(1) = 1 / (2 * |W(E8)|)`:**
    - On **`k_1 = 0`**, `Omega_{E11}^{k_1=0}(m) / Omega_{E10}(1) == sigma_4(m)` **identically** for all `m = 1..12` (`1, 17, 82, 273, 626, 1394, 2402, 4369, 6643, 10642, 14642, 22386`).
    - Total `Omega_{E11}^+(m) / Omega_{E10}(1)` for `m = 1..12`:
      `7/4, 37, 652/3, 3111/4, 2074, 4682, 9153, 16805, 112111/4, 44842, 755006/11, 304444/3`!
      Notice `m = 2, 5, 6, 7, 8, 10` are **exact integers** relative to `Omega_{E10}(1)`!
    - **Denominator anatomy (`computed`, `by hand`):** Fractional parts relative to `Omega_{E10}(1)` occur ONLY from stabilizers whose Weyl order does not divide `2*|W(E8)|`:
      * `D_{10}` (`|W(D_{10})| / (2*|W(E8)|) = 4/3`, weight `3/4`) at `m = k_1^2 = 1, 4, 9` (`k_1 * w_1`);
      * `E_8 + A_2` (`|W(E_8+A_2)| / (2*|W(E8)|) = 3`, weight `1/3`) at `m = 3*k_1^2 = 3, 12` (`2*k_1 * w_9`);
      * `A_{10}` (`|W(A_{10})| / (2*|W(E8)|) = 11/384`, weight `384/11`) at `m = 11` (`a = (0, 2, 0..0)`, `k_1 = 3`).
    - Because `Omega_{E11}^+(1) / Omega_{E10}(1) = 1 + 3/4 = 7/4`, normalizing by `Omega_{E11}^+(1)` multiplies every ratio by `4/7`, giving `1, 148/7, 2608/21, 3111/7, 8296/7, 18728/7, 36612/7, 67220/7, 112111/7, 25624, 431432/11, 173968/3` (with `7` cancelling at `m = 10` because `7 | 44842`).
  - **Splitting `E12` by `k = (0, 0)` vs `k != (0, 0)` (`m = 1..7`):**
    - On `k = (0, 0)`, `a_{12} = 0` adds `A_1` at node `12`, so normalizing by `1 / |W(E8 + A1 + A1)| = 1 / (4*|W(E8)|)` gives **exact `sigma_4(m)`** (`1, 17, 82, 273, 626, 1394, 2402`) for `m = 1..7`, and `Omega_{E12}^+(m) / (1 / |W(E8+A1+A1)|) = 5/2, 691/11, 1282/3, 3285/2, 4857, 500877/44, 24160` (denominators from `D_{10}` (`2`), `A_{11}` (`11` at `m=2`), `E_8+A_2` & `E_6+A_5` (`3` at `m=3`), `E_8+A_3` & `D_{11}` (`6, 44` at `m=6`)).
    - Relative to `Omega_{E12}^+(1) = (5/2) / |W(E8 + A1 + A1)|`, ratios are `1, 1382/55, 2564/15, 657, 9714/5, 500877/110, 9664`.

### Part 3 (P3): Large-`L` `s_9` overshoot statistics (`0.759s` + `0.748s` follow-up)
- **P3 FAILED DRAMATICALLY ON THE PROMPTED ENSEMBLE (greedy Cornacchia + `40`-step `W(E8)` scrambling):**
  - Across all `100` starts (`50` at `L = 10^4, f = 10^8, m = 1`; `50` at `L = 10^5, f = 10^9, m = 1`), **`0 / 100` (`0%`)** settled into `L / f <= 10` at swap `1`!
  - Instead:
    * `50 / 50` at `L = 10^4, f = 10^8` hit exact **`L / f = 50.0` (`f_post = 200`)** and **`2` consecutive `>= 100`-bounce epochs** (`[58xx, 387, 68, ...]`).
    * `50 / 50` at `L = 10^5, f = 10^9` hit exact **`L / f = 500.0` (`f_post = 200`)** and **`3` consecutive `>= 100`-bounce epochs** (`[58xx, 1286, 138, 90, ...]`).
    * Matsumoto cross-check on `10` starts (`max_pair` vs `min_idx`) matched `v_0` and `B` identically in `10 / 10` cases.
  - **Analytic cause (`by hand`, `computed`):**
    1. `40`-step `W(E8)` scrambling only conjugates `base_x` by `w in W(E8)`, and `s_1..s_8` under `min_idx` reduce every conjugate back to the **exact same `K_8` representative** `z_0` before `s_9` strips `THETA`, leaving identical `z_pre` (`(1244,0,0,59,0,47,0,8484)` for `L=10^4`; `(4110,0,0,158,0,39,0,95337)` for `L=10^5`) across all `50` seeds!
    2. Greedy `four_squares(L*f - 1)` sets `c_1 = isqrt(L*f - 1) = sqrt(L*f) - 1`, putting almost all norm into one root `e_1` (whose `K_8` representative is `THETA`), leaving transverse norm `|delta|^2 ~ 4*sqrt(L*f)`. By the exact `s_9` overshoot formula `f_post = (M^2 + |z_pre - L*THETA|^2) / (2*L)`, this gives **`f_post = 200 = 2 * sqrt(f / L)`** independent of `L`, so **`L / f_post = O(L)`**!
- **Part 3B Follow-up diagnostic (`100` balanced `8`-orthogonal-root `E8` starts, `0.748s`):**
  - Sampling `(c_1..c_4)` uniformly in `[-isqrt(hx//4), isqrt(hx//4)]` and completing with `four_squares` on `8` mutually orthogonal `E8` roots (`+ 40`-step `W(E8)` scramble) avoids greedy `THETA`-alignment and yields a scale-invariant `L / f` distribution:
    * Combined (`100` starts): `min = 2.3827`, `p25 = 2.9823`, **`median = 3.4925`**, `p75 = 4.8217`, **`p90 = 7.1419`**, **`max = 14.5012`** (`61% <= 4`, **`96% <= 10`**).
    * `L = 10^4`: `median = 3.3317`, `p90 = 7.3151`, `max = 10.8814`; `L = 10^5`: `median = 3.6453`, `p90 = 6.9997`, `max = 14.5012`.
    * Consecutive `>= 100`-bounce `E9` epochs: **`{1: 75, 2: 20, 3: 4, 4: 1}`** (`75%` relax after `1` long epoch; `25%` produce `2..4` consecutive `>= 100`-bounce epochs, including `seed 1537631` `[6996, 130, 111, 115, 71, ...]` with `4` consecutive).

## Failed predictions, slips, and limits

- **Failed predictions (reported plainly):**
  - **P3 FAILED completely on the prompted Cornacchia + `W(E8)`-scrambling ensemble:** `0 / 100` starts landed in `L / f <= 10` (`50 / 50` at `L = 10^4` hit `L / f = 50.0` and `2` consecutive `>= 100` epochs; `50 / 50` at `L = 10^5` hit `L / f = 500.0` and `3` consecutive `>= 100` epochs), because greedy `four_squares` aligns `x` with `THETA` and `W(E8)` scrambling commutes with `K_8` reduction. On the balanced `8`-root follow-up ensemble (`Part 3B`), `96%` hit `L / f <= 10` with `25%` (`20` of `2`, `4` of `3`, `1` of `4`) having `>= 2` consecutive `>= 100`-bounce epochs.
- **Slips:** None in execution (`exit 0`, `2.262s`, all assertions passed).
- **Limits:**
  1. `E10` census, `sigma_4(m)`, and `s_{11}` descent-failure taxonomy are verified computationally through `M^2 = 100` (`m = 50`, `684` orbits); `E_{20}` entering orbits cannot appear until `M^2 >= 108`.
  2. `E11` (`M^2 = 2..24`) and `E12` (`M^2 = 2..14`) cover the positive crystal cone `y >= 0` (`== k >= 0`), whereas the unrestricted `K_{11}` and `K_{12}` mass shells are infinite (`run 1525`).
  3. All physics comparisons remain **shape, not a result**.

