# Run 1533 Lab Notes: Extreme Cusp-Edge Transients in the `E10` Billiard, `E10` Census & Descent Obstruction to `M^2 = 80`, and `|Stab| = 1` Threshold

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1525/run.py`, `sims/run1528/run.py`), pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files.

## Searched first

Carried from coordinator pre-run searches:
1. `"weakpair halfday Yukawa E38 4096 cusp transient"` -> 0 records.
2. `"Higgs congruent neutral Steinberg 4096 pocket ladder"` -> 0 records.
3. Prior clean-crystal records used directly: `sims/run1525` (`partition-lockout-sequence-and-higher-siegel-weights.md`: zero-partition lockout complete `{1, 4, 7, 13, 19, 25}`, `E10` census & `sigma_4(m)` through `M^2 = 60`, `7` exceptional descent-failures via `gcd(y') >= 2` on `nrm(y') = 0` or `s_11` descent to locked orbits) and `sims/run1528` (`e10-billiard-ergodicity-lyapunov-and-cusp-returns.md`: `34,000` outward-walk bounces, `L_1` split between `min_idx` (`0.0328`) and `max_pair` (`0.1479`), `lambda_bounce ~ 0.016134`, zero `E9` epochs `>= 100`, open gap on extreme cusp-edge transients).

## What is put in

1. **Diagrams and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E8` in Bourbaki order (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`); node `9` (the closing node, the ninth mirror where the flat stack `E9` meets `E8`) hangs on `8`; node `10` hangs on `9`.
   - `C10 = stack.C10` (`det = -1`), fundamental coweights `w_1..w_10` = columns of `W10 = -C10^{-1}`, fundamental chamber `K_10 = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, `M^2 = -pair10(v, v) = 2*L*f - pair8(x, x) = 2*m_web`, `h_x = pair8(x, x) / 2 = L*f - m_web`.
   - Long-arm extensions `E_(10+s)` (`s >= 1`), orthogonal split `E_(10+s) = E10 + A_s`, and `A_m` Partition Cutoff Theorem (`sims/run1525/run.py`).
2. **Textbook inputs:**
   - Matsumoto theorem: total bounce count `B` and target orbit `v_0 in K_10` are invariant across wall-selection rules (`min_idx`, `max_idx`, `max_pair`).
   - Lagrange four-square theorem (`h_x = c_1^2 + c_2^2 + c_3^2 + c_4^2` on four mutually orthogonal `E8` simple roots: nodes `1, 2, 5, 7`), Tits cone parabolic stabilizer `W_J` (`J = {i : a_i = 0}`), finite ADE Weyl group orders.
3. **Physics analogies marked as shape, not a result:** "Kasner epoch", "Kasner swap", "BKL", "mass shell", "Siegel-Minkowski weight".

## Predictions (stated before running `sims/run1533/run.py`)

### P1: Extreme cusp-edge transients in the `E10` billiard (closing Run 1528's open gap)
- Construct `12` direct extreme web vectors `(x, L, f)` spanning `f / L` and `L / f` in `10^3 .. 10^6` (`(10, 10^4)`, `(10, 10^6)`, `(100, 10^8)`, `(10^4, 10^8)`, `(10^5, 10^9)` and swapped `L <-> f`, plus `M^2 = 2, 14, 42`), PLUS `s_{10}(w_9 + K w_{10})` (`K = 10, 50, 200, 1000`, 1-step check), `s_{10}(w_{E9}(w_9 + K w_{10}))` (`20`-step `E9` outward walks), and `s_{10}(T_u(w_9 + K w_{10}))` (large `E9` translations `T_u` with `h_u ~ 10^4..10^6`, `K = 10, 200, 1000`). Reduce every start under `min_idx`, `max_idx`, and `max_pair`, tracking the full `E9` epoch sequence `[e_1, e_2, ...]` and `L / f` at every `s_{10}` flip.
- **P1a (Matsumoto exactness):** All three rules return the exact same `v_0 in K_10` and total bounce count `B` on every cusp start.
- **P1b (Single-transient relaxation):**
  - On direct `f >> L` starts with small `M^2`, because `s_{10}` cannot fire while `f > L`, all `E8` shear `h_x ~ L * f` must be reduced during epoch `1`, giving **ONE huge leading `E9` epoch `e_1 >> 100`** (`O(sqrt(f/L))` bounces), and because `E9` reduction ends with `L / f <= ~4`, **every subsequent epoch `e_2, e_3, ...` immediately relaxes into Run 1528's bounded regime (`e_k < 100`, `L / f <= ~4.8`)**.
  - On direct `L >> f` starts (`L = 10^4..10^9, f = 10..10^5`) and `s_{10}(T_u(w_9 + K w_{10}))`, `s_{10}` flips `(L, f) -> (f, L)` early (`e_1` small under `max_pair`/`max_idx`; possibly moderate under `min_idx` if `|x|` is large), creating **ONE huge epoch `e_2 >> 100`**, followed immediately by `e_3, e_4, ... < 100` (`L / f <= ~4.8`).
  - On `s_{10}(w_{E9}(w_9 + K w_{10}))` with only a `20`-step `E9` walk, `h_x` is small (`O(10^2)`), so `e_2` stays `< 100` (`~20`).
  - Overall prediction: **no cusp start produces two consecutive interior `E9` epochs `>= 100` bounces** (and once `L / f` enters `<= ~5`, it never re-inflates above `~5`).

### P2: Extending `E10` census, `sigma_4(m)`, and `s_{11}` descent failures from `M^2 = 62..80` (`m = 31..40`)
- **P2a (`sigma_4(m)` to `m = 40`):** Enumerate all `K_10` orbits for `M^2 = 2..80` (`m = 1..40`). Raw orbit counts will show further drops at odd `m` (predicted at `m = 31, 33, 37, 39`), while `Omega(m)` and `Omega_prim(m)` will be strictly increasing and **`Omega(m) / Omega(1) == sigma_4(m)`** will hold identically as exact `Fraction` values for ALL `m = 1..40`. No orbit in `M^2 <= 80` will reach `|Stab| = 1`.
- **P2b (`M^2 = 62..80` real-root classification and descent traces):** Apply the `A_m` Partition Cutoff real-root test to ALL orbits in `M^2 = 62..80` (`m = 31..40`, `qA <= 82`, zero `no_partition` shells since `m_web >= 26`). Classify every orbit (`enters`, `L_lt_min_k1`, `exceptional_descent_fail`), and trace every valid tail of every exceptional descent-failure orbit in `M^2 = 62..80`. We predict that **all new exceptional failures in `M^2 = 62..80` still obey Run 1525's exact two mechanisms** (`gcd(y') >= 2` on `nrm(y') = 0` OR `s_{11}` descent onto a smaller locked `K_10` orbit), rather than introducing a third mechanism.

### P3: Sharp `M^2` threshold for `|Stab(v)| = 1` (strictly interior `K_10` orbits)
- Compute exact `M^2` for `v_int = sum_{i=1}^{10} w_i` (`a = (1,...,1)`, unique minimal `|Stab| = 1` orbit), for `v_{no10} = sum_{i=1}^9 w_i` (`a = (1,...,1,0)`, `|Stab| = 2`, `A_1` at node 10), and for all `10` single-zero orbits `sum_{i != j} w_i` (`|Stab| = 2`), plus the minimal `M^2` for each stabilizer rank (`0` to `9` zero entries in `a`).
- **P3:** By hand from `L(v_int) = 30`, `M^2(v_int) >= 900` (specifically `M^2(v_int) = 1240`, `m = 620`), `M^2(v_{no10}) = 1180` (`m = 590`), and the global minimum `M^2` for `|Stab| = 2` will occur by omitting the hub `a_4 = 0` (`W10[3][3] = 42`), well below `1180`. The single-orbit weight `1 / Omega(1) = 1,393,459,200` is tiny (`< 1%`) compared to `sigma_4(620)`.

---

## Results (computed by `python3 sims/run1533/run.py`, `42.819s`, exit code `0`)

### Part 1 (P1): Extreme cusp-edge transients (`0.936s`, `19` perturbed cusp starts + `4` trivial `s_{10}` checks)
- **P1a HELD EXACTLY:** On all `19` non-trivial cusp starts (spanning `f / L` and `L / f` from `10^3` to `10^6`) and all `4` trivial `s_{10}(w_9 + K w_{10})` checks (`1` bounce), `min_idx`, `max_idx`, and `max_pair` returned the **exact same** `v_0` and exact bounce count `B`.
- **P1b PARTIALLY HELD, PARTIALLY FAILED (two major findings):**
  1. **Small-`L` cusp starts (`L <= 100`) and `s_{10}(T_u(w_9 + K w_{10}))` relax immediately after ONE giant epoch:**
     - `dir_f_10_1e4_m1` (`L=10, f=10^4`, `B=1,994`): `min_idx` epochs `[1918, 60, 14]`, `max_pair` `[1856, 46, 75, 14]`, `max_idx` `[1866, 25, 46, 46, 7]`.
     - `dir_f_100_1e8_m1` (`L=100, f=10^8`, `B=58,374`): `min_idx` epochs `[58163, 67, 82, 57, 1]`, `L/f` at swaps `[2.941, 4.25, 4.0, 2.0]`; `max_pair` `[58130, 15, 41, 23, 86, 72, 1]`; `max_idx` `[58090, 23, 24, 28, 28, 49, 28, 28, 60, 7]`.
     - Symmetrically, `dir_L_1e4_10_m1` (`B=1,995`), `dir_L_1e6_10_m1` (`B=18,735`), `dir_L_1e8_100_m1` (`B=58,375`) have `e_1 = 54..60` under `min_idx` (`0` under `max_pair`/`max_idx`), `e_2 = 1864..58130`, and almost all subsequent epochs `< 100` (except `dir_f_10_1e6_m1` under `max_pair` had `[18625, 3, 102, 1]`, non-consecutive).
     - `walk20_s10_K{10,50,200,1000}` all reduced in `B = 21` bounces (`max_pair` `[0, 20]`, `min_idx` `[19, 1]` or `[6, 14]`), confirming `h_x` from a 20-step `E9` walk does not create a long epoch.
     - `Tu_s10_K10_hu10000` (`L=10011, f=1`, `B=5,766`), `Tu_s10_K200_hu100000` (`B=18,745`), and `Tu_s10_K1000_hu1000000` (`B=62,461`) produced `[22, 5743]`, `[56, 18688]`, `[64, 62396]` under `min_idx` and `[0, 5765]`, `[0, 18744]`, `[0, 62460]` under `max_pair`/`max_idx`.
  2. **FAILED P1b ("no consecutive `>= 100` epochs") when BOTH `L` and `f` are large (`L = 10^3..10^5`, `f = 10^7..10^9`):**
     - `dir_f_1e3_1e7_m21` (`L=1000, f=10^7, M^2=42`, `B=6,127`): `min_idx` had `[5827, 105, 76, 75, 40]` (2 consecutive `>= 100`).
     - `dir_f_1e4_1e8_m1` (`L=10^4, f=10^8, M^2=2`, `B=6,452`): `min_idx` had **`[5819, 387, 68, 78, 72, 21, 1]`** (`L/f` at swap 1 = **`50.0`**, then `3.23, 3.88, 4.0, 2.0, 2.0`); `max_pair` had **`[5769, 399, 30, 108, 58, 27, 53, 1]`** (`L/f` = `50.0, 1.69, 6.56, 2.25...`).
     - `dir_f_1e5_1e9_m7` (`L=10^5, f=10^9, M^2=14`, `B=7,003`): `min_idx` had **THREE consecutive `>= 100` epochs `[5827, 881, 186, 71, 32, 1]`** (`L/f` at swaps = **`250.0 -> 12.5 -> 3.5556 -> 2.25 -> 1.3333`**); `max_pair` had **`[5776, 898, 189, 65, 55, 15]`** (`L/f` = **`250.0 -> 12.5 -> 3.5556 -> 1.8 -> 1.67`**)!
     - Swapped starts `dir_L_1e8_1e4_m1` (`[52, 5767, 387, 68, ...]`) and `dir_L_1e9_1e5_m7` (`[60, 5767, 881, 186, 71, ...]`) exhibited the same 2-to-3-step cascade right after the initial `s_{10}` flip!
     - **Mechanism (`by hand`):** Run 1528's `L / f <= 4` bound assumed `(-x)[7] ~ L` (`h_x ~ L^2 / 4`). When `L` is large (`10^4..10^5`) and an `s_9` step aligns `x` close to a root-lattice multiple of `THETA`, `f` can overshoot to `f << L` (`h_x << L^2`, e.g. `f = 400` at `L = 10^5`, giving `L / f = 250`), triggering a **cascading multi-epoch relaxation** (`L / f: 250 -> 12.5 -> 3.56`) that shrinks geometrically across `2..3` epochs before entering Run 1528's `L / f <= 4` regime!

### Part 2 (P2): `K_10` census, `sigma_4(m)`, and `s_{11}` descent failures through `M^2 = 80` (`m = 40`) (`41.715s`)
- **P2a HELD IDENTICALLY:**
  - Across `m = 1..40` (`M^2 = 2..80`, `429` total orbits; `187` new orbits in `m = 31..40`), raw orbit counts dropped `4` more times (`14` drops total in `1..40`: `m = 7, 9, 13, 15, 17, 19, 21, 25, 27, 29, 31, 33, 37, 39`), yet `Omega(m)` and `Omega_prim(m)` remained strictly increasing, and **`Omega(m) / Omega(1) == sigma_4(m)` held identically as exact `Fraction` values for ALL `m = 1..40`** (`m = 31..40`: `923522, 1118481, 1200644, 1419874, 1503652, 1813539, 1874162, 2215474, 2342084, 2734994`).
  - Smallest `|Stab|` in `m = 31..40` reached **`1,440`** (`M76_18`: `A1+A4+A2`, `M78_17`: `A5+A1`, `M80_17`: `A4+A2+A1`); no orbit in `M^2 <= 80` had `|Stab| = 1`.
- **P2b PARTIALLY HELD, FAILED ON MECHANISM COMPLETENESS (THIRD MECHANISM FOUND!):**
  - Across `M^2 = 62..80` (`187` orbits): **`35` enter** real roots (including `M70_18 = 2*w_1 + w_3` at **`E18`** via `[1^8]`, `M78_19 = 3*w_1 + w_8` at `E14` via `[2,2,2,2]`, `M70_14`, `M72_21`, `M76_22` with `a_1 >= 2`, and `gcd = 2` orbits `M72_22 = 2*w_3` and `M80_21 = 2*w_6`), **`145` fail `L < min k_1`**, `0` fail partition existence, and **`7` are new exceptional descent-failures** (`14` total across `M^2 = 2..80`):
    - `M62_13 = 3*w_1 + w_9` (`-> M20_4`, locked)
    - `M64_21 = 4*w_1` (`gcd = 4`, `-> M32_8`, locked)
    - `M68_16 = 2*w_1 + w_2 + w_10` (`-> M12_3`, locked)
    - **`M74_12 = 2*w_7 + w_9`** (`a_1 = 0`, `-> M4_1` and `M32_6`, both locked)
    - **`M74_15 = 2*w_1 + w_7 + w_10`** (`[7,2,1] -> M4_1` locked; **`[8,6,4,3,2,1] -> M32_9` ENTERING!**)
    - `M76_20 = 3*w_1 + w_9 + w_10` (`[7,2] -> M6_1` locked, `[8,6,4,2,1] -> M34_8` exceptional locked, `[8,5,4,3,2,1] -> M20_4` locked)
    - `M80_23 = 4*w_1 + w_10` (`-> M32_8` locked)
  - **THIRD DESCENT-FAILURE MECHANISM IDENTIFIED (refuting P2b's two-mechanism sufficiency):** Across all `23` valid tail traces of the `14` exceptional orbits in `M^2 = 2..80`:
    1. `5` hit `nrm(y') = 0` with `gcd(y') >= 2` (`null_wall_gcd_2`: `3`, `null_wall_gcd_3`: `2`);
    2. `15` drop at step 1 (`s_{11}`) onto a smaller **locked** `K_10` orbit (`L < min k_1` or exceptional);
    3. **`3` drop at step 1 (`s_{11}`) onto an ENTERING `K_10` orbit, yet fail via a multi-step higher-rung cascade (`other_enters`):**
       - `M60_11` (`[7, 5, 3, 1]`) -> step 1 hits `M24_6 = 2*w_8` (**entering** at `E12` with `[4, 1]`), but with non-decreasing post-`s_{11}` tail `[4, 5, 3, 1]` (`k'_2 = 5 > k'_1 = 4`), `s_{12}, s_{11}, s_{13}, ...` cascade `nrm(y_{10}): -24 -> -8 -> 0` and overshoot `c_{14} -> -1`.
       - `M60_11` (`[7, 4, 3, 2, 1]`) -> step 1 hits `M12_4 = w_7` (**entering** at `E12` with `[3, 1]`), but with tail `[3, 4, 3, 2, 1]`, cascades `-12 -> -6 -> -2 -> 0` and overshoots `c_{15} -> -1`.
       - `M74_15` (`[8, 6, 4, 3, 2, 1]`) -> step 1 hits `M32_9 = w_1 + w_7` (**entering**), but with tail `[5, 6, 4, 3, 2, 1]`, cascades `-32 -> -12 -> -6 -> -2 -> 0` and overshoots `c_{16} -> -1`.
    Notice that Run 1525 had already seen `M60_11` cascade to `0`, without isolating that `M24_6` and `M12_4` are genuinely **entering** `K_10` orbits; in `M^2 = 62..80`, `M74_15 -> M32_9` shows the same mechanism at higher `M^2`.

### Part 3 (P3): Sharp `M^2` threshold for `|Stab| = 1` and minimal stabilizer thresholds (`0.165s`)
- **P3 HELD EXACTLY:**
  - `v_int = sum_{i=1}^{10} w_i` (`a = (1,...,1)`, `|Stab| = 1`): exact **`M^2 = 1240`**, `m = 620`, `L = 30`, `f = 31`, `h_x = 310`, `v10 = (76, 115, 153, 231, 195, 160, 126, 93, 61, 30)`. Weight `(1/1) / Omega(1) = 1,393,459,200` is **`0.8829%`** of `sigma_4(620) = 157,828,062,756`.
  - `v_{no10} = sum_{i=1}^9 w_i` (`a = (1,...,1,0)`, `|Stab| = 2`, `A_1` at node 10): exact **`M^2 = 1180`**, `m = 590`, `L = 30`, `f = 30`, `h_x = 310`, weight `696,729,600` (`0.5403%` of `sigma_4(590) = 128,952,966,404`).
  - Global minimum `M^2` for `|Stab| = 2` (`A_1`, `9` nonzero `a_i`): **`M^2 = 820`** (`m = 410`, `L = 24`, `f = 25`, `h_x = 190`, `2.3169%` of `sigma_4(410) = 30,071,759,204`), obtained by omitting the hub **`a_4 = 0`** (`a = (1,1,1,0,1,1,1,1,1,1)`), followed by `a_5 = 0` (`880`), `a_6 = 0` (`940`), `a_3 = 0` (`952`), ..., `a_{10} = 0` (`1180`).
  - Exhaustive minimum `M^2` across all `1,023` binary `a in {0,1}^{10}` by number of zeros `|J|`: `0` zeros `-> 1240` (`empty`, `1`), `1` zero `-> 820` (`A1`, `2`), `2` zeros `-> 532` (`A2`, `6`), `3` zeros `-> 342` (`A3`, `24`), `4` zeros `-> 198` (`A4`, `120`), `5` zeros `-> 110` (`A5`, `720`), `6` zeros `-> 50` (`D6`, `23040`), `7` zeros `-> 20` (`D7`, `322560`), `8` zeros `-> 4` (`E8`, `696729600`), `9` zeros `-> 0` (`E9`, infinite).

## Failed predictions, slips, and limits

- **Failed predictions (reported plainly):**
  1. **P1b ("no consecutive `>= 100` epochs") FAILED:** Large-`L` cusp starts (`L = 10^3..10^5, f = 10^7..10^9`) can overshoot `f << L` at the first `s_9` exit (e.g. `L/f = 250.0` on `L=10^5, f=10^9`), creating `2` to `3` consecutive `>= 100`-bounce epochs (`5827 -> 881 -> 186`) before decaying into Run 1528's `L / f <= 4` regime.
  2. **P2b ("all exceptional failures obey Run 1525's two mechanisms") FAILED:** Three exceptional tail traces (`M60_11` `[7,5,3,1]` and `[7,4,3,2,1]`, plus `M74_15` `[8,6,4,3,2,1]`) demonstrate a **third mechanism**: step 1 (`s_{11}`) drops onto a genuinely **entering** `K_10` orbit (`M24_6`, `M12_4`, `M32_9`), yet the non-monotonic post-`s_{11}` tail triggers a multi-step `s_{12}, s_{11}, ...` cascade down to `0` and overshoots the last tail node.
- **Slips:** None in execution (`exit 0`, `42.819s`, all assertions passed). Note that in `Part 2`, `M60_11` had already been printed in Run 1525 with `2*DELTA10` / `M12_4` notes, and Run 1533's automated step-1 classification uncovered that both `M24_6` and `M12_4` are entering orbits alongside `M74_15 -> M32_9`.
- **Limits:**
  1. Extreme cusp transients tested `19` perturbed starts up to `L, f ~ 10^9` and ratio `10^6`; `O(1)` vs multi-step cascade probability as a function of `L` and `x` alignment with `THETA` is observed across these runs rather than proved analytically.
  2. `E10` census, `sigma_4(m)`, and Partition Cutoff classification are verified computationally through `M^2 = 80` (`m = 40`, `429` orbits); `|Stab| = 1` threshold (`M^2 = 1240`) and `|Stab| = 2` (`M^2 = 820`) follow from convexity/monotonicity of `M^2(a) = a^T W_{10} a` (`W_{10}[i][j] >= 0` strictly positive on `i,j <= 8` and positive on `i=9` except `W_{10}[9][9]=0`, Wait: `W_{10}` has `W_{10}[9][9] = 0` and `W_{10}[i][9] = L(w_i) >= 1` for `i < 9`, so increasing any `a_i >= 1` strictly increases `M^2` whenever at least one `a_j >= 1` with `j <= 8`!).
  3. All physics comparisons remain **shape, not a result**.
