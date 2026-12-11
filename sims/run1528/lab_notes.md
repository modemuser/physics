# Run 1528 Lab Notes: Long-Trajectory E10 Billiard Wall Frequencies, Hyperbolic Stretch Rates, and E9 Epoch Distributions

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1524/run.py` patterns), pure Python 3.9 stdlib (`fractions.Fraction`, `math`, `random`, `collections`, `json`). No `.venv`, no `numpy`/`sympy`.

## Searched first

Carried from coordinator pre-run searches:
1. `"Lyapunov spherical design 727 halfday reflection"` -> 0 records.
2. `"ergodicity BKL fourth moment singlet 148"` -> 0 records.
3. Prior clean-crystal records: `CRY-280` (`gravity-curvature-probes.md`), `CRY-297` / `run 1515` (`e10-billiard-and-body-orbits.md`), `CRY-302` / `run 1520` (`e10-orbits-to-m42-and-kasner-epochs.md`: `T10^n`, `D10^n`, `T10_left(r)^n` linear bounce growth), and `run 1524` (`e10-billiard-chaos-and-orbit-weights.md`: `7` non-periodic trajectories totaling `3,159` bounces, `DELTA / 30` wall-hit profile peaking at `s_4`).

## What is put in

1. **Diagram and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - Nodes `1..8` form `E8` in Bourbaki order (`(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`); node `9` (the closing node, the ninth mirror where the flat stack `E9` meets `E8`) hangs on node `8`; node `10` hangs on node `9`.
   - `C10 = stack.C10` (`det(C10) = -1`), fundamental coweights `w_1..w_10` = columns of `W = -C10^{-1}`, fundamental chamber `K_10 = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, and `M^2 = -pair10(v, v) = 2*L*f - pair8(x, x) = 2*m_web`.
   - `DELTA = stack.DELTA = (2, 3, 4, 6, 5, 4, 3, 2, 1)` (`sum = 30`), the `E9` null-vector coefficients.
2. **Textbook inputs:**
   - **Matsumoto's theorem:** Total bounce count `B` back to `K_10` is independent of the active-wall selection rule (`min_idx`, `max_idx`, `max_pair`), while the `(E9, s_10)` split and `E9` epoch lengths depend on the rule.
   - **Outward minimal-coset walks:** Starting from `v_0` in `K_10`, reflecting in any node `i` with `pair10(v, alpha_i) < 0` strictly increases minimal coset length in `W(E10) / Stab(v_0)` by `1` (`l(s_i w) = l(w) + 1`), so a walk of `B` outward steps reduces back to `v_0` in exactly `B` bounces.
   - **Periodic operators (`run 1520`, `run 1524`):** `T10 = s_10 * G_9 * F_9`, `D10 = s_10 * (G_9 * F_9)^30`, and `Fib_boost = s_{a1} * s_{a2}` with `a1 = (r0, 0, 1)`, `a2 = (-r0, 1, 0)`.
3. **Physics analogies marked as shape, not a result:** "Lyapunov", "Kasner epoch", "Kasner swap", "BKL", "ergodicity".

## Predictions (stated before running)

### P1: Long-trajectory `E10` billiard wall frequencies vs `DELTA / 30`
- Generate `3` long non-periodic outward Weyl walks of lengths `2,000`, `4,000`, `8,000` (starting from `w_9`, `w_4`, `w_1`) plus an ensemble of `10` independent outward walks of length `2,000` starting from orbits `w_9, w_1, w_8, w_4` (`34,000` aggregate non-periodic bounces), and reduce every walk under `min_idx`, `max_idx`, and `max_pair`.
- **P1a (Matsumoto exact check):** On all `13` walks, `B` equals the walk length identically and `v_0` equals the starting orbit identically across all three rules.
- **P1b (`DELTA / 30` convergence):** As aggregate `B` grows to `34,000` bounces, the `10`-wall hit frequencies `(p_1..p_{10})` under `max_pair` converge tightly to a stable orbit-independent profile peaking at hub `s_4` (`~18%`), with `p_{10}` stabilizing around `~3%` under `max_pair` (`~1.5%` under `min_idx`), and the `L_1` distance between the conditional `s_1..s_9` frequencies and `DELTA / 30` shrinking below `0.06` (`6` percentage points total across all `9` walls) under `max_pair`.

### P2: Hyperbolic stretch / Lyapunov rate per bounce and per `s_{10}` epoch (`shape, not a result`)
- Track `lambda_bounce = ln(L_init / L_0) / B` and `lambda_epoch = ln(L_init / L_0) / N_s10` across:
  - periodic generators `T10^n`, `D10^n`, `Fib_boost^n`;
  - the `13` non-periodic outward Weyl walks (`2,000..8,000` bounces);
  - `10` random web vectors `(x, L, f)` at `L, f in [10^4, 10^6]` (`M^2 = 2..42`).
- **P2a (Periodic asymptotics):** `lambda_bounce` converges to `ln(lambda_10)/10 ~ 0.01624` (`T10`), `ln(lambda_D10)/271 ~ 0.01044` (`D10`), and `ln(phi^4)/118 ~ 0.01631` (`Fib_boost`).
- **P2b (Outward walk rate vs Lehmer):** Random outward Weyl walks in `W(E10)` have a reproducible, starting-orbit-independent positive `lambda_bounce` and `lambda_epoch` (`max_pair` and `min_idx`), and `lambda_bounce` for random outward walks will be **larger** than Lehmer's `0.01624 / bounce` (because random outward steps do not wait for full `E9` Coxeter turns between `s_{10}` flips).
- **P2c (Random web vectors):** Random `(x, L, f)` at `L, f ~ 10^4..10^6` yield positive `lambda_bounce` comparable to the outward walks or periodic generators.

### P3: `E9` epoch-length distribution and cusp excursions (`shape, not a result`)
- Across the `34,000` aggregate non-periodic bounces, compute the interior `E9` epoch-length distribution (min, p10, p25, p50, p75, p90, p95, p99, max, mean, std) under `max_pair` and `min_idx`, plus the behavior of `L / f` across every `s_{10}` flip.
- **P3a (`s_{10}` Kasner swap):** By exact algebra, `pair10(v, alpha_10) = L - f`, so every `s_{10}` flip triggers only when `L / f > 1` and performs the exact swap `(x, L, f) -> (x, f, L)`, sending `L / f > 1` to `L' / f' = f / L < 1`, while `s_1..s_8` preserve `L, f` and `s_9` reduces `f` at fixed `L`.
- **P3b (Tail shape):** Under `max_pair`, `E9` epoch lengths will have mean around `~30` (`1 / p_{10} - 1`) with an approximately exponential/geometric-like tail (`std / mean ~ 1`, few or no extreme `500+` bounce eras), whereas under `min_idx` the mean will be higher (`~60`) with a broader right tail.

---

## Results (computed by `python3 sims/run1528/run.py`, `0.2806s`)

### P1 Results: Wall frequencies converge tightly, with a sharp rule split on `L_1` to `DELTA / 30` (`PARTIALLY HELD`)
- **P1a HELD EXACTLY:** On all `13` outward walks (`2,000..8,000` bounces, `34,000` aggregate) and all `10` random web vectors (`618..1,017` bounces), `B` equals the walk length identically and `v_0` equals the exact starting orbit under all three rules (`min_idx`, `max_idx`, `max_pair`).
- **P1b (`max_pair` convergence and `s_4` / `p_{10}` HELD; `L_1 < 0.06` under `max_pair` FAILED):**
  - Across `34,000` aggregate outward bounces, `max_pair` converges tightly across all four orbits (`w_9`, `w_1`, `w_8`, `w_4`):
    - `max_pair` (`%`): `[4.668, 8.041, 10.847, 17.897, 15.824, 13.527, 11.009, 8.603, 6.221, 3.365]`, with `p_4 = 17.90%` and `p_{10} = 3.36%`.
    - `min_idx` (`%`): `[6.609, 9.812, 12.841, 19.232, 16.109, 13.206, 10.597, 6.109, 4.065, 1.421]`, with `p_4 = 19.23%` and `p_{10} = 1.42%`.
    - `max_idx` (`%`): `[3.329, 9.338, 10.165, 17.382, 15.121, 13.512, 11.835, 9.368, 6.559, 3.391]`.
  - Exact `L_1` distance between conditional `E9` (`s_1..s_9`) frequencies and `DELTA / 30`:
    - Under `min_idx`: **`3298 / 100551 = 0.032799`** (`3.28` percentage points total, `L_inf = 0.007899`), well below `0.06`.
    - Under `max_pair`: **`405 / 2738 = 0.147918`** (`14.79` percentage points total, `L_inf = 0.031038`), stabilizing near `0.145 - 0.148` across `B = 20,000..34,000` rather than shrinking toward `0`.
    - Under `max_idx`: **`2056 / 10949 = 0.187780`** (`L_inf = 0.034557`).
  - Why `max_pair` stays `L_1 ~ 0.148` away from `DELTA / 30`: `max_pair` cuts off `E9` epochs early when `p[9] = L - f` exceeds remaining `E9` pairings, shifting weight toward the `s_8, s_9` end (`6.44%` conditional at `s_9` vs `3.33%` in `DELTA / 30`) and away from `s_1..s_4`, whereas `min_idx` completes full `E9` reductions before each `s_{10}` flip.

### P2 Results: Outward walks match a reproducible `lambda_bounce ~ 0.01613`, slightly BELOW Lehmer's `T10` (`P2a, P2c HELD; P2b FAILED on sign vs Lehmer`)
- **P2a HELD:** Exact/high-precision periodic asymptotic rates (`ln(lambda) / Delta_B`):
  - `T10`: `lambda ~ 1.176280818`, `lambda_bounce_asymp = 0.01623576` (`T10_on_w9` at `n = 200`, `B = 1,966` gives `0.01643433`; `T10_on_w1` at `n = 120` gives `0.01603183`; `T10_on_w4` at `n = 120` gives `0.01582276`).
  - `D10`: `lambda ~ 16.94097151`, `lambda_bounce_asymp = 0.01044183` (`D10_on_w9` at `n = 20`, `B = 5,369` gives `0.01053033`; `lambda_epoch = 2.826867` vs `ln(16.94097) = 2.829735`).
  - `Fib_boost`: `lambda = phi^4 ~ 6.854101966`, `lambda_bounce_asymp = 0.01631227` (`Fib_boost_on_w9` at `n = 20`, `B = 2,331` gives `0.01596354`).
- **P2b FAILED on comparison to Lehmer (HELD on reproducibility):**
  - Across all `13` outward walks (`2,000..8,000` bounces) and all `4` orbits (`w_9, w_1, w_8, w_4`), `lambda_bounce` is tightly reproducible: **`mean = 0.01613379`**, **`std = 0.00015325`** (`< 1%` spread), range `[0.01599097, 0.01649196]` (`w_9: 0.016339`, `w_1: 0.016065`, `w_8: 0.016059`, `w_4: 0.016002`).
  - Contrary to prediction P2b, this random-walk rate `~0.01613 / bounce` is **slightly smaller (`-0.6%`)** than Lehmer's `T10` (`0.016236 / bounce`) and `Fib_boost` (`0.016312 / bounce`), while `54.5%` larger than `D10` (`0.010442 / bounce`).
  - Mean `lambda_epoch` across the `13` walks is `0.488` (`w_9`), `0.495` (`w_1`), `0.495` (`w_8`), `0.468` (`w_4`) under `max_pair`, and `1.127` (`w_9`), `1.138` (`w_1`), `1.108` (`w_8`), `1.143` (`w_4`) under `min_idx`.
- **P2c HELD:** The `10` random web vectors `(x, L, f)` at `L, f in [10^4, 10^6]` (`M^2 = 4..42`) reduce in `B = 618..1,017` bounces with positive `lambda_bounce` in `[0.011062, 0.015774]` (**`mean = 0.014001`**), slightly below the outward-walk asymptotic rate due to starting with balanced `L ~ f` (`O(1)` finite-size transient).

### P3 Results: `E9` epochs are sub-exponentially peaked (`max = 99`, zero `>= 100` eras) and `L / f` stays bounded near `<= 4` (`P3a HELD; P3b FAILED on tail breadth`)
- **P3a HELD EXACTLY:** Verified on every `s_{10}` flip across all `34,000` bounces and traced step-by-step on `long_2000_w9`: `L` is strictly constant across every `E9` epoch, `f` strictly decreases at every `s_9` step, `L / f` rises from `< 1` to `> 1`, and `s_{10}` swaps `(L, f) -> (f, L)` identically.
- **P3b FAILED on tail shape (much tighter / lighter tail than predicted!):**
  - Across `34,000` bounces, **NOT A SINGLE interior `E9` epoch reached `100` bounces** under any rule (`count >= 100` is **`0`** for `max_pair`, `min_idx`, and `max_idx`)!
  - `max_pair` (`n = 1,131` interior epochs): `min = 1`, `p10 = 8`, `p25 = 14`, `p50 = 25`, `p75 = 39`, `p90 = 56`, `p95 = 64.5`, `p99 = 81.7`, `max = 96`, `mean = 28.73`, `std = 18.62`, **`std / mean = 0.6482`** (sub-exponential, lighter than geometric/exponential `std / mean ~ 1`).
  - `min_idx` (`n = 470` interior epochs): `min = 21`, `p10 = 62`, `p25 = 66`, `p50 = 69`, `p75 = 74`, `p90 = 78.1`, `p95 = 81`, `p99 = 86`, `max = 99`, `mean = 69.62`, `std = 8.01`, **`std / mean = 0.1151`** (sharply unimodal around `~70`, narrower than `max_pair`, contradicting the prediction of a broader tail under `min_idx`).
  - `max_idx` (`n = 1,140` interior epochs): `min = 1`, `p10 = 26`, `p25 = 27`, `p50 = 29`, `p75 = 31`, `p90 = 32`, `p95 = 33`, `p99 = 45.83`, `max = 59`, `mean = 28.50`, `std = 5.82`, `std / mean = 0.2043`.
  - **Why there are no long `100..500+` BKL eras (`by hand` + `computed`):** Under `min_idx`, `E9` reduction forces `p[0..8] <= 0` before `s_{10}` fires; for large `L`, `2 L f > pair8(x, x)` and `(-x)[7] <= L` bound `L / f` near `<= 4` (`p99` of `ln(L/f)` under `min_idx` is `1.3842`, i.e., `L / f = 3.992`; `max = 1.5690` or `L / f = 4.802` occurs near small `L`). Under `max_pair`, median `L / f` before `s_{10}` is `1.491` (`p90 = 2.325`). Because `L / f` after each swap is bounded below `~4`, each subsequent `E9` epoch only needs `~2..3` `s_9` steps (`~29` or `~70` total `E9` bounces) to drive `f < L` again (`corr(ln(L/f), next_epoch) = +0.7706` for `max_pair`, `+0.9214` for `min_idx`).

## Failed predictions, slips, and limits

- **Failed predictions:**
  1. `P1b` (`L_1 < 0.06` under `max_pair`): `L_1(cond_E9, DELTA/30)` under `max_pair` stabilized at `0.1479` (`14.79%`), not `< 0.06`, whereas `min_idx` achieved `0.0328` (`3.28%`).
  2. `P2b` (`lambda_bounce` of random outward walks > Lehmer's `0.01624`): Random outward walks averaged `0.016134` (`std = 0.000153`), slightly *below* Lehmer's `T10` (`0.016236`).
  3. `P3b` (exponential `std/mean ~ 1` under `max_pair` and broader tail under `min_idx`): Both `max_pair` (`std/mean = 0.648`, `max = 96`) and `min_idx` (`std/mean = 0.115`, `max = 99`, sharper peak!) have sub-exponential tails with zero epochs `>= 100`.
- **Slips:** None in `run.py` (all assertions passed on first execution in `0.2806s`, exit `0`). Note that `epoch_Lf_trace_verification` only traced the first `6` `s_{10}` swaps of `long_2000_w9`, while every `s_{10}` swap across all `34,000` bounces was asserted for `L_bef > f_bef > 0` and exact `L <-> f` exchange.
- **Limits:**
  1. Statistics cover `34,000` aggregate outward-walk bounces (`13` walks up to `B = 8,000`) plus `10` random web vectors at `L, f ~ 10^4..10^6` and `M^2 = 2..42`; asymptotic theorems as `B -> infinity` are not proved in Lean.
  2. Random outward walks sample uniformly over outward simple-root reflections `{i : p[i] < 0}`; other measures on `W(E10)` (or extreme initial `f / L >> 10^3` cusp starts near `w_{10}`) could affect transient leading segments.
  3. All physics labels ("Lyapunov", "Kasner epoch", "Kasner swap", "BKL", "ergodicity") remain **shape, not a result** (`CRY-280`).
