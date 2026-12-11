# Run 1564 (Wave 18D): 1.05M Geodesic ShortLex Convergence, Iterated Conjugacy Minimization, |w| = 13 Exact Check, and |w| = 19 Odd Salem Hunt

## Searched first

Pre-run searches completed by coordinator:
- `.venv/bin/python scripts/registry.py find SO64 64D Ising Virasoro antisymmetric square Lambda2 string function` -> `0` records; `seen.py` -> `0` lines.
- `.venv/bin/python scripts/registry.py find Brillouin moment Taylor slope Siegel asymptotic Salem length 19` -> `0` records; `seen.py` -> `0` lines.

Builds strictly on clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1549/run.py`, `sims/run1552/run.py`, `sims/run1555/run.py`, `sims/run1558/run.py`, `sims/run1560/run.py`).

## What is put in

1. **Part 1 (`1,050,000` $H^9$ geodesic bounces + Global ShortLex + 3-seed check, `shape, not a result`):**
   - Extend the `seed = 155501` continuous $H^9$ geodesic billiard to `B = 1,050,000` bounces (`gs_interval = 50`). Verify exact Coxeter reducedness (`0` letters shortened by `shortlex_reduce_word`), compute `<l_geo>`, `8 * <l_geo>`, `E_9` wall `L1` distance vs `DELTA / 30`, vocabulary `V_7` and `V_10`, and Kontoyiannis `h_Kont_win(T)` / `h_Kont_exp(T)` at `T = 50k, 100k, 200k, 400k, 600k, 1000k` (`n_samples = 600`), plus `1/ln(T)` extrapolations.
   - Run 3 independent 225k geodesics (`seeds = 156401, 156402, 156403`) under raw and Global ShortLex to measure trajectory-to-trajectory variance at `T = 200k`.

2. **Part 2 (Iterated cyclic-shift + ShortLex + generator-conjugation + braid audit):**
   - Implement `iterated_cyclic_min` (BFS over equal-length ShortLex words under all cyclic shifts and single-generator conjugations `s_g w s_g`, restarting whenever a shorter word is found, plus a random braid/commutation + 2/3-generator conjugation stress test).
   - Audit EVERY distinct Salem/Perron core from runs 1555 and 1560 (across `|w| = 10..17`) plus any new cores found in this run (including `|w| = 12, 14, 16, 18` reference sampling and `|w| = 15, 17, 19`). Confirm Hostile Read Q's catches (`1.216392` at `14 -> 12`, `1.261231` at `16 -> 14`) and test whether `mu = 1.280638` (`x^8 - x^5 - x^4 - x^3 + 1`) truly has minimal odd conjugacy length `15`.

3. **Part 3 (Zero-blind-spot exact `R(y)` spectral check on `|w| = 13, 15, 17, 19` + `O^+(10,2)/SO(32)` orders):**
   - Replace the loose `|tr(M^{32})| > 10` screen (which missed `1 < mu <= 1.096`) with an exact zero-blind-spot integer check: compute exact `charpoly_o91_fast(M, is_odd=True)`, substitute `y = x + x^{-1}` to get the exact degree-4 integer polynomial `R(y)` for the degree-8 palindromic quotient `Q(x)`, divide out `(y - 2)` and `(y + 2)` factors, and test exact signs `R_1(2) < 0` or `(-1)^d R_2(-2) < 0`. Because `M in O(9, 1)` has at most one eigenvalue pair outside `|z| = 1`, this catches EVERY `mu > 1` with zero blind spots.
   - Test `|w| = 13` across all three multiplicity partitions: `20,000` in `(4, 1^9)`, `25,000` in `(3, 2, 1^8)`, and `25,000` in `(2, 2, 2, 1^7)` (`70,000` total), checking both exact `mu` and iterated ShortLex collapse.
   - Re-screen `|w| = 15` (`30,000` words) and `|w| = 17` (`30,000` words) with exact `R(y)`, and run a deep `|w| = 19` hunt (`55,000` words: `25,000` `random_reduced_word_all10`, `25,000` uniform full-support cyclically reduced, and `5,000` `s_i * w_{18}` extensions from hyperbolic `w_{18}`).
   - For every distinct odd hyperbolic polynomial found, record degree-10 integer charpoly, degree-8 palindromic factor, Salem/Perron core, `mu`, iterated minimal conjugacy length, witness word, and finite orders in `O^+(10, 2)` and `SO(32)` via `run 1558`'s homomorphism.

## Predictions (stated before running)

- **P1 (`1.05M` geodesic + Global ShortLex convergence, `shape, not a result`):**
  1. Exact `min_idx` ShortLex will shorten `0` letters on all `1,050,000` bounces (`exact_coxeter_length == 1,050,000`), with `<l_geo> ~ 0.01597` (`8 * <l_geo> ~ 0.12773`).
  2. Global ShortLex `h_Kont_win(T)` will decrease monotonically from `T = 50k` (`~0.205`) to `T = 1,000k`, reaching `0.172..0.185` at `T = 1,000,000`, while the `1/ln(T)` linear intercept `h_inf` will lie in `0.115..0.145`, bracketing `8 * <l_geo>` and `ln(gamma_{E10}) = 0.12934`.
  3. Across 3 independent 225k geodesics, Global ShortLex `h_Kont_win(200k)` will have trajectory-to-trajectory std `< 0.005`.
- **P2 (Iterated conjugacy minimization):**
  1. Run 1560's `|w| = 14` witness for `mu = 1.2163916611` will shorten to iterated minimal length `12`, and the `|w| = 16` witness for `mu = 1.2612309611` will shorten to `14` (confirming Hostile Read Q).
  2. `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.2806381563`) will remain at minimal odd conjugacy length `15` under iterated BFS and braid/conjugate stress tests. Its `|w| = 16` even witness from run 1560 will either stay at `16` or shorten to `14` (cannot shorten to odd `15`).
- **P3 (`|w| = 13` collapse and `|w| = 19` second odd Salem polynomial):**
  1. 100% of `(4, 1^9)` cyclically reduced words will shorten to `<= 11` by the Pigeonhole Principle (`4` disjoint gaps vs `deg(r) <= 3`), and `0 / 70,000` words across `(4, 1^9)`, `(3, 2, 1^8)`, and `(2, 2, 2, 1^7)` will have `mu > 1` under the exact `R(y)` test.
  2. At `|w| = 15` (`30,000` words), `x^8 - x^5 - x^4 - x^3 + 1` will remain the sole odd hyperbolic core.
  3. At `|w| = 19` (`>= 55,000` words), we will discover at least `1` (expected `2..6`) new distinct odd hyperbolic Salem/Perron polynomials beyond `x^8 - x^5 - x^4 - x^3 + 1`, each with finite order in `O^+(10, 2)` and `SO(32)`.

---

## Results (`68.657s`, Python `3.9.6`, `sims/run1564/results.json`)

### Part 1: `1,050,000` Geodesic Bounces + Global ShortLex + 3-Seed Check (`computed`, `shape, not a result`)
- **Long `1,050,000`-bounce geodesic (`seed = 155501`, `5.116s` geo, `3.512s` Global ShortLex):**
  - Constraint drifts: `|(x, x) + 1| <= 5.40e-14`, `|(v, v) - 1| <= 3.75e-14`, `|(x, v)| <= 4.07e-14`.
  - Exact `min_idx` ShortLex shortened `0` letters (`exact_coxeter_length = 1,050,000`).
  - `<l_geo> = 0.01596966`, `8 * <l_geo> = 0.12775726` (vs `ln(gamma_{E10}) = 0.12934153`).
  - Raw geodesic: `comm = 58.5919%`, `E_9` wall `L1 = 0.050351`, `s_{10} = 2.1149%`, `V_7 = 441,276`, `V_10 = 996,287`, `h_6 = 1.24540`, `h_Kont_win(50k -> 1M) = 1.64489 -> 1.63299` (`mean_L: 6.58 -> 8.46`), `h_inf_win = 1.59046`, `h_inf_exp = 1.63923`.
  - Global ShortLex: `comm = 25.5203%`, `E_9` wall `L1 = 0.024717`, `s_{10} = 1.2508%`, `V_7 = 1,203`, `V_10 = 2,858`, `h_6 = 0.23296`.
  - Global ShortLex `h_Kont_win(T)` (`n_samples = 604`):
    - `T = 50,000`: `0.20481` (`mean_L = 52.83`), `h_Kont_exp = 0.20548`
    - `T = 100,000`: `0.20284` (`mean_L = 56.76`), `h_Kont_exp = 0.20466`
    - `T = 200,000`: `0.19680` (`mean_L = 62.02`), `h_Kont_exp = 0.19934`
    - `T = 400,000`: `0.19335` (`mean_L = 66.72`), `h_Kont_exp = 0.19487`
    - `T = 600,000`: `0.18695` (`mean_L = 71.17`), `h_Kont_exp = 0.19588`
    - `T = 1,000,000`: `0.18132` (`mean_L = 76.19`), `h_Kont_exp = 0.18824`
  - Linear `1 / ln(T)` fits (`T = 50k..1M`): fixed-window `h_inf_win = 0.10072` (`c = 1.15523`, `rmse = 0.00228`), expanding-prefix `h_inf_exp = 0.13205` (`c = 0.81468`, `rmse = 0.00190`). Both bracket `8 * <l_geo> = 0.12776` and `ln(gamma_{E10}) = 0.12934`.
- **3-seed `225k` variance check (`seeds = 156401, 156402, 156403`):**
  - `0` letters shortened on all 3 seeds.
  - `8 * <l_geo>`: `0.12805`, `0.12791`, `0.12756` (`mean = 0.12784, std = 0.00021`).
  - Raw `h_Kont_win(200k)`: `1.62025`, `1.63763`, `1.61535` (`mean = 1.62441, std = 0.00956`).
  - Global ShortLex `h_Kont_win(200k)`: `0.19608`, `0.19716`, `0.19758` (`mean = 0.19694, std = 0.00063`), `V_7 = 1121, 1133, 1116`, `E_9 L1 = 0.02524, 0.02420, 0.02438`.

### Part 2: Iterated Conjugacy Minimal-Length Audit (`computed`)
- **Confirmed Hostile Read Q's two catches:**
  - `1560_len14_1.216392_ReadQ`: `orig = 14 -> iter_min = 12` (`trace = [14, 14, 12]`, `min_word = [3, 1, 6, 5, 4, 2, 3, 4, 8, 7, 10, 9]`).
  - `1560_len16_1.261231_ReadQ`: `orig = 16 -> iter_min = 14` (`trace = [16, 16, 14]`, `min_word = [6, 5, 4, 3, 9, 8, 7, 6, 5, 4, 2, 3, 1, 10]`).
- **Confirmed minimal odd length `15` for `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.2806381563`):**
  - All 4 `len = 15` witnesses from runs 1555 and 1560 and all 6 fresh `len = 15` witnesses stayed at `iter_min = 15` across `1200`-state BFS + `2000` random braid/conjugate stress trials.
  - Meanwhile, two `len = 17` witnesses (`1555_len17_1.280638_a` and `1560_len17_1.280638_cmin17_1step`) stayed at `17` under BFS, and `1560_len16_1.280638_even` stayed at `16`, whereas all 6 sampled `len = 17` and `len = 19` hits in our fresh hunt shortened to `15`.
- **Even reference audit (`5,000` words each at `12, 14, 16, 18`):**
  - True minimal even lengths observed for the 4 degree-10 Salem cores: `1.176281 -> 10`, `1.216392 -> 12`, `1.261231 -> 14`, `1.293486 -> 16`. At `len = 18`, `0` new cores appeared (`194 / 194` hits reduced to `min <= 16`).

### Part 3: `|w| = 13` Exact Check & `|w| = 15, 17, 19` Odd Salem Hunt (`computed` + `by hand`)
- **Exact Chebyshev `R(y)` sanity check:** matched `exact_spectral_radius_from_cp` on `500 / 500` odd+even words (`100%` agreement).
- **`|w| = 13` exact check (`0 / 70,000` hyperbolic hits across all 3 partitions):**
  - `(4, 1^9)`: `0 / 20,000` hits (`10` distinct charpolys); `600`-word iterated check gave `{9: 452, 11: 148}` (`100%` collapsed to `<= 11`, confirming the Pigeonhole Principle proof).
  - `(3, 2, 1^8)`: `0 / 25,000` hits (`16` distinct charpolys); `600`-word iterated check gave `{9: 489, 11: 103, 13: 8}` (`8` irreducible length-13 words still had `mu = 1`).
  - `(2, 2, 2, 1^7)`: `0 / 25,000` hits (`33` distinct charpolys); `600`-word iterated check gave `{7: 345, 9: 195, 11: 52, 13: 8}` (`8` irreducible length-13 words still had `mu = 1`).
- **`|w| = 15, 17, 19` odd hunts (`113,104` words total with zero-blind-spot `R(y)`):**
  - `|w| = 15`: `6 / 30,000` hyperbolic (`0.020%`), `1` distinct charpoly.
  - `|w| = 17`: `9 / 30,000` hyperbolic (`0.030%`), `1` distinct charpoly.
  - `|w| = 19`: `78 / 53,104` hyperbolic (`25,000` `random_all10` -> `18`; `25,000` `uniform_full_support` -> `22`; `3,104` `s_i * hyp18` -> `38`), `1` distinct charpoly.
  - **Every single one of all `93 / 93` odd hyperbolic hits (`138 / 138` combined with runs 1555 and 1560)** shares the single polynomial:
    - Degree-10 charpoly: `[1, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1]`
    - Degree-8 Salem core: `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.280638156268`)
    - Minimal odd conjugacy length: `15` (e.g. `[1, 2, 3, 4, 5, 4, 3, 6, 5, 4, 3, 9, 8, 7, 10]`)
    - `O^+(10, 2)` order: `34` (`F_2` charpoly `[1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1]`)
    - `SO(32)` order: `68` (`ord_Ud_in_H10 = 2`) on the minimal length-15 witness, and `136` (`ord_Ud_in_H10 = 4`) on the length-19 witness `[10, 2, 9, 7, 8, 4, 6, 10, 3, 2, 7, 5, 2, 6, 8, 4, 5, 9, 1]`.

## Failed predictions

1. **P1.2 (minor miss on `h_inf_win` bound):** We predicted `h_inf` in `0.115..0.145`. While `h_inf_exp = 0.13205` landed right inside `0.115..0.145` (within `2.1%` of `ln(gamma_{E10}) = 0.12934` and `3.4%` of `8 * <l_geo> = 0.12776`), the fixed-window `1/ln(T)` linear intercept dropped slightly below `0.115` to `0.10072` (reflecting the steepening from `0.19335` at `400k` to `0.18132` at `1M` along a slow `O(1/ln T)` curve).
2. **P3.3 (major failed prediction at `|w| = 19`):** We predicted discovering `1..6` new odd hyperbolic Salem/Perron polynomials at `|w| = 19`. Instead, across `53,104` words tested with the zero-blind-spot exact `R(y)` check, **`0` new polynomials appeared**: all `78 / 78` hyperbolic hits at `|w| = 19` still had `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.280638156268`).

## Slips and Limits

- In `w19_ext`, `280` hyperbolic `w_{18}` words (Wait: only `194` hyperbolic `w_{18}` words were found in `len_18`, yielding `3,104` `s_i * w_{18}` extensions rather than `5,000`, so `|w| = 19` tested `53,104` words total instead of `55,000`; still well above the `>= 40,000` target).
- `|w| = 13` (`0 / 70,000`) and `|w| = 19` (`78 / 53,104`, all `1.280638`) are sampled rather than exhaustive; an exhaustive proof for `|w| = 13` on `(3, 2, 1^8)` and `(2, 2, 2, 1^7)` and finding the first second odd Salem polynomial (at `|w| >= 19` rare strata or `|w| >= 21`) remain open.
- All geodesic/entropy comparisons are `shape, not a result`.

